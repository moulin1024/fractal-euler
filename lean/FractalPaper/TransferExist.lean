import FractalPaper.TransferData
import TorusEuler.AffineExistence

/-! Initial data for the physical affine waves on closed time intervals. -/

open Set TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Handover

variable {A : ℝ → Op} {s T : ℝ} {a₀ k₀ : Vec3}

theorem exists_pair (hs : s ≤ T) (hc : ContinuousOn A (Icc s T))
    (ha : a₀ ≠ 0) (hk : k₀ ≠ 0) (horth : ⟪k₀,a₀⟫_ℝ = 0) :
    ∃ a k : ℝ → Vec3, Pair (Icc s T) A a k ∧ a s = a₀ ∧ k s = k₀ := by
  obtain ⟨k,a,ks,as',dk,da,h⟩ :=
    affineWave_exists_Icc (left_mem_Icc.mpr hs) hc hk ha horth
  refine ⟨a,k,⟨dk,?_,fun t ht => (h t ht).2.2,
    fun t ht => norm_pos_iff.mpr (h t ht).2.1,fun t ht => norm_pos_iff.mpr (h t ht).1⟩,as',ks⟩
  intro t ht
  rw [affineWaveAmplitudeOperator_apply]
  exact da t ht

variable {I : Set ℝ} {a k a' k' : ℝ → Vec3}

theorem Pair.unique_of_mem (h : Pair I A a k) (h' : Pair I A a' k')
    (hI : I.OrdConnected) (hs : s ∈ I) (hc : ContinuousOn A I)
    (ha : a s = a' s) (hk : k s = k' s) : EqOn a a' I ∧ EqOn k k' I := by
  have adj : ContinuousOn (fun t => -(A t).adjoint) I :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hc).neg
  have ek : EqOn k k' I :=
    linearODE_unique_of_mem hI hs adj h.covector h'.covector hk
  have op := continuousOn_affineWaveAmplitudeOperator hc
    (HasDerivWithinAt.continuousOn h.covector) (fun t ht => norm_pos_iff.mp (h.kpos t ht))
  refine ⟨linearODE_unique_of_mem hI hs op h.wave ?_ ha,ek⟩
  intro t ht
  rw [ek ht]
  exact h'.wave t ht

theorem Pair.rescale (h : Pair I A a k) {η : ℝ} (hη : 0 < η) :
    Pair I A (fun t => η • a t) k := by
  refine ⟨h.covector,?_,?_,?_,h.kpos⟩
  · intro t ht
    rw [map_smul]
    exact (h.wave t ht).const_smul η
  · intro t ht
    rw [real_inner_smul_right,h.ortho t ht,mul_zero]
  · intro t ht
    rw [norm_smul,Real.norm_of_nonneg hη.le]
    exact mul_pos hη (h.apos t ht)

end FractalPaper.Handover
