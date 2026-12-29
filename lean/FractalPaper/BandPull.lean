import FractalPaper.SeedTree
import FractalPaper.StageFlow

/-! Plane supply uses the input flow of the current stage, which is the
output of the previous one. The index here is the parent level j, so the
paper's B_{j+1} is 1 at the root and M_{j-1}^4 at every successor. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Handover
noncomputable section

open Parameters

set_option maxHeartbeats 600000

def bandFactor (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => M q j ^ 4

theorem bandFactor_pos (q : ℝ) (j : ℕ) : 0 < bandFactor q j := by
  cases j with
  | zero => exact zero_lt_one
  | succ j => exact pow_pos (Real.exp_pos _) _

variable {p₀ : ℕ} {u H : ℝ} {W : ℕ → ℝ} {I J : Labels} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)

def Stage.bandPull (B : Stage p₀ u H W j J) (i : J.Index) : Vec3 :=
  Control.pull B.X J.z (s q₀ (j-1)) B.k i

variable {S : Stage p₀ u H W 0 I} {B : Stage p₀ u H W j J}
    {v : Vec3 → Vec3} {f : Seed.Frame I v}

theorem root_band_pull (init : Seed.Initialized f S) (i : I.Index) :
    ‖S.bandPull i‖ = 1 := by
  have h₀ : (0 : ℝ) ∈ Icc 0 (T q₀ 0) := left_mem_Icc.mpr S.input.pos.le
  have eq : S.X 0 0 = id := funext (S.input.flow.initial 0 h₀)
  change ‖(fderiv ℝ (S.X 0 0) (I.z i)).adjoint (S.k i 0)‖ = 1
  rw [eq,fderiv_id,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply]
  have h := (S.node i).terminal
  change ‖S.a i 0‖ * ‖S.k i 0‖ = M q₀ 0 at h
  have pos : 0 < M q₀ 0 := Real.exp_pos _
  rw [(init.axes i).1,norm_smul,f.axis,mul_one,Real.norm_of_nonneg pos.le] at h
  exact (mul_left_cancel₀ pos.ne' (h.trans (mul_one _).symm))

private theorem launch_lower {o : Axes} (ho : Orthonormal ℝ o) :
    1 ≤ ‖initialK o‖ := by
  have h := abs_real_inner_le_norm (o 1) (initialK o)
  have he := ho.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide)
  simpa only [initialK,inner_add_right,real_inner_self_eq_norm_sq,ho.norm_eq_one,one_pow,
    he,add_zero,abs_one,one_mul] using h

private theorem pull_bounds {F G : Vec3 →L[ℝ] Vec3} {K : ℝ} {k : Vec3}
    (hi : F.comp G = .id ℝ Vec3) (hf : ‖F‖ ≤ K) (hg : ‖G‖ ≤ K) (hk : 0 < K)
    (hl : 1 ≤ ‖k‖) (hu : ‖k‖ ≤ 2) :
    K⁻¹ ≤ ‖F.adjoint k‖ ∧ ‖F.adjoint k‖ ≤ 2*K := by
  have ne := norm_pos_iff.mp (zero_lt_one.trans_le hl)
  have lo := (LocalizedAmplitude.coframe_covector_nonzero_and_norm_le k ne hi hg).2
  constructor
  · rw [inv_le_iff_one_le_mul₀ hk,mul_comm]
    exact hl.trans lo
  · refine (F.adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map,mul_comm]
    exact mul_le_mul hu hf (norm_nonneg _) (by norm_num)

variable {C : Children B} {N : Stage p₀ u H W (j+1) C.labels}

theorem Follows.band_pull (h : Follows C N) (i : C.labels.Index) :
    (bandFactor q₀ (j+1))⁻¹ ≤ ‖N.bandPull i‖ ∧
      ‖N.bandPull i‖ ≤ 2*bandFactor q₀ (j+1) := by
  obtain ⟨hl,hm,hu⟩ := times (B.synced (C.parent i)).large j
  have ht : s q₀ j ∈ Icc 0 (T q₀ j) := ⟨hl.trans hm,hu.le⟩
  have h₀ : (0 : ℝ) ∈ Icc 0 (T q₀ j) := left_mem_Icc.mpr B.input.pos.le
  have orth := (B.node (C.parent i)).pair.orthonormal (show s q₀ j ∈ _ from ⟨hm,hu.le⟩)
  have hlo : 1 ≤ ‖N.k i (s q₀ j)‖ := by
    rw [h.covector i]
    exact launch_lower orth
  let z := C.labels.z i
  let t := s q₀ j
  have hf := B.result.stage.flow_transition B.input.pos B.result.flow h₀ ht
  have hg := B.result.stage.flow_transition B.input.pos B.result.flow ht h₀
  have inv := B.result.stage.flow_inverse B.input.pos B.result.flow h₀ ht
  have eq : B.Z 0 t ∘ B.Z t 0 = id := funext inv.2
  have chain := congrArg (fun w : Vec3 → Vec3 => fderiv ℝ w (B.Z 0 t z)) eq
  rw [fderiv_comp _ (hf.differentiable (by simp) _) (hg.differentiable (by simp) _),
    inv.1 z,fderiv_id] at chain
  have bd := B.result.bounds t t t t ht ht ht ht z z z (B.Z 0 t z)
  have forward : ‖fderiv ℝ (B.Z 0 t) z‖ ≤ M q₀ j ^ 4 :=
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans bd)
  have backward : ‖fderiv ℝ (B.Z t 0) (B.Z 0 t z)‖ ≤ M q₀ j ^ 4 :=
    (le_add_of_nonneg_left (by positivity)).trans bd
  unfold Stage.bandPull Control.pull Control.F
  rw [h.flow,Nat.add_sub_cancel]
  exact pull_bounds chain forward backward (bandFactor_pos q₀ (j+1)) hlo (N.node i).initial

theorem Plays.band_pull {rule : Strategy p₀ u H W} {seq : ∀ j, Position p₀ u H W j}
    (h : Plays S rule seq) (init : Seed.Initialized f S) (j : ℕ) :
    ∀ i : (seq j).labels.Index, (bandFactor q₀ j)⁻¹ ≤ ‖(seq j).stage.bandPull i‖ ∧
      ‖(seq j).stage.bandPull i‖ ≤ 2*bandFactor q₀ j := by
  cases j with
  | zero =>
    rw [h.1]
    intro i
    change (1:ℝ)⁻¹ ≤ ‖S.bandPull i‖ ∧ ‖S.bandPull i‖ ≤ 2*1
    rw [root_band_pull init]
    norm_num
  | succ j =>
    obtain ⟨N,e,eq⟩ := h.2 j
    rw [eq]
    exact e.band_pull

end
end FractalPaper.Handover
