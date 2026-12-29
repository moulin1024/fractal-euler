import FractalPaper.StepTailCutoff
import FractalPaper.StepTailPowers

/-! Spectral separation of the parent velocity and the added packets.
All temporal jets here are derivatives taken within the closed time slab. -/

open TorusEuler FractalPaper.Endpoint Set MeasureTheory
open scoped ContDiff

namespace FractalPaper.StepTail
noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "Labels" => UnitAddTorus (Fin 3)
variable {L Λ h A T : ℝ} {M j N p r : ℕ} {U V R : Velocity} {ψ : Vec3 → ℝ}
set_option maxHeartbeats 900000

def BandOn (T L : ℝ) (U : Velocity) : Prop :=
  ∀ t ∈ I(T), ∃ g : C(Labels, Vec3), (∀ x, g (toUnitTorus x) = U t x) ∧
    RealTorusFourierBand L g

theorem Scale.parent_band (a : Scale L Λ h p r) : L ≤ Λ/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), a.freq]
  exact (mul_le_mul_of_nonneg_left a.base a.pos.le).trans (by
    rw [← sq]
    exact pow_le_pow_right₀ a.one_le (by have := a.degree; omega))

theorem cutoff_fixed (σ : Symbol ψ) (hl : 0 < Λ/2) (hb : L ≤ Λ/2)
    {g : C(Labels, Vec3)} (hg : RealTorusFourierBand L g) (z : Labels) :
    realVectorFourierCutoff ψ (Λ/2) g z = g z := by
  let G := endpointComplexifyContinuous g
  let W : C(Labels, ComplexEuclideanVec3) := ⟨smoothFourierCutoff ψ (Λ/2) G, by
    unfold smoothFourierCutoff finiteFourierSum
    exact continuous_finsetSum _ fun i _ => (UnitAddTorus.mFourier i).continuous.smul continuous_const⟩
  have he : W = G := by
    apply eq_of_mFourierCoeff_eq
    intro k
    change UnitAddTorus.mFourierCoeff (smoothFourierCutoff ψ (Λ/2) G) k = _
    rw [mFourierCoeff_smoothFourierCutoff hl σ.support]
    rcases le_or_gt ‖latticeVector k‖ L with hk | hk
    · have hsmall : ‖(Λ/2)⁻¹ • latticeVector k‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le),
          inv_mul_le_iff₀ hl, mul_one]
        exact hk.trans hb
      rw [σ.unit _ hsmall, one_smul]
    · have hz : UnitAddTorus.mFourierCoeff G k = 0 := hg k hk
      rw [hz, smul_zero]
  change periodicRealPartVector (W z) = g z
  rw [he]
  exact periodicRealPartVector_complexifyVector _

theorem fixed_parent_jet (a : Scale L Λ h p r) (σ : Symbol ψ) (hT : 0 < T)
    (cU : Regular T U) (hu : BandOn T L U) (g : ℕ → ℝ → C(Labels, Vec3))
    (hg : ∀ j t, t ∈ I(T) → ∀ x, g j t (toUnitTorus x) = slabTimeJet 0 T j U t x)
    (j : ℕ) {t : ℝ} (ht : t ∈ I(T)) (x : Vec3) :
    slabTimeJet 0 T j U t x = realVectorFourierCutoff ψ (Λ/2) (g j t) (toUnitTorus x) := by
  refine (iteratedDerivWithin_congr (g := fun r => realVectorFourierCutoff ψ (Λ/2)
    (g 0 r) (toUnitTorus x)) ?_ ht).trans (slabTimeJet_realVectorFourierCutoff hT cU g hg ψ j ht x)
  intro s hs
  obtain ⟨G, hG, hb⟩ := hu s hs
  have he : g 0 s = G := by
    ext z
    obtain ⟨y, rfl⟩ := toUnitTorus_surjective z
    rw [hg 0 s hs, slabTimeJet_zero, hG]
  change U s x = realVectorFourierCutoff ψ (Λ/2) (g 0 s) (toUnitTorus x)
  rw [he, cutoff_fixed σ (a.pos.trans_le a.parent_band) a.parent_band hb, hG]

/-- Every temporal derivative of the added velocity is the cutoff of
the corresponding derivative of the increment alone. -/
theorem increment_cutoff (s : Stage T Λ ψ V R) (a : Scale L Λ h p r) (σ : Symbol ψ)
    (hT : 0 < T) (cU : Regular T U) (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hu : BandOn T L U) (cV : Regular T V) (pV : ∀ t ∈ I(T), SpatiallyPeriodic (V t))
    (k : ℕ) {t : ℝ} (ht : t ∈ I(T)) :
    ∃ g : C(Labels, Vec3),
      (∀ x, g (toUnitTorus x) = (slabTimeJet 0 T k V t - slabTimeJet 0 T k U t) x) ∧
      slabTimeJet 0 T k s.velocity t - slabTimeJet 0 T k U t =
        fun x => realVectorFourierCutoff ψ (Λ/2) g (toUnitTorus x) := by
  obtain ⟨G, hG⟩ := exists_continuousTorusTimeJets hT cU pU
  obtain ⟨F, hF⟩ := exists_continuousTorusTimeJets hT cV pV
  refine ⟨F k t - G k t, fun x => ?_, ?_⟩
  · rw [ContinuousMap.sub_apply, hG k t ht, hF k t ht]; rfl
  · funext x
    rw [Pi.sub_apply, s.slabTimeJet_velocity hT cV F hF k ht x,
      fixed_parent_jet a σ hT cU hu G hG k ht x, sub_eq_iff_eq_add]
    rw [← realVectorFourierCutoff_add, sub_add_cancel]

theorem increment_tail (s : Stage T Λ ψ V R) (a : Scale L Λ h p r) (σ : Symbol ψ)
    (hT : 0 < T) (cU : Regular T U) (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hu : BandOn T L U) (cV : Regular T V) (pV : ∀ t ∈ I(T), SpatiallyPeriodic (V t))
    (k : ℕ) {t : ℝ} (ht : t ∈ I(T)) (hM : M = N+j+1)
    (hf : Weighted (M+1) h⁻¹ A (slabTimeJet 0 T k V t - slabTimeJet 0 T k U t)) :
    Weighted j h⁻¹ (tailCost σ M * A * h^N)
      (slabTimeJet 0 T k V t - slabTimeJet 0 T k s.velocity t) := by
  obtain ⟨g, hg, he⟩ := increment_cutoff s a σ hT cU pU hu cV pV k ht
  have hh := fourier_tail σ a.hpos a.h_le a.square g hg
    ((slabTimeJet_slice_smooth hT cV k ht).sub (slabTimeJet_slice_smooth hT cU k ht)) hM hf
  rwa [← he, sub_sub_sub_cancel_right] at hh

def kernelCost (σ : Symbol ψ) : ℝ := ∫ y : Vec3, ‖cutoffSchwartzKernel σ.support σ.smooth y‖

theorem cutoff_C0 (σ : Symbol ψ) (hl : 0 < Λ/2) (g : C(Labels, Vec3))
    (hg : ∀ x, ‖g (toUnitTorus x)‖ ≤ A) (x : Vec3) :
    ‖realVectorFourierCutoff ψ (Λ/2) g (toUnitTorus x)‖ ≤ kernelCost σ * A := by
  have h := norm_iteratedFDeriv_realVectorFourierCutoff_le σ.support σ.smooth hl g hg
    (m := 0) Fin.elim0 x
  simpa only [iteratedFDeriv_zero_apply, pow_zero, one_mul, kernelCost] using h

/-- An early-time estimate uniform in the cutoff frequency. -/
theorem increment_C0 (s : Stage T Λ ψ V R) (a : Scale L Λ h p r) (σ : Symbol ψ)
    (hT : 0 < T) (cU : Regular T U) (pU : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    (hu : BandOn T L U) (cV : Regular T V) (pV : ∀ t ∈ I(T), SpatiallyPeriodic (V t))
    {t : ℝ} (ht : t ∈ I(T)) (hf : ∀ x, ‖V t x - U t x‖ ≤ A) (x : Vec3) :
    ‖s.velocity t x - U t x‖ ≤ kernelCost σ * A := by
  obtain ⟨g, hg, he⟩ := increment_cutoff s a σ hT cU pU hu cV pV 0 ht
  simp only [slabTimeJet_zero, Pi.sub_apply] at hg he
  rw [← Pi.sub_apply, he]
  exact cutoff_C0 σ (a.pos.trans_le a.parent_band) g (fun y => (hg y).symm ▸ hf y) x

end
end FractalPaper.StepTail
