import FractalPaper.JetIdentities

/-! Pairing for a classical fixed-endpoint solution at every spatial order.
We differentiate the whole product Fᵀ F v before pairing with the jet of
the primitive. The commutator with the kinetic matrix is consequently paired
with the velocity and the skew commutator with the displacement. -/

open TorusEuler Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace FractalPaper.Endpoint

open JetIdentities

noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
local notation "Cell(" T ")" => Set.prod I(T) centeredCell

set_option maxHeartbeats 800000

variable {T D L H : ℝ} {p : Data T D L H} {f : Velocity}

private theorem pairing_integrable {g : ℝ × Vec3 → ℝ} (hc : ContinuousOn g Cell(T)) :
    Integrable g (slabMeasure T) := by
  rw [slabMeasure, Measure.prod_restrict]
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_centeredCell)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)

/-- The time boundary term vanishes after spatial differentiation alone. -/
theorem Solution.jet_boundary (s : Solution p f) (α : Word) :
    jet α s.w 0 = 0 ∧ jet α s.w T = 0 := by
  simp only [jet, s.initial, s.terminal, word_zero, and_self]

theorem Solution.jet_energy_derivative (s : Solution p f) (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) S(T))
    (α : Word) {t : ℝ} (ht : t ∈ I(T)) (x : Vec3) :
    HasDerivWithinAt (fun r => ⟪jet α (act (gram p) s.v) r x, jet α s.w r x⟫_ℝ)
      (labelEnergy p (jet α s.w) (jet α s.v) (t,x) +
        ⟪jet α (pullForce p f) t x, jet α s.w t x⟫_ℝ +
        ⟪comm α (gram p) s.v t x, jet α s.v t x⟫_ℝ +
        ⟪comm α (skew p) s.v t x, jet α s.w t x⟫_ℝ -
        ⟪jet α s.w t x, gradient (jet α s.q t) x⟫_ℝ) I(T) t := by
  have hd := momentum_jet s hT hf α t ht x
  have hw := derivative_jet hT s.hw s.primitive α t ht x
  refine (hd.inner ℝ hw).congr_deriv ?_
  change _ =
    ⟪act (gram p) (jet α s.v) t x, jet α s.v t x⟫_ℝ +
    ⟪act (skew p) (jet α s.v) t x, jet α s.w t x⟫_ℝ + _ + _ + _ - _
  simp only [comm, Pi.sub_apply, inner_sub_left, inner_add_left]
  rw [real_inner_comm (jet α s.w t x) (gradient (jet α s.q t) x)]
  abel

/-- Integrating the exact equation leaves precisely the two product errors.
The vanishing pressure integral follows from incompressibility and periodicity. -/
theorem Solution.jet_energy_identity (s : Solution p f) (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) S(T)) (α : Word) :
    (∫ y, labelEnergy p (jet α s.w) (jet α s.v) y ∂slabMeasure T) =
      -slabPair T (jet α (pullForce p f)) (jet α s.w) -
      slabPair T (comm α (gram p) s.v) (jet α s.v) -
      slabPair T (comm α (skew p) s.v) (jet α s.w) := by
  let E := labelEnergy p (jet α s.w) (jet α s.v)
  let A (y : ℝ × Vec3) := ⟪jet α (pullForce p f) y.1 y.2, jet α s.w y.1 y.2⟫_ℝ
  let B (y : ℝ × Vec3) := ⟪comm α (gram p) s.v y.1 y.2, jet α s.v y.1 y.2⟫_ℝ
  let C (y : ℝ × Vec3) := ⟪comm α (skew p) s.v y.1 y.2, jet α s.w y.1 y.2⟫_ℝ
  let P (y : ℝ × Vec3) := ⟪jet α s.w y.1 y.2, gradient (jet α s.q y.1) y.2⟫_ℝ
  let R (y : ℝ × Vec3) := E y + A y + B y + C y - P y
  have hc : Cell(T) ⊆ S(T) := Set.prod_mono Subset.rfl (subset_univ _)
  have hw := (smooth_jet hT s.hw α).continuousOn.mono hc
  have hv := (smooth_jet hT s.hv α).continuousOn.mono hc
  have hE : ContinuousOn E Cell(T) :=
    ((((smooth_gram p).continuousOn.mono hc).clm_apply hv).inner hv).add
      ((((smooth_skew p).continuousOn.mono hc).clm_apply hv).inner hw)
  have hA : ContinuousOn A Cell(T) :=
    ((smooth_jet hT (smooth_pull p hf) α).continuousOn.mono hc).inner hw
  have hB : ContinuousOn B Cell(T) :=
    ((smooth_comm hT (smooth_gram p) s.hv α).continuousOn.mono hc).inner hv
  have hC : ContinuousOn C Cell(T) :=
    ((smooth_comm hT (smooth_skew p) s.hv α).continuousOn.mono hc).inner hw
  have hP : ContinuousOn P Cell(T) :=
    hw.inner ((smooth_gradient hT (smooth_jet hT s.hq α)).continuousOn.mono hc)
  have hR : ContinuousOn R Cell(T) := (((hE.add hA).add hB).add hC).sub hP
  have hz : (∫ y, P y ∂slabMeasure T) = 0 := by
    have hi := pairing_integrable hP
    rw [slabMeasure] at hi ⊢
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact JetIdentities.pressure_zero s hT α (Ioc_subset_Icc_self ht)
  have hr : (∫ y, R y ∂slabMeasure T) = 0 := by
    have hi := pairing_integrable hR
    rw [slabMeasure] at hi ⊢
    rw [integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem isCompact_centeredCell.measurableSet] with x hx
    have cr : ContinuousOn (fun t => R (t,x)) I(T) :=
      hR.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hx⟩)
    have hd (t : ℝ) (ht : t ∈ I(T)) := s.jet_energy_derivative hT hf α ht x
    change (∫ t in Ioc (0:ℝ) T, R (t,x)) = 0
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (cr.intervalIntegrable_of_Icc hT.le)]
    simp [(s.jet_boundary α).1, (s.jet_boundary α).2]
  have iE := pairing_integrable hE
  have iA := pairing_integrable hA
  have iB := pairing_integrable hB
  have iC := pairing_integrable hC
  have iEA : Integrable (fun y => E y + A y) (slabMeasure T) := iE.add iA
  have iEAB : Integrable (fun y => E y + A y + B y) (slabMeasure T) := iEA.add iB
  have iEABC : Integrable (fun y => E y + A y + B y + C y) (slabMeasure T) := iEAB.add iC
  unfold R at hr
  rw [integral_sub iEABC (pairing_integrable hP), integral_add iEAB iC,
    integral_add iEA iB, integral_add iE iA, hz, sub_zero] at hr
  change (∫ y, E y ∂slabMeasure T) = -(∫ y, A y ∂slabMeasure T) -
    (∫ y, B y ∂slabMeasure T) - (∫ y, C y ∂slabMeasure T)
  linarith only [hr]

/-- Every spatial order of the classical solution satisfies the weighted
energy estimate. No boundary condition on v or its jets is used. -/
theorem Solution.jet_estimate (s : Solution p f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hH : H * T^2 ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) S(T)) (α : Word) :
    slabNorm T (jet α s.v) ≤ 2 * D^2 * (1 + L)^2 *
      (T * slabNorm T (jet α (pullForce p f)) +
       slabNorm T (comm α (gram p) s.v) + T * slabNorm T (comm α (skew p) s.v)) := by
  have hc : Cell(T) ⊆ S(T) := Set.prod_mono Subset.rfl (subset_univ _)
  exact weighted_pairing p hT hT1 hH hD hL
    ((smooth_jet hT s.hw α).continuousOn.mono hc)
    ((smooth_jet hT s.hv α).continuousOn.mono hc)
    ((smooth_jet hT (smooth_pull p hf) α).continuousOn.mono hc)
    ((smooth_comm hT (smooth_gram p) s.hv α).continuousOn.mono hc)
    ((smooth_comm hT (smooth_skew p) s.hv α).continuousOn.mono hc)
    (derivative_jet hT s.hw s.primitive α)
    (s.jet_boundary α).1 (s.jet_boundary α).2
    (s.jet_energy_identity hT hf α)

end

end FractalPaper.Endpoint
