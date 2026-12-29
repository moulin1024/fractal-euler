import FractalPaper.CostPoisson

/-!
# The pressure tail of a localized packet, frozen model (i)

For a velocity bounded by `A` and supported in a ball of radius `ρ` about `y`, the Hessian of its
self-induced pressure is at most `C' ρ³ A² |x - y|⁻⁵` at every `x` with `|x - y| ≥ 2 ρ`. The constant
is absolute. Lengths refer to the torus of period one. If `(w, P)` has period `2π`, the pair
`w(2π x), P(2π x)` has period one and satisfies the same Poisson equation. Its radius and distance
are divided by `2π` and its Hessian is multiplied by `(2π)²`, so the estimate holds for period `2π`
with the same constant.
-/

open Set Filter MeasureTheory TorusEuler FractalPaper.Bands
open scoped ContDiff Real ENNReal

namespace FractalPaper.Cost

noncomputable section

set_option maxHeartbeats 750000

private abbrev kernelJet := periodicFarMultiplierJet pressureTensorAnnularSymbol
  pressureTensorRealOutput

/-- The Hessian of the far pressure is the integral of the second kernel derivatives. -/
private theorem hessian_far {S : Set Vec3} (hS : IsCompact S) {x : Vec3}
    (hsep : ∀ z ∈ S, x - z ∈ offOrigin) {F : Vec3 → ComplexPressureTensor}
    (hF : IntegrableOn F (S ∩ multiplierKernelCell)) :
    iteratedFDeriv ℝ 2 (periodicFarPressure S F) x =
      ∫ z in S ∩ multiplierKernelCell, kernelJet 2 x z (F z) := by
  let μ := (volume : Measure Vec3).restrict multiplierKernelCell
  let ν := μ.restrict S
  have hν : ν = (volume : Measure Vec3).restrict (S ∩ multiplierKernelCell) :=
    Measure.restrict_restrict hS.isClosed.measurableSet
  have hFi : Integrable F ν := by rw [hν]; exact hF
  have hf : periodicFarPressure S F = (fun x => (farKernelIntegral ν (kernelJet 0) F x).curry0) := by
    funext x
    let C := continuousMultilinearCurryFin0 ℝ Vec3 ℝ
    change (∫ y in S ∩ multiplierKernelCell,
      pressureTensorRealOutput (dyadicPeriodicMultiplierKernel pressureTensorAnnularSymbol
        (x - y)) (F y)) = C (∫ y, kernelJet 0 x y (F y) ∂ν)
    rw [← hν]
    calc
      _ = ∫ y, C (kernelJet 0 x y (F y)) ∂ν := rfl
      _ = _ := LinearIsometry.integral_comp_comm (μ := ν) C.toLinearIsometry _
  obtain ⟨W, hW, hxW, hMeas, hNorm, hDeriv⟩ :=
    exists_periodicFarMultiplierJet_bounds pressureTensorAnnularSymbol pressureTensorRealOutput
      (isCompact_singleton : IsCompact ({x} : Set Vec3)) hS (fun z hz y hy =>
        (mem_singleton_iff.mp hz).symm ▸ hsep y hy) μ
  rw [hf, (contDiffOn_farKernelIntegral_of_spatial_jets hW hFi hMeas hNorm hDeriv 2).2 2 le_rfl
    (hxW rfl), ← hν]
  rfl

private theorem kernelJet_le (x z : Vec3) (a : ComplexPressureTensor) :
    ‖kernelJet 2 x z a‖ ≤ ‖pressureTensorRealOutput‖ *
      ‖iteratedFDeriv ℝ 2 (dyadicPeriodicMultiplierKernel pressureTensorAnnularSymbol) (x - z)‖ *
        ‖a‖ := by
  set J := iteratedFDeriv ℝ 2 (dyadicPeriodicMultiplierKernel pressureTensorAnnularSymbol) (x - z)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  change ‖pressureTensorRealOutput (J v) a‖ ≤ _
  calc _ ≤ ‖pressureTensorRealOutput‖ * ‖J v‖ * ‖a‖ :=
        (pressureTensorRealOutput (J v)).le_of_opNorm_le (pressureTensorRealOutput.le_opNorm _) a
    _ ≤ ‖pressureTensorRealOutput‖ * (‖J‖ * ∏ i, ‖v i‖) * ‖a‖ := by
        gcongr
        exact J.le_opNorm v
    _ = _ := by ring

/-- The tensor `w ⊗ w` of a packet has mass at most `(2π)³ ρ³ A²`. -/
private theorem tensor_mass {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w) (hper : SpatiallyPeriodic w)
    {y : Vec3} {ρ A : ℝ} (hρ : 0 < ρ) (hsupp : ∀ x, ρ < torusDist x y → w x = 0)
    (hA : ∀ x, ‖w x‖ ≤ A) :
    ∫ z in packetSource y ρ ∩ multiplierKernelCell, ‖pressureVelocityTensor w z‖ ≤
      (2 * π) ^ 3 * ρ ^ 3 * A ^ 2 := by
  set F := pressureVelocityTensor w with hFdef
  have hF : ContDiff ℝ ∞ F := contDiff_tensor hw
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hFi : IntegrableOn F multiplierKernelCell :=
    (hF.continuous.continuousOn.integrableOn_compact
      isCompact_closure_multiplierKernelCell).mono_set subset_closure
  refine (setIntegral_mono_set hFi.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall inter_subset_right)).trans ?_
  rw [integral_norm_eq_lintegral_enorm hFi.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm,
    FractalPaper.Material.tensor_cell_l1 (periodic_tensor hper), eLpNorm_one_eq_lintegral_enorm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let B := Control.Bumps.S y ((2 * π)⁻¹ * (2 * π * ρ))
  have hr : (2 * π)⁻¹ * (2 * π * ρ) = ρ := by field_simp
  have hBm : MeasurableSet B := (Control.Bumps.closed _ _).measurableSet
  have hpt (z : Vec3) : ‖F z‖ₑ ≤ B.indicator (fun _ => ENNReal.ofReal (A ^ 2)) z := by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_tensor_le w z).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hA z) 2))
    · have h0 : w z = 0 := hsupp z (by
        by_contra hn
        obtain ⟨n, hd⟩ := exists_torusDist z y
        refine hz ⟨z + latticeVector n, ?_, (toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩⟩
        rw [Metric.mem_closedBall, dist_eq_norm, hr, ← hd]
        exact not_lt.mp hn)
      rw [indicator_of_notMem hz, hFdef, pressureVelocityTensor, h0, map_zero, enorm_zero]
  calc _ ≤ ∫⁻ z, B.indicator (fun _ => ENNReal.ofReal (A ^ 2)) z ∂torusMeasure := lintegral_mono hpt
    _ = ENNReal.ofReal (A ^ 2) * torusMeasure B := by
        rw [lintegral_indicator hBm, setLIntegral_const]
    _ ≤ ENNReal.ofReal (A ^ 2) * ENNReal.ofReal ((2 * π * ρ) ^ 3) :=
        mul_le_mul_right (slice_ball_mass y (by positivity)) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- `w` is a smooth divergence-free packet with `|w| ≤ A`, supported in the closed ball of radius
`ρ < 1 / 10` about `y`, and `P` is its self-induced pressure. -/
structure IsPacket (w : Vec3 → Vec3) (P : Vec3 → ℝ) (y : Vec3) (ρ A : ℝ) : Prop where
  field : IsSmoothDivFree w
  radius_pos : 0 < ρ
  radius_lt : ρ < 1 / 10
  support : ∀ x, ρ < torusDist x y → w x = 0
  bound : ∀ x, ‖w x‖ ≤ A
  pressure : IsSelfPressure w P

/-- The far-field estimate `|∇² P(x)| ≤ C' ρ³ A² |x - y|⁻⁵` for `|x - y| ≥ 2 ρ`. -/
def PressureTail (C' : ℝ) : Prop :=
  ∀ (w : Vec3 → Vec3) (P : Vec3 → ℝ) (y : Vec3) (ρ A : ℝ), IsPacket w P y ρ A →
    ∀ x, 2 * ρ ≤ torusDist x y →
      ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ C' * ρ ^ 3 * A ^ 2 * (torusDist x y ^ 5)⁻¹

/-- **Frozen model (i), the pressure tail.** One absolute constant works for all packets. -/
theorem pressure_tail : ∃ C' : ℝ, 0 < C' ∧ PressureTail C' := by
  obtain ⟨C, hC, hker⟩ := exists_kernel_hessian_bound pressureTensorAnnularSymbol
  let L := ‖pressureTensorRealOutput‖
  have hL : 0 ≤ L := norm_nonneg pressureTensorRealOutput
  refine ⟨L * C * 2 ^ 5 * (2 * π) ^ 3 + 1, by positivity, ?_⟩
  intro w P y ρ A ⟨hw, hρ, _, hsupp, hA, hP⟩ x hx
  have hd : 0 < torusDist x y := by linarith
  have hx' : ρ < torusDist x y := by linarith
  have hopen : IsOpen {x | ρ < torusDist x y} :=
    isOpen_lt continuous_const (continuous_torusDist y)
  have hF := contDiff_tensor hw.smooth
  have hFi : IntegrableOn (pressureVelocityTensor w) (packetSource y ρ ∩ multiplierKernelCell) :=
    (hF.continuous.continuousOn.integrableOn_compact (isCompact_packetSource y ρ)).mono_set
      inter_subset_left
  have hjet : iteratedFDeriv ℝ 2 P x = _ :=
    ((((hP.eqOn_far hw.smooth hw.periodic hsupp).eventuallyEq_of_mem
      (hopen.mem_nhds hx')).iteratedFDeriv ℝ 2).eq_of_nhds).trans
      (hessian_far (isCompact_packetSource y ρ) (fun z hz => packetSource_separated hx' hz) hFi)
  have hnorm : ‖fderiv ℝ (fderiv ℝ P) x‖ = ‖iteratedFDeriv ℝ 2 P x‖ := by
    rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  let b := L * (C / (torusDist x y / 2) ^ 5)
  have hm : MeasurableSet (packetSource y ρ ∩ multiplierKernelCell) :=
    (isCompact_packetSource y ρ).isClosed.measurableSet.inter (ZSpan.fundamentalDomain_measurableSet _)
  have hint : ‖∫ z in packetSource y ρ ∩ multiplierKernelCell,
      kernelJet 2 x z (pressureVelocityTensor w z)‖ ≤
      ∫ z in packetSource y ρ ∩ multiplierKernelCell, b * ‖pressureVelocityTensor w z‖ := by
    refine norm_integral_le_of_norm_le (hFi.norm.const_mul b) ?_
    filter_upwards [ae_restrict_mem hm] with z hz
    refine (kernelJet_le x z _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine mul_le_mul_of_nonneg_left (hker _ _ (half_pos hd) fun n => ?_) hL
    have h1 : torusDist z y ≤ ρ := hz.1.2
    linarith [torusDist_sub_le x y z n]
  rw [integral_const_mul] at hint
  rw [hnorm, hjet]
  refine hint.trans ((mul_le_mul_of_nonneg_left
    (tensor_mass hw.smooth hw.periodic hρ hsupp hA) (by positivity)).trans ?_)
  have hA2 : 0 ≤ ρ ^ 3 * A ^ 2 := by positivity
  rw [show b * ((2 * π) ^ 3 * ρ ^ 3 * A ^ 2) =
    L * C * 2 ^ 5 * (2 * π) ^ 3 * (ρ ^ 3 * A ^ 2) / torusDist x y ^ 5 by
      simp only [b]; field_simp]
  rw [← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

end

end FractalPaper.Cost
