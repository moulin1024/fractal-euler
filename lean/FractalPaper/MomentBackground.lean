import FractalPaper.MomentSeed
import FractalPaper.SweepSpeed
import FractalPaper.PickRich

/-! Dyadic blocks of the smooth background of a sample. They decay
geometrically at a rate and with a constant that do not depend on the sample,
and they tend to zero along the family. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Persist Bands

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

/-- The condition on the initial frequency. -/
def seedReq (p₀ : ℕ) : Requirement := fun n _ _ f H u =>
  f.d * (H * Parameters.T (Real.log (p₀*u)) 0) ≤ (sliceIndex n)⁻¹

theorem root_time_tendsto (hp : 1 ≤ p₀) :
    Tendsto (fun u : ℝ => Parameters.T (Real.log (p₀*u)) 0) atTop (𝓝 0) := by
  have h0 : 0 < (p₀ : ℝ) := by exact_mod_cast (show 0 < p₀ by omega)
  have lq : Tendsto (fun u : ℝ => Real.log (p₀ * u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop h0)
  simp only [Seed.root_time, neg_div]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp lq).atTop_div_const (by norm_num))

theorem seedReq_eventual (hp : 1 ≤ p₀) : (seedReq p₀).Eventual := by
  intro n I V K _ f H hH
  have h := ((root_time_tendsto hp).const_mul H).const_mul f.d
  rw [mul_zero, mul_zero] at h
  exact (h.eventually (gt_mem_nhds (inv_pos.mpr (sliceIndex_pos n)))).mono fun _ h => h.le

variable (s : Sample p₀ W w z D n)

/-- The part of the background that is created after the initial time. -/
def seedError (r : ℝ) : Vec3 → Vec3 := s.partialVelocity 0 r - s.V

variable {s}

lemma start_time {r : ℝ} (hr : r ∈ Icc 0 s.duration) :
    r / s.factor ∈ Icc 0 (Parameters.T (Real.log (p₀*s.u)) 0) := by
  refine ⟨div_nonneg hr.1 s.positive.le, ?_⟩
  rw [div_le_iff₀ s.positive, mul_comm]
  exact hr.2.trans (mul_le_mul_of_nonneg_left (s.clock.bracket 0).2.le s.positive.le)

lemma partial_zero_eq (r : ℝ) : s.partialVelocity 0 r =
    s.factor⁻¹ • Endpoint.Period.unit (2*Real.pi) s.h.start.U (r / s.factor) := by
  change s.factor⁻¹ • Endpoint.Period.unit (2*Real.pi) (s.h.seq 0).stage.U (r / s.factor) = _
  rw [s.h.play.1]

theorem seed_smooth (hV : ∃ K, Seed.Field K s.V) {r : ℝ} (hr : r ∈ Icc 0 s.duration) :
    ContDiff ℝ ∞ (seedError s r) ∧ SpatiallyPeriodic (seedError s r) := by
  obtain ⟨K, hK⟩ := hV
  obtain ⟨sm, per⟩ := unit_slice s.h.init.background.input (start_time hr)
  rw [seedError, partial_zero_eq]
  refine ⟨(sm.const_smul s.factor⁻¹).sub hK.smooth.smooth, fun m x => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [per m x, hK.smooth.periodic m x]

/-- The background stays close to its initial value with two derivatives. -/
theorem seed_close (hV : ∃ K, Seed.Field K s.V) {r : ℝ} (hr : r ∈ Icc 0 s.duration) (x : Vec3) :
    ‖fderiv ℝ (seedError s r) x‖ ≤ s.f.d * (s.H * Parameters.T (Real.log (p₀*s.u)) 0) ∧
      ‖fderiv ℝ (fderiv ℝ (seedError s r)) x‖ ≤
        2*Real.pi * (s.f.d * (s.H * Parameters.T (Real.log (p₀*s.u)) 0)) := by
  obtain ⟨K, hK⟩ := hV
  have hc : 0 < 2*Real.pi := by positivity
  have ht := start_time hr
  have h0 : 0 ≤ s.H := zero_le_one.trans s.size
  have cost := mul_le_mul_of_nonneg_left ht.2 h0
  have hc' : 0 ≤ s.factor⁻¹ := (inv_pos.mpr s.positive).le
  have close := s.h.init.background.close _ ht ((2*Real.pi) • x)
  have close₂ := s.h.init.background.close₂ _ ht ((2*Real.pi) • x)
  rw [Seed.jet, Seed.jet, Prod.norm_def, max_le_iff] at close
  let U := s.h.start.U
  let u (t : ℝ) := Period.unit (2*Real.pi) U t
  let t := r / s.factor
  have zero : (0:ℝ) ∈ Icc 0 (Parameters.T (Real.log (p₀*s.u)) 0) := ⟨le_rfl, ht.1.trans ht.2⟩
  have sm {t : ℝ} (ht : t ∈ Icc 0 (Parameters.T (Real.log (p₀*s.u)) 0)) : ContDiff ℝ ∞ (u t) :=
    (unit_slice s.h.init.background.input ht).1
  have init : u 0 = s.factor • s.V := by
    rw [← congrFun (Period.unit_scale hc (fun _ : ℝ => s.factor • s.V)) 0]
    funext y
    exact congrArg ((2*Real.pi)⁻¹ • ·) (congrFun s.h.init.background.initial _)
  have e : seedError s r = fun y => s.factor⁻¹ • (u t y - u 0 y) := by
    funext y
    rw [seedError, partial_zero_eq, init]
    change s.factor⁻¹ • u t y - s.V y = s.factor⁻¹ • (u t y - s.factor • s.V y)
    rw [smul_sub, inv_smul_smul₀ s.positive.ne']
  have e₁ : fderiv ℝ (seedError s r) = fun y => s.factor⁻¹ •
      (fderiv ℝ (U t) ((2*Real.pi) • y) - fderiv ℝ (U 0) ((2*Real.pi) • y)) := by
    funext y
    have d {t} (ht : t ∈ Icc 0 (Parameters.T (Real.log (p₀*s.u)) 0)) : DifferentiableAt ℝ (u t) y := (sm (t := t) ht).differentiable (by simp) y
    rw [e, fderiv_fun_const_smul ((d ht).fun_sub (d zero)), fderiv_fun_sub (d ht) (d zero),
      Period.unit_deriv hc, Period.unit_deriv hc]
  have cost' := mul_le_mul s.h.amplitude_inv (close.2.trans cost) (norm_nonneg _) s.f.pos.le
  refine ⟨?_, ?_⟩
  · rw [e₁, norm_smul, Real.norm_of_nonneg hc']
    exact cost'
  · have d {t} (ht : t ∈ Icc 0 (Parameters.T (Real.log (p₀*s.u)) 0)) : DifferentiableAt ℝ (fun y => fderiv ℝ (U t) ((2*Real.pi) • y)) x := by
      have := ((sm (t := t) ht).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
      rwa [funext (Period.unit_deriv hc U t)] at this
    rw [e₁, fderiv_fun_const_smul ((d ht).fun_sub (d zero)), fderiv_fun_sub (d ht) (d zero),
      fderiv_comp_smul, fderiv_comp_smul, ← smul_sub, smul_comm, norm_smul, norm_smul,
      Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hc']
    exact mul_le_mul_of_nonneg_left (mul_le_mul s.h.amplitude_inv (close₂.trans cost)
      (norm_nonneg _) s.f.pos.le) hc.le

/-- Interpolation of two bounds for one block. -/
theorem middle_bound {a A B q : ℝ} (ha : 0 ≤ a) (hA : a ≤ A) (hB : a ≤ B) (h : A * B ≤ q) :
    a ≤ √q := Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul hA hB ha (ha.trans hA)])

/-- All blocks of the background error decay at one rate. -/
theorem background {φ : DyadicSymbol} (hφ : IsDyadicPartition φ) (hw : IsSmoothDivFree w) (Cs : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ s : Sample p₀ W w z D n, s.Meets (seedReq p₀) → s.Tame Cs →
      ∀ r ∈ Icc 0 s.duration, ∀ (k : ℕ) x,
        ‖dyadicBlock φ (k+1) (fun y => fderiv ℝ (s.partialVelocity 0 r) y - fderiv ℝ w y) x‖ ≤
          C * √((sliceIndex n)⁻¹) * √(2 ^ (-(k/4:ℝ))) := by
  obtain ⟨C₁, h₁, max₁⟩ := block_max (E := Vec3 →L[ℝ] Vec3) hφ
  obtain ⟨C₂, h₂, lip⟩ := block_lipschitz (E := Vec3 →L[ℝ] Vec3) hφ
  let K := 2 * Real.pi * (|Cs| + 1)
  have K0 : 0 < K := by positivity
  refine ⟨√(C₁*2*(C₂*K)), by positivity, fun n s small tame r hr k x => ?_⟩
  let ε := (sliceIndex n)⁻¹
  have e0 : 0 < ε := inv_pos.mpr (sliceIndex_pos n)
  have hc : 0 < 2*Real.pi := by positivity
  obtain ⟨se, pe⟩ := seed_smooth tame.field hr
  have close := seed_close tame.field hr
  obtain ⟨_, hK⟩ := tame.field
  let v : Vec3 → Vec3 := s.V - w
  have sv : ContDiff ℝ ∞ v := hK.smooth.smooth.sub hw.smooth
  have pv : SpatiallyPeriodic v := fun m y => by
    change s.V _ - w _ = _
    rw [hK.smooth.periodic m y, hw.periodic m y]; rfl
  have ph : Seed.physical v = fun y => Seed.physical s.V y - Seed.physical w y :=
    funext fun y => smul_sub (2*Real.pi) (s.V _) (w _)
  have sp {f : Vec3 → Vec3} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Seed.physical f) :=
    (hf.comp (contDiff_const_smul (2*Real.pi)⁻¹)).const_smul (2*Real.pi)
  have sV := sp hK.smooth.smooth
  have sw := sp hw.smooth
  have d₁ : fderiv ℝ (Seed.physical v) =
      fun y => fderiv ℝ (Seed.physical s.V) y - fderiv ℝ (Seed.physical w) y := by
    rw [ph]
    exact funext fun y => fderiv_fun_sub (sV.differentiable (by simp) y) (sw.differentiable (by simp) y)
  have v₁ (y : Vec3) : ‖fderiv ℝ v y‖ ≤ ε := by
    have h := s.near ((2*Real.pi) • y)
    rw [Seed.jet, Seed.jet, Prod.norm_def, max_le_iff] at h
    have h2 : ‖fderiv ℝ (Seed.physical s.V) ((2*Real.pi) • y) -
        fderiv ℝ (Seed.physical w) ((2*Real.pi) • y)‖ ≤ ε := h.2
    rwa [← congrFun d₁, Seed.physical_deriv, inv_smul_smul₀ hc.ne'] at h2
  have v₂ (y : Vec3) : ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ 2*Real.pi*|Cs| := by
    have h := tame.second ((2*Real.pi) • y)
    rw [← fderiv_fun_sub ((sV.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
      ((sw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _), ← d₁,
      Seed.physical_second, inv_smul_smul₀ hc.ne', norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hc).le, inv_mul_le_iff₀ hc] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self Cs) hc.le)
  let g : Vec3 → Vec3 := seedError s r + v
  have sg : ContDiff ℝ ∞ (fderiv ℝ g) := (se.add sv).fderiv_right (by simp)
  have g₁ : fderiv ℝ g = fun y => fderiv ℝ (seedError s r) y + fderiv ℝ v y :=
    funext fun y => fderiv_add (se.differentiable (by simp) y) (sv.differentiable (by simp) y)
  have b₁ (y : Vec3) : ‖fderiv ℝ g y‖ ≤ 2*ε := by
    rw [g₁]
    linarith [norm_add_le (fderiv ℝ (seedError s r) y) (fderiv ℝ v y), (close y).1.trans small, v₁ y]
  have b₂ (y : Vec3) : ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ K := by
    rw [g₁, fderiv_fun_add ((se.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)
      ((sv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y)]
    have h := (close y).2.trans (mul_le_mul_of_nonneg_left
      (small.trans (Sample.index_le (n := n))) hc.le)
    refine (norm_add_le _ _).trans ((add_le_add h (v₂ y)).trans_eq ?_)
    unfold K
    ring
  have lp (a b : Vec3) : ‖fderiv ℝ g a - fderiv ℝ g b‖ ≤ K * ‖a - b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => sg.differentiable (by simp) y) (fun y _ => b₂ y) (mem_univ b) (mem_univ a)
  have eq : (fun y => fderiv ℝ (s.partialVelocity 0 r) y - fderiv ℝ w y) = fderiv ℝ g := by
    have e : s.partialVelocity 0 r = g + w := by
      funext y
      change _ = s.partialVelocity 0 r y - s.V y + (s.V y - w y) + w y
      abel
    funext y
    have dg : DifferentiableAt ℝ g y := (se.add sv).differentiable (by simp) y
    rw [e, fderiv_add dg (hw.smooth.differentiable (by simp) y),
      add_sub_cancel_right]
  rw [eq, mul_assoc, ← Real.sqrt_mul e0.le, ← Real.sqrt_mul (by positivity)]
  refine middle_bound (norm_nonneg _) (max₁ _ _ _ b₁ x)
    (lip _ (by omega) _ sg (gradient_periodic (se.add sv)
      fun m y => congrArg₂ (· + ·) (pe m y) (pv m y)) K lp x) ?_
  have h1 : ((2:ℝ)^(k+1))⁻¹ ≤ 2^(-(k/4:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  calc
    _ = C₁*2*(C₂*K)*(ε*((2:ℝ)^(k+1))⁻¹) := by ring
    _ ≤ _ := by gcongr

end
end FractalPaper.Moment
