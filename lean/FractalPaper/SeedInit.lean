import FractalPaper.SeedNear
import FractalPaper.SeedFrame

/-! Galerkin initialization at one root. The initial field is the truncation
of a smooth divergence-free field to the initial band, rescaled so that the
shear at the root has the transverse length that the first wave needs. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Seed
noncomputable section

set_option maxHeartbeats 800000

open Parameters Endpoint Endpoint.Period Exist

variable {p₀ : ℕ} {v : Vec3 → Vec3} {z : Vec3}

/-- The part of A e orthogonal to e. -/
def across (A : Vec3 →L[ℝ] Vec3) (e : Vec3) : Vec3 := A e - ⟪e,A e⟫_ℝ • e

theorem across_continuous (e : Vec3) : Continuous fun A : Vec3 →L[ℝ] Vec3 => across A e := by
  unfold across
  fun_prop

/-- The field on the unit period that a field of period 2π defines. -/
def lift (sv : ContDiff ℝ ∞ v) (pv : periodic (2*π) v) (dv : ∀ x, divergence v x = 0) : X :=
  ⟨unitField v,(unit_background sv pv dv).1.smooth,(unit_background sv pv dv).1.periodic⟩

/-- The divergence-free truncation of v to the frequencies |k| ≤ ⌊L⌋. -/
def truncated (sv : ContDiff ℝ ∞ v) (pv : periodic (2*π) v) (dv : ∀ x, divergence v x = 0)
    (L : ℝ) : Vec3 → Vec3 := physical (proj (modes L) (lift sv pv dv))

variable (sv : ContDiff ℝ ∞ v) (pv : periodic (2*π) v) (dv : ∀ x, divergence v x = 0)

theorem lift_sol : lift sv pv dv ∈ Sol := mem_Sol.mpr (unit_background sv pv dv).2

theorem modes_limit : Tendsto (fun u : ℝ => err (modes (Real.exp u))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun u => (err_pos _).le) ?_
    (tendsto_const_nhds.div_atTop (a := (2:ℝ)) Real.tendsto_exp_atTop)
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ))] with u hu
  rw [err,inv_eq_one_div,div_le_div_iff₀ (by positivity) (Real.exp_pos u)]
  linarith only [(modes_bounds hu).2,hu]

/-- The truncations converge in C¹, uniformly on the torus. -/
theorem truncated_close {ε : ℝ} (he : 0 < ε) : ∀ᶠ u in atTop, ∀ x,
    ‖jet (truncated sv pv dv (Real.exp u)) x - jet v x‖ ≤ ε := by
  let V := lift sv pv dv
  have lim := modes_limit.mul_const (2*π*(embed*nm 4 V))
  rw [zero_mul] at lim
  filter_upwards [lim.eventually (gt_mem_nhds he)] with u hu x
  have q := scale_jet (fun _ => (proj (modes (Real.exp u)) V : Vec3 → Vec3))
    (fun _ => (V : Vec3 → Vec3)) 0 x
  change ‖jet (truncated sv pv dv (Real.exp u)) x - jet (physical (unitField v)) x‖ ≤ _ at q
  rw [physical_unit] at q
  refine q.trans (le_trans ?_ hu.le)
  rw [norm_sub_rev,← jet_sub (smooth_periodic _) (smooth_periodic _)]
  have b := (jet_three (V - proj (modes (Real.exp u)) V) ((2*π)⁻¹ • x)).trans
    (mul_le_mul_of_nonneg_left (nm_sub_proj 3 _ (lift_sol sv pv dv)) embed_pos.le)
  calc
    _ ≤ 2*π*(embed*(err (modes (Real.exp u))*nm 4 V)) :=
      mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

/-- The starting flow. The direction e and the constants S and H depend only
on the field and the root. For all large initial frequencies L = exp u, the
data on the initial slab [0,T₀] are as stated. The constant H bounds the
Hessian of the pressure and is the constant of the linear growth in time. -/
theorem galerkin_init (hp : 1 ≤ p₀) (ne : fderiv ℝ v z ≠ 0) :
    ∃ e : Vec3, ‖e‖ = 1 ∧ ∃ S > (0:ℝ), ∃ H, 1 ≤ H ∧ ∀ᶠ u in atTop,
      let L := Real.exp u
      let T₀ := T (Real.log (p₀*u)) 0
      let w := truncated sv pv dv L
      let d := across (fderiv ℝ w z) e
      let r := Real.sqrt (1 + refK (Real.log (p₀*u)) 0 ^ 2) / ‖d‖
      d ≠ 0 ∧ 0 < T₀ ∧ T₀ ≤ min 1 S ∧ (H+2)*T₀^2 ≤ 1 ∧
      |Real.log r| ≤ sigma (Real.log (p₀*u)) 0 / 8 ∧
      ∃ (U : Velocity) (X : ℝ → Velocity) (P : Pressure),
        Start p₀ u H (r • (proj (modes L) (lift sv pv dv) : Vec3 → Vec3)) U X P ∧
        Solves (modes L) T₀ U ∧ U 0 = r • w ∧
        (∀ ε, (∀ x, ‖jet w x - jet v x‖ ≤ ε) → ∀ t ∈ Icc 0 T₀, ∀ x,
          ‖jet (U t) x - r • jet v x‖ ≤ H*t + r*ε) ∧
        (∀ t ∈ Icc 0 T₀, ∀ x,
          ‖jet (momentumResidual (Icc 0 T₀) U P t) x‖ ≤ L^(-2*(p₀:ℝ)) ∧
          ‖fderiv ℝ (gradient (P t)) x‖ ≤ H) ∧
        ∀ t ∈ Icc 0 T₀, ∀ x y, ‖jet (U t) x‖ + ‖fderiv ℝ (X 0 t) y‖ + ‖fderiv ℝ (X t 0) y‖ ≤
          M (Real.log (p₀*u)) 0 ^ (1/100:ℝ) := by
  have tr : LinearMap.trace ℝ Vec3 (fderiv ℝ v z).toLinearMap = 0 := by
    rw [← divergence_eq_trace_fderiv,dv]
  obtain ⟨e,he,hd⟩ := direction ne tr
  let V := lift sv pv dv
  let D (u : ℝ) := across (fderiv ℝ (truncated sv pv dv (Real.exp u)) z) e
  have grad : Tendsto (fun u => fderiv ℝ (truncated sv pv dv (Real.exp u)) z) atTop
      (𝓝 (fderiv ℝ v z)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [truncated_close sv pv dv (half_pos hε)] with u hu
    rw [dist_eq_norm]
    exact ((norm_snd_le _).trans (hu z)).trans_lt (half_lt_self hε)
  have lim : Tendsto D atTop (𝓝 (across (fderiv ℝ v z) e)) :=
    ((across_continuous e).tendsto _).comp grad
  have pos : 0 < ‖across (fderiv ℝ v z) e‖ := norm_pos_iff.mpr hd
  have rot := rotation_limit_of_tendsto hp pos lim.norm
  obtain ⟨S,hS,H,hH,all⟩ := start_all hp fun m => 2/‖across (fderiv ℝ v z) e‖ * nm m V
  refine ⟨e,he,S,hS,H,hH,?_⟩
  filter_upwards [all,rotation_log_bound hp (one_div_pos.mpr pos) rot,
    rot.eventually (gt_mem_nhds (div_lt_div_of_pos_right (by norm_num : (1:ℝ) < 2) pos)),
    lim.norm.eventually (lt_mem_nhds pos)] with u hu log up low
  obtain ⟨life,four,run⟩ := hu
  intro L T₀ w d r
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (by positivity)) low
  obtain ⟨U,X,P,a,sol,b,hess⟩ := run (r • proj (modes L) V) ((Gal _).smul_mem _ (proj_mem _ _))
    fun m => by
      rw [nm_smul,abs_of_pos hr]
      exact mul_le_mul up.le (nm_proj m _ _) (nm_nonneg _ _) (by positivity)
  have e₁ : Real.exp (100*H) ^ (1/100:ℝ) = Real.exp H := by rw [← Real.exp_mul]; ring_nf
  have hexp : H ≤ Real.exp H := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp H)
  have init : U 0 = r • w := a.initial.trans (physical_scale _ r)
  refine ⟨norm_pos_iff.mp low,b.pos,le_min b.short life,b.small,log,U,X,P,a,sol,init,?_,?_,?_⟩
  · intro ε close t ht x
    exact a.g2 hr close t ht x
  · exact fun t ht x => ⟨jet_bound.mpr ⟨b.residual t ht x,b.resgrad t ht x⟩,hess t ht x⟩
  · intro t ht x y
    have h₁ := jet_bound.mpr ⟨b.size t ht x,b.grad t ht x⟩
    have h₂ := b.forward t ht y
    have h₃ := b.backward t ht y
    rw [e₁] at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃,four,Real.exp_pos H]

end
end FractalPaper.Seed
