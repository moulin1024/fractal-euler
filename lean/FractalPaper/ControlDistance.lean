import FractalPaper.ControlPerturbNear

/-! Local variation and absorption at the physical packet radius. No
label Lipschitz bound is added to the background hypotheses. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 650000

variable {T L K H τ h : ℝ} {U : Velocity} {X : ℝ → Velocity} {k o x : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {κ a : ℝ → Vec3}

/-- Incompressibility and the velocity bound provide the trace and
matrix assumptions in the reference estimate. -/
theorem reference_of_background (d : Branch.Frame T L K H U X k) (o : Vec3)
    (hτ : 0 ≤ τ)
    (covector : ∀ t ∈ Icc τ T, HasDerivWithinAt κ
      (-(fderiv ℝ (U t) (X 0 t o)).adjoint (κ t)) (Icc τ T) t)
    (wave : ∀ t ∈ Icc τ T, HasDerivWithinAt a
      (affineWaveAmplitudeOperator (fderiv ℝ (U t) (X 0 t o)) (κ t) (a t)) (Icc τ T) t)
    (orthogonal : ∀ t ∈ Icc τ T, ⟪κ t,a t⟫_ℝ = 0)
    (lower : ∀ t ∈ Icc τ T, K⁻¹ ≤ ‖κ t‖)
    (upper : ∀ t ∈ Icc τ T, ‖κ t‖ ≤ K)
    (pos : ∀ t ∈ Icc τ T, 0 < ‖a t‖)
    (ratio : ∀ t ∈ Icc τ T, ∀ u ∈ Icc τ t, ‖a u‖ / ‖a t‖ ≤ K) :
    Reference τ T K (fun t => d.osc.strain t o) κ a := by
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left hτ
  refine ⟨d.bg.size,(sub_le_self T hτ).trans d.bg.short,?_,?_,?_,?_,
    orthogonal,lower,upper,pos,ratio⟩
  · intro t ht
    rw [strain_eq d (sub ht) o,← divergence_eq_trace_fderiv]
    exact d.bg.div _ (sub ht) _
  · intro t ht
    rw [strain_eq d (sub ht) o]
    exact d.bg.grad _ (sub ht) _
  · intro t ht
    rw [strain_eq d (sub ht) o]
    exact covector t ht
  · intro t ht
    rw [strain_eq d (sub ht) o]
    exact wave t ht

namespace Distance

section

private theorem gradient_lipschitz {u : Vec3 → Vec3} (cu : ContDiff ℝ ∞ u)
    {A : ℝ} (hb : ∀ z, ‖iteratedFDeriv ℝ 2 u z‖ ≤ A) (x y : Vec3) :
    ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ A * ‖x-y‖ := by
  have cu' : ContDiff ℝ ∞ (fderiv ℝ u) := cu.fderiv_right (by simp)
  have cd := cu'.differentiable (by simp)
  have he (z : Vec3) : ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ A := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hb z
  exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => cd z) (fun z _ => he z) (mem_univ y) (mem_univ x)

variable (d) {s t : ℝ}
include d

theorem flow_lipschitz (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x y : Vec3) :
    ‖fderiv ℝ (X s t) x - fderiv ℝ (X s t) y‖ ≤ flowCost 1 K * L * ‖x-y‖ := by
  refine gradient_lipschitz (FlowJets.smooth_transition d.bg.pos d.bg.flow d.bg.smooth
    d.bg.periodic hs ht) (fun z => ?_) x y
  simpa only [Nat.reduceSub,pow_one] using d.bg.transition 1 hs ht 2 (by decide) (by decide) z

theorem label_motion (ht : t ∈ Icc 0 T) (x y : Vec3) :
    ‖X 0 t x - X 0 t y‖ ≤ K * ‖x-y‖ := by
  have cf := FlowJets.smooth_transition d.bg.pos d.bg.flow d.bg.smooth
    d.bg.periodic (left_mem_Icc.mpr d.bg.pos.le) ht
  exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => cf.differentiable (by simp) z)
    (fun z _ => d.bg.forward _ ht z) (mem_univ y) (mem_univ x)

theorem strain_lipschitz (ht : t ∈ Icc 0 T) (x y : Vec3) :
    ‖d.osc.strain t x - d.osc.strain t y‖ ≤ rate 1 K * L * (K * ‖x-y‖) := by
  have hL := zero_le_one.trans d.bg.freq
  have hK := zero_le_one.trans d.bg.size
  have he (z : Vec3) : ‖iteratedFDeriv ℝ 2 (U t) z‖ ≤ rate 1 K * L := by
    have hu := d.bg.gradient_bound 1 ht 1 le_rfl z
    rwa [norm_iteratedFDeriv_fderiv,pow_one] at hu
  rw [strain_eq d ht,strain_eq d ht]
  exact (gradient_lipschitz (atTime d.bg.smooth ht) he _ _).trans
    (mul_le_mul_of_nonneg_left (label_motion d ht x y)
      (mul_nonneg (hK.trans (le_rate _ d.bg.size)) hL))

theorem flow_periodic (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    SpatiallyPeriodic (fderiv ℝ (X s t)) := by
  obtain ⟨_,hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic d.bg.pos
    (d.bg.smooth.of_le (by simp)) d.bg.periodic
  intro n x
  have he := congrArg (fun q : Vec3 → Vec3 => fderiv ℝ q x)
    (funext (d.bg.flow.add_latticeVector hl d.bg.periodic hs ht n))
  simpa only [fderiv_comp_add_right,fderiv_add_const] using he

theorem periodic_G (ht : t ∈ Icc 0 T) : SpatiallyPeriodic (G X t) := by
  intro n x
  have he := twistedSlice d.G t x 0 n
  rw [d.coframe _ ht,d.coframe _ ht] at he
  exact he

end

/-- A common jet cost for all first-order spatial differences. -/
def baseCost := FlowJets.C 2 * Bernstein.C 2 ^ 18

theorem base_pos : 0 < baseCost :=
  mul_pos (zero_lt_one.trans_le (FlowJets.C_ge_one _))
    (pow_pos (zero_lt_one.trans_le (Bernstein.one_le_C _)) _)

def threshold := 160 * baseCost

def delta (L K : ℝ) := flowCost 1 K * L * (K * (L*K^32)⁻¹)

theorem flow_coeff (K : ℝ) : flowCost 1 K = baseCost * K^18 := by
  change FlowJets.C 2 * (Bernstein.C 2 * K)^18 = _
  rw [baseCost,mul_pow,mul_assoc]

theorem delta_reduced (hL : 1 ≤ L) (hK : 1 ≤ K) :
    delta L K = baseCost / K^13 := by
  have hp := zero_lt_one.trans_le hK
  have hl := zero_lt_one.trans_le hL
  rw [delta,flow_coeff]
  field_simp

theorem rate_le (hK : 1 ≤ K) : rate 1 K ≤ flowCost 1 K := by
  have hr := hK.trans (le_rate 1 hK)
  exact (le_self_pow₀ hr (show 18 ≠ 0 by decide)).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hr) _) (FlowJets.C_ge_one 2))

theorem close_radius (d : Branch.Frame T L K H U X k)
    {t ρ : ℝ} (hr : 0 < ρ) (ht : t ∈ Icc 0 T)
    (hx : ∃ n, ‖(x + latticeVector n)-o‖ ≤ ρ) :
    ‖F X t x - F X t o‖ ≤ flowCost 1 K * L * (K*ρ) ∧ ‖G X t x - G X t o‖ ≤ flowCost 1 K * L * (K*ρ) ∧
      ‖d.osc.strain t x - d.osc.strain t o‖ ≤ flowCost 1 K * L * (K*ρ) := by
  obtain ⟨n,hn⟩ := hx
  have h0 := left_mem_Icc.mpr d.bg.pos.le
  have hL := zero_lt_one.trans_le d.bg.freq
  have hK := zero_lt_one.trans_le d.bg.size
  have hf := zero_lt_one.trans_le (flowCost_one 1 d.bg.size)
  have he : ‖X 0 t (x + latticeVector n) - X 0 t o‖ ≤ K * ρ :=
    (label_motion d ht _ _).trans (mul_le_mul_of_nonneg_left hn hK.le)
  refine ⟨?_,?_,?_⟩
  · unfold F
    rw [← flow_periodic d h0 ht n x]
    exact (flow_lipschitz d h0 ht _ _).trans (mul_le_mul_of_nonneg_left
      (hn.trans (le_mul_of_one_le_left (by positivity) d.bg.size)) (by positivity))
  · rw [← periodic_G d ht n x]
    exact (flow_lipschitz d ht h0 _ _).trans (mul_le_mul_of_nonneg_left he (by positivity))
  · rw [← d.osc.strain_periodic _ ht n x]
    exact (strain_lipschitz d ht _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (rate_le d.bg.size) hL.le)
        (mul_le_mul_of_nonneg_left hn hK.le) (by positivity) (by positivity))

theorem close_on_core (d : Branch.Frame T L K H U X k)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hx : ∃ n, ‖(x + latticeVector n)-o‖ ≤ (L*K^32)⁻¹) :
    ‖F X t x - F X t o‖ ≤ delta L K ∧ ‖G X t x - G X t o‖ ≤ delta L K ∧
      ‖d.osc.strain t x - d.osc.strain t o‖ ≤ delta L K :=
  close_radius d (by
    have hl := zero_lt_one.trans_le d.bg.freq
    have hk := zero_lt_one.trans_le d.bg.size
    positivity) ht hx

/-- The conservative K¹⁹ loss still leaves K⁻² in the absorption
factor. The threshold is absolute and independent of jet depth. -/
theorem absorb (hL : 1 ≤ L) (hK : 1 ≤ K) (hT : threshold ≤ K) :
    let b := delta L K
    (K*(4*K^5)*K)*(2*K^2*(b + (b + K*(2*K*b)) + b)) ≤ 1/4 := by
  have hp := zero_lt_one.trans_le hK
  have hc := base_pos
  have h₂ : 1 ≤ K^2 := one_le_pow₀ hK
  have hd : 0 ≤ delta L K := by rw [delta_reduced hL hK]; positivity
  intro b
  have h₁ : b ≤ K^2*b := le_mul_of_one_le_left hd h₂
  have hsum : b + (b + K*(2*K*b)) + b ≤ 5*K^2*b := by linarith only [h₁]
  calc
    _ ≤ (K*(4*K^5)*K)*(2*K^2*(5*K^2*b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = 40 * baseCost / K^2 := by
      unfold b
      rw [delta_reduced hL hK]
      field_simp
      ring
    _ ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity : 0 < K^2)]
      unfold threshold at hT
      linarith only [hT,le_self_pow₀ hK (show 2 ≠ 0 by decide)]

end Distance

namespace Initial
variable (i : Initial d E) [CompleteSpace E]

/-- Every label of a transported packet has the same weighted
propagation bound as in near_forward. The comparison and absorption
are consequences of the background and the prescribed radius. -/
theorem near_packet (hτ : 0 ≤ τ) (hh : 0 < h) (hJ : ‖i.J o‖ ≤ 1) (hR : ‖i.R o‖ ≤ 1)
    (ref : Reference τ T K (fun t => d.osc.strain t o) κ a)
    (init : h • d.osc.covector 0 o = (F X τ o).adjoint (κ τ))
    (hK : Distance.threshold ≤ K)
    (eJ : i.J x = i.J o) (eR : i.R x = i.R o)
    (eκ : d.osc.covector 0 x = d.osc.covector 0 o)
    (hx : ∃ n, ‖(x + latticeVector n)-o‖ ≤ (L*K^32)⁻¹)
    (y : ℝ → E) (hy : ∀ t ∈ Icc τ T, HasDerivWithinAt y
      (fixedTransverseGenerator (d.osc.strain t x) (i.lift t x) (i.read t x) (y t)) (Icc τ T) t)
    (u : ℝ) (hu : u ∈ Icc τ T) (v : ℝ) (hv : v ∈ Icc u T) :
    ‖y v‖ / ‖a v‖ ≤ Real.exp 1 * (K*(4*K^5)*K) * (‖y u‖ / ‖a u‖) := by
  have matchK := match_pullback hτ (hu.1.trans hu.2) ref init
  have small := (Distance.absorb d.bg.freq d.bg.size hK).trans (by norm_num : (1:ℝ)/4 ≤ 1)
  exact i.near_forward hτ hh hJ hR ref matchK small eJ eR eκ
    (fun _ ht => Distance.close_on_core d ⟨hτ.trans ht.1,ht.2⟩ hx) y hy u hu v hv

end Initial

end
end FractalPaper.Control
