import FractalPaper.SeedGalerkin
import FractalPaper.SeedGalerkinBand
import FractalPaper.SeedInput
import FractalPaper.SeedSchedule

/-! The physical input on the initial slab, uniform over the solenoidal
trigonometric fields inside the initial band with given Sobolev bounds. This
covers a fixed polynomial and the truncations of a smooth field. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Seed
noncomputable section

set_option maxHeartbeats 800000

open Parameters Endpoint Endpoint.Period Exist

def physical (v : Vec3 → Vec3) := scale (2*π) (fun _ : ℝ => v) 0

theorem physical_deriv (v : Vec3 → Vec3) (x : Vec3) :
    fderiv ℝ (physical v) x = fderiv ℝ v ((2*π)⁻¹ • x) := by
  simpa only [unit_eq_scale,inv_inv,physical] using
    unit_deriv (show 0 < (2*π)⁻¹ by positivity) (fun _ => v) 0 x

theorem physical_second (v : Vec3 → Vec3) (x : Vec3) :
    fderiv ℝ (fderiv ℝ (physical v)) x =
      (2*π)⁻¹ • fderiv ℝ (fderiv ℝ v) ((2*π)⁻¹ • x) := by
  rw [funext (physical_deriv v),fderiv_comp_smul]

structure Start (p₀ : ℕ) (u H : ℝ) (v : Vec3 → Vec3) (U : Velocity) (X : ℝ → Velocity)
    (P : Pressure) : Prop where
  input : Control.Seed.InputStep (Real.exp u) (M (Real.log (p₀*u)) 0)
    (H+2) H (T (Real.log (p₀*u)) 0) p₀ U X P
  initial : U 0 = physical v
  close : ∀ t ∈ Icc 0 (T (Real.log (p₀*u)) 0), ∀ x, ‖jet (U t) x - jet (U 0) x‖ ≤ H*t
  close₂ : ∀ t ∈ Icc 0 (T (Real.log (p₀*u)) 0), ∀ x,
    ‖fderiv ℝ (fderiv ℝ (U t)) x - fderiv ℝ (fderiv ℝ (U 0)) x‖ ≤ H*t

/-- The Galerkin equation on the period 2π, with sharp cutoff at n+1. -/
def Solves (n : ℕ) (T : ℝ) (U : Velocity) : Prop :=
  ∃ w : ℝ → X, (∀ t, w t ∈ Gal n) ∧ (∀ m, ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun t => toH m (w t)) (toH m (proj n (quad (w t)))) (Icc 0 T) t) ∧
    U = scale (2*π) fun t => (w t : Vec3 → Vec3)

theorem twice_pi : 1 ≤ 2*π := by linarith [Real.pi_gt_three]

/-- The Sobolev embedding of two derivatives. -/
def embed : ℝ := max (max cS (VectorEmbedding.C 1)) (VectorEmbedding.C 2)

theorem embed_pos : 0 < embed := lt_max_of_lt_left (lt_max_of_lt_left cS_pos)

theorem jet_three (u : X) (x : Vec3) : ‖jet (u : Vec3 → Vec3) x‖ ≤ embed * nm 3 u :=
  jet_bound.mpr ⟨(sup_le u x).trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
    (nm_mono (by norm_num) u) (nm_nonneg _ _) embed_pos.le),(fderiv_le u x).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (nm_nonneg _ _))⟩

theorem second_four (u : X) (x : Vec3) :
    ‖fderiv ℝ (fderiv ℝ (u : Vec3 → Vec3)) x‖ ≤ embed * nm 4 u := by
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact (jet_le 2 u x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (nm_nonneg _ _))

/-- The Galerkin solution with its pressure. The residual is the part of the
projected quadratic term outside the Galerkin space. -/
theorem Flow.evolution {k n : ℕ} {L T C : ℝ} {w : ℝ → X} (h : Flow k n T C w) (hT : 0 < T)
    (hL : (n:ℝ)+1 ≤ L) :
    Evolution L T (fun t => (w t : Vec3 → Vec3)) (fun t => pressure (quad (w t)))
      (fun t => (defect n (w t) : Vec3 → Vec3)) where
  smooth := Smooth.joint (h.smooth hT)
  reg := (h.smooth hT).quad.pressure
  periodic t _ := periodic_field (w t)
  per t _ := (pressure_pot _).2.1
  residual t _ := smooth_periodic _
  band t _ := (band_of_trig (h.mem t).1).mono hL
  div t _ := mem_Sol.mp (h.mem t).2
  source t _ := mem_Sol.mp (Sol.sub_mem (proj_mem_Sol n _) (leray_mem _))
  momentum t ht := by
    funext x
    have d : HasDerivWithinAt (fun r => (w r : Vec3 → Vec3) x)
        ((proj n (quad (w t)) : Vec3 → Vec3) x) (Icc 0 T) t :=
      (ev 0 x).hasFDerivAt.comp_hasDerivWithinAt t (h.deriv 2 t ht)
    unfold momentumResidual materialAcceleration
    rw [d.derivWithin (uniqueDiffOn_Icc hT t ht),(pressure_pot _).2.2.2,← adv_apply]
    have q : quad (w t) = -adv (w t) (w t) := quad_eq _
    change _ + _ + ((quad (w t) : Vec3 → Vec3) x - _) = (proj n (quad (w t)) : Vec3 → Vec3) x - _
    nth_rw 2 [q]
    change _ + _ + (-(adv (w t) (w t) : Vec3 → Vec3) x - _) = _
    abel

/-- The largest number of modes inside the band L. -/
def modes (L : ℝ) : ℕ := ⌊L⌋₊-1

theorem modes_bounds {L : ℝ} (hL : 2 ≤ L) : (modes L:ℝ)+1 ≤ L ∧ L-1 < (modes L:ℝ)+1 := by
  have e : (modes L:ℝ)+1 = ⌊L⌋₊ := by
    exact_mod_cast Nat.sub_add_cancel ((Nat.one_le_floor_iff L).mpr (one_le_two.trans hL))
  rw [e]
  exact ⟨Nat.floor_le (zero_le_two.trans hL),Nat.sub_one_lt_floor L⟩

/-- One power more than needed pays for the constant of the residual. -/
theorem modes_tail {L c : ℝ} {k : ℕ} (hL : 2 ≤ L) (hc : 0 ≤ c) (big : c*2^(k+1) ≤ L) :
    c*err (modes L)^(k+1) ≤ L^(-(k:ℝ)) := by
  have pos : 0 < L := zero_lt_two.trans_le hL
  have e : err (modes L) ≤ 2/L := by
    rw [err,inv_eq_one_div,div_le_div_iff₀ (by positivity) pos]
    linarith only [(modes_bounds hL).2,hL]
  calc
    _ ≤ c*(2/L)^(k+1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (err_pos _).le e _) hc
    _ = c*2^(k+1)/L*(L^k)⁻¹ := by
      rw [div_pow,pow_succ L]
      field_simp
    _ ≤ 1*(L^k)⁻¹ := mul_le_mul_of_nonneg_right ((div_le_one pos).mpr big) (by positivity)
    _ = _ := by rw [one_mul,Real.rpow_neg pos.le,Real.rpow_natCast]

theorem _root_.FractalPaper.Control.Seed.InputStep.weaken {L M N H B T : ℝ} {d : ℕ} {U : Velocity}
    {X : ℝ → Velocity} {P : Pressure} (a : Control.Seed.InputStep L M H B T d U X P)
    (le : M^(1/100:ℝ) ≤ N^(1/100:ℝ)) : Control.Seed.InputStep L N H B T d U X P :=
  { a with
    size := fun t ht x => (a.size t ht x).trans le
    grad := fun t ht x => (a.grad t ht x).trans le
    forward := fun t ht x => (a.forward t ht x).trans le
    backward := fun t ht x => (a.backward t ht x).trans le }

/-- One constant H, one lifespan S and one initial frequency serve all fields
inside the band with Sobolev bounds N. The bounds of the fields and of the
flow are fixed before the frequency. -/
theorem start_all {p₀ : ℕ} (hp : 1 ≤ p₀) (N : ℕ → ℝ) : ∃ S > (0:ℝ), ∃ H, 1 ≤ H ∧
    ∀ᶠ u in atTop, T (Real.log (p₀*u)) 0 ≤ S ∧
      4 * Real.exp H ≤ M (Real.log (p₀*u)) 0 ^ (1/100:ℝ) ∧
      ∀ v ∈ Gal (modes (Real.exp u)), (∀ m, nm m v ≤ N m) →
      ∃ U X P, Start p₀ u H v U X P ∧ Solves (modes (Real.exp u)) (T (Real.log (p₀*u)) 0) U ∧
        Control.Seed.InputStep (Real.exp u) (Real.exp (100*H)) (H+2) H
          (T (Real.log (p₀*u)) 0) p₀ U X P ∧
        ∀ t ∈ Icc 0 (T (Real.log (p₀*u)) 0), ∀ x, ‖fderiv ℝ (gradient (P t)) x‖ ≤ H := by
  obtain ⟨S,hS,C,hC,flow⟩ := exists_flow N (2*p₀)
  let E := embed*C
  have hE : 0 ≤ E := mul_nonneg embed_pos.le hC
  let H := 1+2*π*(2*E)
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have two : 2*π*E ≤ H := by
    have := mul_nonneg Real.pi_pos.le hE
    unfold H
    linarith only [this]
  refine ⟨S,hS,H,hH,?_⟩
  filter_upwards [eventually_slab hp hH hS,
    eventually_slab hp (by linarith only [hH] : 1 ≤ H+2) hS,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2*π*E*2^(2*p₀+1)))]
    with u slab room hL big
  obtain ⟨short,life,small,cost⟩ := slab
  have four : 4 * Real.exp H ≤ M (Real.log (p₀*u)) 0 ^ (1/100:ℝ) := by
    refine le_trans ?_ room.2.2.2
    rw [Real.exp_add H 2,mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos H).le
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    exact (by norm_num : (4:ℝ) = (1+1)^2).le.trans
      (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1:ℝ)) 2)
  refine ⟨life,four,fun v hv hN => ?_⟩
  let L := Real.exp u
  let t₀ := T (Real.log (p₀*u)) 0
  have ht : 0 < t₀ := by unfold t₀; rw [root_time]; positivity
  let n := modes L
  obtain ⟨up,-⟩ := modes_bounds hL
  obtain ⟨w,w₀,f⟩ := flow n v hv hN
  replace f := f.mono life
  have tail : 2*π*(embed*(err n^(2*p₀+1)*C)) ≤ L^(-2*(p₀:ℝ)) := by
    refine le_trans (le_of_eq ?_) ((modes_tail hL (by positivity) big).trans_eq ?_)
    · unfold E n
      ring
    · push_cast
      rw [neg_mul]
  have hess (t : ℝ) (it : t ∈ Icc 0 t₀) (x : Vec3) :
      ‖fderiv ℝ (gradient (pressure (quad (w t)))) x‖ ≤ H := by
    have e : gradient (pressure (quad (w t))) = (quad (w t) - leray (quad (w t)) : X) :=
      funext (pressure_pot _).2.2.2
    rw [e]
    have b : nm 3 (quad (w t) - leray (quad (w t))) ≤ 2*C := by
      linarith only [nm_sub 3 (quad (w t)) (leray (quad (w t))),nm_leray 3 (quad (w t)),
        f.source t it]
    refine (jet_bound.mp (jet_three _ x)).2.trans ((mul_le_mul_of_nonneg_left b embed_pos.le).trans ?_)
    have := le_mul_of_one_le_left (show 0 ≤ 2*E by positivity) twice_pi
    unfold H
    linarith only [this,show embed*(2*C) = 2*E by unfold E; ring]
  have vel (t : ℝ) (it : t ∈ Icc 0 t₀) (x : Vec3) : 2*π*‖jet (w t : Vec3 → Vec3) x‖ ≤ H :=
    (mul_le_mul_of_nonneg_left ((jet_three (w t) x).trans
      (mul_le_mul_of_nonneg_left (f.size t it) embed_pos.le)) (by positivity)).trans two
  have res (t : ℝ) (it : t ∈ Icc 0 t₀) (x : Vec3) :
      2*π*‖jet (defect n (w t) : Vec3 → Vec3) x‖ ≤ L^(-2*(p₀:ℝ)) :=
    (mul_le_mul_of_nonneg_left ((jet_three (defect n (w t)) x).trans
      (mul_le_mul_of_nonneg_left (f.error t it) embed_pos.le)) (by positivity)).trans tail
  obtain ⟨X,hX⟩ := input (f.evolution ht up) ht short small hH
    (M := Real.exp (100*H)) (by rw [← Real.exp_mul]; ring_nf; rfl) hess vel res
  have init : scale (2*π) (fun t => (w t : Vec3 → Vec3)) 0 = physical v := by
    rw [← w₀]
    rfl
  have near (t : ℝ) (it : t ∈ Icc 0 t₀) : 2*π*(embed*nm 4 (w t - w 0)) ≤ H*t := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (f.close t it) embed_pos.le)
      (by positivity)).trans ?_
    rw [← mul_assoc embed,← mul_assoc]
    exact mul_le_mul_of_nonneg_right two it.1
  have cost' : Real.exp (100*H) ^ (1/100:ℝ) ≤ M (Real.log (p₀*u)) 0 ^ (1/100:ℝ) := by
    rw [← Real.exp_mul]
    exact (Real.exp_le_exp.mpr (by linarith only)).trans cost
  refine ⟨_,X,_,⟨hX.weaken cost',init,fun t it x => ?_,fun t it x => ?_⟩,
    ⟨w,f.mem,f.deriv,rfl⟩,hX,fun t it x => by
      rw [scale_hessian_at (by positivity) (f.evolution ht up).reg it]
      exact hess t it _⟩
  · rw [init]
    refine (scale_jet (fun t => (w t : Vec3 → Vec3)) (fun _ => v) t x).trans (le_trans ?_ (near t it))
    rw [← w₀,← jet_sub (smooth_periodic _) (smooth_periodic _)]
    exact mul_le_mul_of_nonneg_left ((jet_three (w t - w 0) _).trans
      (mul_le_mul_of_nonneg_left (nm_mono (by norm_num) _) embed_pos.le)) (by positivity)
  · rw [init]
    change ‖fderiv ℝ (fderiv ℝ (physical (w t))) x - fderiv ℝ (fderiv ℝ (physical v)) x‖ ≤ _
    rw [physical_second,physical_second,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    have d : fderiv ℝ (fderiv ℝ (w t : Vec3 → Vec3)) ((2*π)⁻¹ • x) -
        fderiv ℝ (fderiv ℝ (v : Vec3 → Vec3)) ((2*π)⁻¹ • x) =
        fderiv ℝ (fderiv ℝ ((w t - w 0 : Exist.X) : Vec3 → Vec3)) ((2*π)⁻¹ • x) := by
      rw [← w₀]
      have e : fderiv ℝ ((w t - w 0 : Exist.X) : Vec3 → Vec3) =
          fun y => fderiv ℝ (w t : Vec3 → Vec3) y - fderiv ℝ (w 0 : Vec3 → Vec3) y :=
        funext fun y => fderiv_fun_sub ((smooth_periodic (w t)).differentiable y)
          ((smooth_periodic (w 0)).differentiable y)
      rw [e,fderiv_fun_sub ((smooth_periodic (w t)).fderiv.differentiable _)
        ((smooth_periodic (w 0)).fderiv.differentiable _)]
    rw [d]
    have b := second_four (w t - w 0) ((2*π)⁻¹ • x)
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ twice_pi)).trans
      (b.trans ((le_mul_of_one_le_left ((norm_nonneg _).trans b) twice_pi).trans (near t it)))

/-- One initial frequency serves all fields with band D and bounds N. -/
theorem start {p₀ : ℕ} (hp : 1 ≤ p₀) (D : ℝ) (N : ℕ → ℝ) : ∃ H, 1 ≤ H ∧ ∀ᶠ u in atTop,
    ∀ v : X, v ∈ Sol → HasFourierBand D (v : Vec3 → Vec3) → (∀ m, nm m v ≤ N m) →
      ∃ U X P, Start p₀ u H v U X P := by
  obtain ⟨_,_,H,hH,all⟩ := start_all hp N
  refine ⟨H,hH,?_⟩
  filter_upwards [all,Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (D+1)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ))] with u hu hD hL v hv band hN
  obtain ⟨U,X,P,a,-⟩ := hu.2.2 v
    ⟨trig_of_band (band.mono (by linarith only [hD,(modes_bounds hL).2])),hv⟩ hN
  exact ⟨U,X,P,a⟩

end
end FractalPaper.Seed
