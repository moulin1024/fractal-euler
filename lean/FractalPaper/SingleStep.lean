import FractalPaper.ShearFlow
import FractalPaper.StepInput
import FractalPaper.StagePaper

/-! The physical one-step lemma. Use the actual least Hessian ceiling
of the parent on the current slab. The pressure and derivative bounds
pass directly to the next slab. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T
open Branch.Polarization Transverse
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity}
open Branch.Series.Scheme StepTail
variable {ψ : Vec3 → ℝ} {Λ Q b B : ℝ} {P : Pressure} {d r : ℕ}
variable {σ : Symbol ψ} {G : Gate σ} {ε : ℝ}

theorem Schedule.scale (q : Schedule G L Λ M h d r) : Scale L Λ h d r := by
  have sc := G.series.scale q.degree q.next ((le_max_left _ _).trans q.large)
  rwa [← q.freq, ← q.high, ← q.wave] at sc

structure Result (L Λ M T : ℝ) (r : ℕ) (U Y : Velocity) (X Z : ℝ → Velocity)
    (P p : Pressure) (R : Velocity) : Prop where
  stage : PhysicalStage (2*π) T Λ Y p R
  flow : IsLabelFlowOn Y Z I(T)
  residual : ∀ t ∈ I(T), ∀ x y, ‖R t x‖ + ‖fderiv ℝ (R t) y‖ ≤ Λ^(-2*(r:ℝ))
  pressure : curvature T p ≤ curvature T P + M^(-2:ℝ)
  hess : HessUpper T p (curvature T p)
  bounds : ∀ t₁ t₂ t₃ t₄, t₁ ∈ I(T) → t₂ ∈ I(T) → t₃ ∈ I(T) → t₄ ∈ I(T) →
    ∀ x₁ x₂ x₃ x₄, ‖Y t₁ x₁‖ + ‖fderiv ℝ (Y t₂) x₂‖ +
      ‖fderiv ℝ (Z 0 t₃) x₃‖ + ‖fderiv ℝ (Z t₄ 0) x₄‖ ≤ M^4
  increment : ∀ t ∈ I(T), ∀ x, ‖Y t x - U t x‖ ≤ Λ^(-(49/100:ℝ))
  motion : ∀ x t, t ∈ I(T) → ‖X t 0 (Z 0 t x)-x‖ ≤ (L*(M^10)^32)⁻¹/12

theorem Result.next {Y R : Velocity} {p : Pressure} {Z : ℝ → Velocity} {S M' : ℝ}
    (c : Result L Λ M T r U Y X Z P p R)
    (input : InputStep L M H B T d U X P) (hM : 1 ≤ M)
    (hm : M' = M^400) (hs : 0 < S) (le : S ≤ T)
    (slack : B + M^(-2:ℝ) + 1 ≤ H) :
    InputStep Λ M' H (B + M^(-2:ℝ)) S r Y Z p := by
  have sub : I(S) ⊆ I(T) := Icc_subset_Icc_right le
  have s := restrict_stage c.stage hs le
  have he : M'^(1/100:ℝ) = M^4 := by
    rw [hm,← Real.rpow_natCast_mul (zero_le_one.trans hM)]
    norm_num
  have len : H*S^2 ≤ 1 := by
    by_cases hH : 0 ≤ H
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le le 2) hH).trans input.small
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hH) (sq_nonneg _)).trans zero_le_one
  have hb : curvature T p ≤ B + M^(-2:ℝ) :=
    c.pressure.trans (add_le_add_left (curvature_spec input.pos input.hess).2 _)
  have bd (t : ℝ) (ht : t ∈ I(S)) (x : Vec3) :=
    c.bounds t t t t (sub ht) (sub ht) (sub ht) (sub ht) x x x x
  refine ⟨hs,le.trans input.short,len,slack,c.flow.mono sub,
    s.smooth_velocity,s.smooth_pressure,s.periodic_velocity,s.periodic_pressure,
    s.divergence_free,s.poisson,s.velocity_band,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht x w
    exact (c.hess t (sub ht) x w).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  all_goals intro t ht x
  all_goals first
    | rw [s.momentum t ht]
      linarith only [c.residual t (sub ht) x x,norm_nonneg (R t x),norm_nonneg (fderiv ℝ (R t) x)]
    | rw [he]
      linarith only [bd t ht x,norm_nonneg (Y t x),norm_nonneg (fderiv ℝ (Y t) x),
        norm_nonneg (fderiv ℝ (Z 0 t) x),norm_nonneg (fderiv ℝ (Z t 0) x)]

variable [Fintype ι]

abbrev Run.Delivers (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
    (v : f.Stage) (Z : ℝ → Velocity) :=
  Result L Λ M T r U (Period.scale (2*π) v.velocity) X Z P
    (scaleQ (2*π) v.pressure) (Period.scale (2*π) v.residual)

theorem realize (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
    (v : f.Stage) (q : Schedule G L Λ M h d r)
    (input : InputStep L M H B T d U X P) (w : Packets L M T τ U X z κ a)
    (out : f.Realizes v (curvature T P)) :
    ∃ Z, f.Delivers v Z := by
  have pa := input.parent q.scale
  obtain ⟨Z,hy,motion,_⟩ := child_flow f v out q pa w
  have bd := sum_bounds f v q pa hy w out
  unfold Run.Realizes at out
  obtain ⟨hc,hle⟩ := curvature_spec input.pos out.hessian
  have hn : 0 ≤ M^(-2:ℝ) := Real.rpow_nonneg (zero_le_one.trans q.one) _
  exact ⟨Z,out.stage,hy,out.residual,hle.trans (by linarith only [hn]),hc,bd,
    child_increment f v q,motion⟩

variable [Nonempty ι]

theorem single_root (q : Schedule G L Λ M h d r)
    (input : InputStep L M H B T d U X P) (w : Packets L M T 0 U X z κ a) :
    ∃ (f : Run σ L Λ M h H T 0 0 d r U X P z κ a (fun _ => 1))
      (v : f.Stage) (Z : ℝ → Velocity), f.Delivers v Z ∧
      ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (Period.scale (2*π) v.velocity t - U t) x‖ ≤
        6*M*(∑ j, (X 0 t '' packetSet L (M^10) (z j)).indicator (fun _ => (1:ℝ)) x) +
        Λ^(-(1/3:ℝ)) := by
  obtain ⟨f,v,out⟩ := root_step q (input.parent q.scale) w
  obtain ⟨Z,hZ⟩ := realize f v q input w out
  refine ⟨f,v,Z,hZ,?_⟩
  intro t ht x
  unfold Run.Realizes at out
  rw [← countAt_flow f.u ht x]
  simpa only [lt_self_iff_false,false_and,ite_false] using out.gradient_bound t ht x

variable {m : ℝ}

theorem single_successor (q : Schedule G L Λ M h d r)
    (input : InputStep L M H B T d U X P)
    (w : Packets L M T τ U X z κ a) (hm : 0 < m) (hm' : m ≤ M)
    (ht : τ + 1 / speed m ≤ T)
    (small : ∀ j t, t ∈ Icc τ (τ + 1 / speed m) → ‖a j t‖ ≤ Λ^(-40*(r:ℝ))) :
    ∃ (f : Run σ L Λ M h H T (laterStart τ m) (Λ^(-40*(r:ℝ))) d r U X P z κ a (laterCut τ m))
      (v : f.Stage) (Z : ℝ → Velocity),
      f.Delivers v Z ∧
      (∀ t, τ + 1 / speed m ≤ t → laterCut τ m t = 1) ∧
      (∀ j x, ‖x - z j‖ ≤ 4*(L*(M^10)^32)⁻¹ →
        f.graph.φ ((2*π)⁻¹ • x) = ⟪pull X z τ κ j,x-z j⟫_ℝ / h / (2*π)) ∧
      (∀ i ≤ d, ∀ t ∈ I(τ), Weighted i 1 (L^(-(d:ℝ) + (i:ℝ) + 41/10))
        (Period.scale (2*π) v.velocity t - U t)) ∧
      ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (Period.scale (2*π) v.velocity t - U t) x‖ ≤
        6*M*(if t ≤ τ then 0 else
          ∑ j, (X 0 t '' packetSet L (M^10) (z j)).indicator (fun _ => (1:ℝ)) x) +
        Λ^(-(1/3:ℝ)) := by
  have pa := input.parent q.scale
  obtain ⟨f,v,out,hc,hφ,early,hg⟩ := later_step q pa w hm hm' ht small
  have w' := w.restrict (lt_delay τ (speed_pos hm)).le (delay_lt (speed_pos hm) ht)
  obtain ⟨Z,hZ⟩ := realize f v q input w' out
  exact ⟨f,v,Z,hZ,hc,hφ,early,hg⟩

end
end FractalPaper.Control.Seed
