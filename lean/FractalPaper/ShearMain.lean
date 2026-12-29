import FractalPaper.StageMotion
import FractalPaper.ShearTail
import FractalPaper.RelativeLinear

/-! Extract the actual signed leading shear from the derivative of the
selected series. Its label direction is constant on each packet. -/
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

variable [Fintype ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
variable (v : f.Stage) (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
variable {Z : ℝ → Velocity} (hy : IsLabelFlowOn (Period.scale (2*π) v.velocity) Z I(T))
variable {t u : ℝ}

local notation "X₁" => chartFlow (2*π) X
local notation "U₁" => Period.unit (2*π) U
local notation "Z₁" => chartFlow (2*π) Z

def fast (t : ℝ) (x : Vec3) :=
  deriv (Carrier.wave f.hm).f (f.graph.φ x) • χ t • f.V t x

def principal (t : ℝ) (x : Vec3) :=
  rankOne ℝ (fast f t x) (f.u.d.osc.covector t x)

def shear (t : ℝ) (x : Vec3) :=
  (Control.G X₁ t x).comp ((principal f t x).comp (F X₁ t x))

/-- The modulation extracted from the graph has the same fast derivative
as the original orbit, without dividing by the wave or amplitude. -/
theorem fast_eq (ht : t ∈ I(T)) (x : Vec3) :
    fast f t x = deriv f.geometry.w.f (f.graph.φ x) • f.geometry.A t x := by
  have eq : (fun θ => (Carrier.wave f.hm).f θ • χ t • f.V t x) =
      fun θ => f.geometry.w.f θ • f.geometry.A t x :=
    funext fun θ => (f.data.velocity t ht x θ).symm.trans (f.geometry.velocity t ht x θ)
  have he := ((Carrier.wave f.hm).smooth.differentiable (by simp)
    (f.graph.φ x)).hasDerivAt.smul_const (χ t • f.V t x)
  rw [eq] at he
  exact he.unique ((f.geometry.w.smooth.differentiable (by simp) _).hasDerivAt.smul_const _)

theorem principal_bound (ht : t ∈ I(T)) (x : Vec3) : ‖principal f t x‖ ≤ 6*M := by
  rw [principal,norm_rankOne,fast_eq f ht x,norm_smul,Real.norm_eq_abs,mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) (f.geometry.slope _)).trans ?_
  rw [← f.data.frame]
  exact f.geometry.peak t ht x

theorem principal_zero (ht : t ∈ I(T)) (hx : x ∉ ⋃ i, f.u.b.c.S i) :
    principal f t x = 0 := by
  ext w : 1
  simp only [principal,fast,rankOne_apply,f.data.orbit.support t ht x hx,smul_zero,
    _root_.zero_apply]

theorem shear_apply (ht : t ∈ I(T)) (x w : Vec3) :
    shear f t x w =
      ⟪f.u.d.osc.covector 0 x,w⟫_ℝ • Control.G X₁ t x (fast f t x) := by
  simp only [shear,ContinuousLinearMap.comp_apply,principal,rankOne_apply,
    duality f.u.d ht,map_smul]

theorem fast_perp (ht : t ∈ I(T)) (x : Vec3) :
    ⟪f.u.d.osc.covector 0 x,Control.G X₁ t x (fast f t x)⟫_ℝ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left,← cov_eq f.u.d ht,fast,
    real_inner_smul_right,real_inner_smul_right,f.data.orbit.normal t ht x,mul_zero,mul_zero]

theorem shear_pair (ht : t ∈ I(T)) (hu : u ∈ I(T)) {y : Vec3} (j : ι)
    (hx : x ∈ f.u.b.c.S j) (hy : y ∈ f.u.b.c.S j) (w : Vec3) :
    shear f t x (shear f u y w) = 0 := by
  have he : f.u.d.osc.covector 0 x = f.u.d.osc.covector 0 y :=
    (f.u.prepared.germ j x hx).self_of_nhds.trans (f.u.prepared.germ j y hy).self_of_nhds.symm
  rw [shear_apply f ht,shear_apply f hu,he,real_inner_smul_right,fast_perp f hu,
    mul_zero,zero_smul]

theorem shear_zero (ht : t ∈ I(T)) (hx : x ∉ ⋃ i, f.u.b.c.S i) (w : Vec3) :
    shear f t x w = 0 := by
  simp only [shear,ContinuousLinearMap.comp_apply,principal_zero f ht hx,
    _root_.zero_apply,map_zero]

theorem rel_support (ht : t ∈ I(T)) (i : ι) (x : Vec3) :
    rel X₁ Z₁ t x ∈ f.u.b.c.S i ↔
    Z 0 t ((2*π) • x) ∈ X 0 t '' packetSet L (M^10) (z i) := by
  rw [← packet_flow_chart f.u ht i,rel]
  rfl

include q pa hy in
theorem shear_nilpotent (w : Packets L M T τ U X z κ a) (x : Vec3)
    (t : ℝ) (ht : t ∈ I(T)) (u : ℝ) (hu : u ∈ I(T)) (b : Vec3) :
    shear f t (rel X₁ Z₁ t x) (shear f u (rel X₁ Z₁ u x) b) = 0 := by
  by_cases hx : rel X₁ Z₁ t x ∈ ⋃ i, f.u.b.c.S i
  · by_cases hy' : rel X₁ Z₁ u x ∈ ⋃ i, f.u.b.c.S i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy'
      have e := one_packet f v q pa hy w ((2*π) • x) ht hu
        ((rel_support f ht i x).mp hi) ((rel_support f hu j x).mp hj)
      subst j
      exact shear_pair f ht hu i hi hj b
    rw [shear_zero f hu hy',map_zero]
  exact shear_zero f ht hx _

end
end FractalPaper.Control.Seed
