import FractalPaper.SlowPropagation
import FractalPaper.SlowScale
import FractalPaper.SlowGeometry
import FractalPaper.ControlLaunch

/-! The two errors on one label of the actual launch. The uncut wave is
read in the same coordinates used by the transverse hierarchy. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Slow
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H B h t τ δ : ℝ} {U : Velocity} {X : ℝ → Velocity} {k x : Vec3}

variable {ι : Type*} {ρ M : ℝ} {a κ : ι → ℝ → Vec3} {o : ι → Vec3}
variable (u : Launch L K H T U X 0 o τ h ρ κ a)

structure CloseAt (K : ℝ) (M M₀ : Vec3 →L[ℝ] Vec3) (a b k l : Vec3) : Prop where
  velocity : ‖b-a‖ ≤ (cost/K^17)*‖a‖
  carrier : ‖l-k‖ ≤ (cost/K^17)*‖k‖
  strain : ‖M-M₀‖ ≤ cost/K^17

theorem on_label (bg : Background T L B H U X) (hpow : B^25 ≤ K)
    (j : ι) (hx : x ∈ u.b.c.S j)
    {y : ℝ → Two} (init : y τ = u.i.read τ x (a j τ))
    (ode : ∀ t ∈ Icc τ T, HasDerivWithinAt y (u.i.generatorAt x t (y t)) (Icc τ T) t)
    (ht : t ∈ Icc τ T) :
    CloseAt K (u.d.osc.strain t x) (u.d.osc.strain t (o j))
      (a j t) (u.i.lift t x (y t)) (κ j t) (h • u.d.osc.covector t x) := by
  have he := u.prepared.equal j x hx
  have hk := ((u.prepared.germ j x hx).self_of_nhds).trans
    (u.prepared.germ j _ (u.b.center j)).self_of_nhds.symm
  have p : Pair u.i x (o j) B (gap B K) :=
    compare u.i bg (u.prepared.J _) (u.prepared.R _) he.1 he.2 hk (by
      obtain ⟨n,hn⟩ := (u.b.ball j x).mp hx
      exact ⟨n,hn.trans u.small⟩)
  have w := u.waves
  have ref := reference_of_background u.d (o j) u.start.1 (w.covector j)
    (w.wave j) (w.orthogonal j) (w.lower j) (w.upper j) (w.pos j) (w.ratio j)
  obtain ⟨hs,ha,hl,hm⟩ := Slow.budget p.size ref.size hpow u.threshold
  have ht' : t ∈ I(T) := ⟨u.start.1.trans ht.1,ht.2⟩
  refine ⟨(p.coordinate_error u.start u.positive (u.prepared.J _) (u.prepared.R _)
    ref (u.center j) hs init ode ht).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)),?_,(p.strain _ ht').trans hm⟩
  rw [← u.center j t ht,← smul_sub,norm_smul,norm_smul,mul_left_comm (cost/K^17)]
  exact mul_le_mul_of_nonneg_left ((p.carrier t ht').trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) (norm_nonneg _)

end
end FractalPaper.Control.Slow
