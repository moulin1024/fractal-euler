import FractalPaper.ControlFrameWords
import FractalPaper.ControlFrameGrowth

/-! Assemble the packet coefficients. Only the homogeneous estimate
depends on the support. All jets come from the same initial coordinates. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 1000000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Initial.Budget

variable {r : ℕ} {h D B τ : ℝ}

/-- A homogeneous estimate at each label supplies the last input to
the ABC mixed-word solver. The scalar weight does not change with order. -/
def toControl {s : Branch.Series T L K H U X k} {i : Initial s.d E} {S : Set Vec3}
    (b : i.Budget r h D) (hh : 0 < h) (hτ : 0 ≤ τ) {β δ : ℝ → ℝ}
    (pos : ∀ t ∈ Icc τ T, 0 < β t)
    (deriv : ∀ t ∈ Icc τ T, HasDerivWithinAt β (δ t) (Icc τ T) t)
    (contδ : ContinuousOn δ (Icc τ T)) (hb : 0 ≤ B)
    (stable : ∀ x ∈ S, ∀ y : ℝ → E,
      (∀ u ∈ Icc τ T, HasDerivWithinAt y
        (fixedTransverseGenerator (s.d.osc.strain u x) (i.lift u x) (i.read u x) (y u))
        (Icc τ T) u) →
      ∀ u ∈ Icc τ T, ∀ v ∈ Icc u T, ‖y v‖ / β v ≤ B * (‖y u‖ / β u)) :
    s.Control E S τ h r := by
  have sub : Icc τ T ⊆ I(T) := Icc_subset_Icc_left hτ
  exact {
    β := β
    δ := δ
    cont := HasDerivWithinAt.continuousOn deriv
    pos := pos
    deriv := deriv
    contδ := contδ
    J := i.lift
    R := i.read
    smoothJ := i.smooth_lift.mono (prod_mono sub Subset.rfl)
    smoothR := i.smooth_read.mono (prod_mono sub Subset.rfl)
    evolution := fun x _ ht => (i.evolves x (sub ht)).mono sub
    left := fun x _ ht => i.read_lift (sub ht) x
    right := fun x _ ht => i.lift_read (sub ht) x
    B := B
    C := genCost r K D
    CJ := liftCost r K D
    CR := readCost r K D
    CA := pressureA r K D
    CB := pressureB r K D
    stableSize := hb
    coefficientSize := (b.wordsG hh hτ).1
    frameJ := b.wordsJ hτ
    frameR := b.wordsR hh hτ
    pressureA := b.wordsA hh hτ
    pressureB := b.wordsB hh hτ
    stable := fun p hp => stable p.1 hp
    generator := fun w hw _ p _ t ht => (b.wordsG hh hτ).2 w hw ⟨t,ht⟩ p
  }

end Initial.Budget

end
end FractalPaper.Control
