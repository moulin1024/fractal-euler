import FractalPaper.TransferDynamics
import FractalPaper.TransferGain

/-! Recover the physical norms before choosing the terminal
normalization. A single frozen solution works for the whole interval. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

namespace Window
variable (h : Window s T l M Ω κ b J ε A E a k)
include h

theorem relative (d : Daughter s T l M Ω η A E a k u v)
    {z w : ℝ → ℝ} (f : IsFrozenAmplitude κ T z w) (hη : z 0 = η)
    (r : ℝ) (hr : r ∈ Icc 0 T) :
    let t := physical s Ω r
    1/2 ≤ ‖v t‖ ∧ ‖v t‖ ≤ 10*J^2 ∧
      |‖u t‖*‖v t‖/(M*z r) - 1| ≤ 1000000000*(4*ε)*J^11 := by
  let t := physical s Ω r
  let p := coordinatesK s Ω l a k v r
  let y := coordinatesA s Ω l M a k u r
  obtain ⟨hy,_,_,hl,hu,_,he⟩ := (h.accurate d).gain f hη r hr
  have ht := physical_mem s h.speed_pos hr
  have ho := h.parent.orthonormal ht
  have hp : p = zeta l (axes (a t) (k t)) (v t) := rfl
  have ha : y = amp l M (axes (a t) (k t)) (u t) := rfl
  have hv := (physical_norms h.stretch h.mass_pos ho hp ha hy).1
  refine ⟨hv.symm ▸ hl,hv.symm ▸ hu,?_⟩
  have eq : ‖u t‖ * ‖v t‖ / (M*z r) = rz κ (coordinatesA s Ω l M a k u) r / z r *
      polarSize l y * (normalSize l p / radius κ r) := by
    rw [norm_product h.stretch h.mass_pos ho hp ha hy κ r]
    change _ = (radius κ r * y 0) / z r * _ * _
    have hm := h.mass_pos
    have hz := f.pos r hr
    have hr' := radius_pos κ r
    field_simp
  rw [eq]
  exact he

end Window

end
end FractalPaper.Handover
