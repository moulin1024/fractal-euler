import FractalPaper.DiniInterior
import FractalPaper.DiniTime

/-! Boundary moduli of the actual physical solutions. One neighborhood
works for every order and for all four fields. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
open NormedSpace (normalize)
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀

local notation "M₀" => Parameters.M q₀
namespace Realization
variable (h : Realization a Hv f t c)

theorem interior_moduli (clock : Clock p₀ u t) :
    ∃ O : Set (ℝ × Vec3), IsOpen O ∧ {t} ×ˢ (h.flow t '' h.labels) ⊆ O ∧
      LogModulus (fun z => normalize (h.observedGradient z)) (O ∩ (Ico 0 t ×ˢ univ)) ∧
      LogModulus (fun z => ‖h.observedGradient z‖⁻¹) (O ∩ (Ico 0 t ×ˢ univ)) := by
  obtain ⟨O,ho,cover,lb⟩ := (h.terminal_cone clock).neighborhood
    (fun _ hy => h.directions_frame hy)
  have both := h.interior_pair clock (S := O ∩ (Ico 0 t ×ˢ univ))
    (fun _ hz => hz.2.1) (fun z hz => (lb z hz).1)
  refine ⟨O,ho,cover,both.of_dist_le one_pos ?_,both.of_dist_le one_pos ?_⟩
  · intro x _ y _
    rw [one_mul,observedPair,observedPair,Prod.dist_eq]
    exact le_max_left _ _
  · intro x _ y _
    rw [one_mul,observedPair,observedPair,Prod.dist_eq]
    exact le_max_right _ _

end Realization

namespace Sample
variable {n : ℕ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ} (s : Sample p₀ W w z D n)

theorem neighborhood : NeighborhoodModulus s.U s.duration (s.X s.duration '' s.labels) s.A s.K := by
  obtain ⟨O,ho,cover,hp,hj⟩ := s.h.interior_moduli s.clock
  exact s.neighborhoodModulus_of_internal ho cover hp hj

end Sample

end
end FractalPaper.Bands
