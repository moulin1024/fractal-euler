import FractalPaper.BandGeometry
import FractalPaper.BandPeriodicMass

/-! No two different limiting labels, or their terminal images,
represent the same point modulo the lattice. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

namespace Realization
variable {t : ℝ} (h : Realization a Hv f t c)

theorem inj_labels : InjOn toUnitTorus h.labels := by
  intro x hx y hy eq
  obtain ⟨v,hv⟩ := (toUnitTorus_eq_iff x y).mp eq
  let z := (h.seq 0).labels.z
  let R := ρ p₀ u W 0
  obtain ⟨i,hi⟩ := (h.mem_labels x).mp hx 0
  obtain ⟨k,hk⟩ := (h.mem_labels y).mp hy 0
  have tight : dist (z k + (2*π) • latticeVector v) (z i) ≤ R + R := by
    refine (dist_triangle _ ((2*π) • x) _).trans (add_le_add ?_ hi)
    rw [hv,smul_add,dist_add_right,dist_comm]
    exact hk
  by_cases same : k = i
  · subst k
    by_cases zero : v = 0
    · simpa only [zero,show latticeVector 0 = 0 by ext; simp [latticeVector],add_zero] using hv
    have le := periodic_centres_gap (z i) zero
    rw [show latticeVector 0 = 0 by ext; simp [latticeVector],smul_zero,add_zero] at le
    have bound : R ≤ 1 := a.radius_small 0
    linarith only [tight,le,Real.pi_gt_three,bound]
  · have far : 12*R ≤ ‖z k - z i + (2*π) • latticeVector v‖ :=
      separation (h.seq 0).stage k i same v
    rw [dist_eq_norm,add_sub_right_comm] at tight
    have hr : 0 < R := radius_pos _ _ _ _
    linarith only [tight,far,hr]

theorem inj_image : InjOn toUnitTorus (h.flow t '' h.labels) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
  obtain ⟨v,hv⟩ := (toUnitTorus_eq_iff _ _).mp eq
  rw [← h.evolution.flow_terminal_equivariant] at hv
  have hh := h.evolution.flow_terminal_homeo.injective hv
  exact congrArg (h.flow t) (h.inj_labels hx hy ((toUnitTorus_eq_iff _ _).mpr ⟨v,hh⟩))

end Realization

end
end FractalPaper.Bands
