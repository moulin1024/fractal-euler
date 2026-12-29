import FractalPaper.SliceOrigin
import FractalPaper.Revised

/-! The remaining terminal assertions for a single physical sample. All
other fields of Member come from its evolution, geometry and Sobolev
trace, with the original physical time and unit-period coordinates. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal NNReal Topology InnerProductSpace

namespace FractalPaper.Bands.Sample

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ≥0}

structure Remaining (s : Sample p₀ W w z (D:ℝ) n) (a k : Vec3 → Vec3) : Prop where
  cone : Limits.TerminalCone s.U s.X s.duration s.labels a k
  frame : ∀ y ∈ s.X s.duration '' s.labels, ‖a y‖ = 1 ∧ ‖k y‖ = 1 ∧ ⟪k y, a y⟫_ℝ = 0
  far_field : ∀ K : Set Vec3, IsCompact K →
    Disjoint K (periodize (s.X s.duration '' s.labels)) →
    ∃ U : Set Vec3, IsOpen U ∧ K ⊆ U ∧ (∀ m, ∀ x ∈ U, x + latticeVector m ∈ U) ∧
      ∃ T' > s.duration, ∃ (u' : Velocity) (P' : Pressure), IsLocalEulerSolution T' U u' P' ∧
        ∀ t ∈ Ico 0 s.duration, ∀ x ∈ U, u' t x = s.U t x
  regularity : BoundaryRegularity s.U s.duration (s.X s.duration '' s.labels) a k
  common : Limits.CommonPair (s.U s.duration) (s.X s.duration '' s.labels) a k

theorem member (s : Sample p₀ W w z (D:ℝ) n) {a k : Vec3 → Vec3} (h : Remaining s a k) :
    Member D s.U s.P s.duration s.X s.labels a k where
  toEvolution := s.evolution
  null := s.geometry.1.null
  cone := h.cone
  frame := h.frame
  singular_compact := s.geometry.1.compact
  singular_nonempty := s.geometry.1.nonempty
  singular_point := fun hd => ⟨z,s.point (by exact_mod_cast hd)⟩
  singular_cantor := fun hd => s.geometry.1.cantor (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr hd))
  dim_lag := s.geometry.1.dim.trans ENNReal.ofReal_coe_nnreal
  far_field := h.far_field
  sobolev := by
    intro p hp
    have tr := (s.regularity.2 p hp).1 s.duration (right_mem_Icc.mpr s.time_pos.le)
    refine ⟨tr.2.1,?_⟩
    rw [← nhdsWithin_Ico_eq_nhdsLT s.time_pos]
    exact tr.2.2.2.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  regularity := h.regularity
  common := h.common

end FractalPaper.Bands.Sample
