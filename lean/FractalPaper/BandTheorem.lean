import FractalPaper.BandGeometry

/-! Geometric part of the construction from a smooth solenoidal target.
One threshold works for every placement, with a common clock. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open scoped ContDiff
open Handover Endpoint.Period

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels} {V : Vec3 → Vec3}
    {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

structure Geometric (D : ℝ) (h : Realization a Hv f t c) : Prop where
  lag : LimitGeometry (ENNReal.ofReal D) h.labels
  phys : LimitGeometry (ENNReal.ofReal D) (h.flow t '' h.labels)
  volume : ∀ j, Layers.scalarVolume (population h.seq) (ρ p₀ u W) j ≤
    Real.exp (-(loss p₀ u W j))
  full : D = 3 → Tendsto (fun j => -Real.log
    (Layers.scalarVolume (population h.seq) (ρ p₀ u W) j) / loss p₀ u W j) atTop (𝓝 1)

theorem Realization.geometric (h : Realization a Hv f t c) {D : ℝ}
    (which : Prescription D c) (hr : Fintype.card I.Index = 1 ∨ Fintype.card I.Index = 4) :
    Geometric D h := by
  obtain ⟨hl,hp⟩ := h.geometry which
  refine ⟨hl,hp,h.population_slice hr,?_⟩
  rintro rfl
  exact h.built.three which (small_of_play h.play hr)

theorem single_geometry :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w : Vec3 → Vec3},
    ContDiff ℝ ∞ w → periodic (2*π) w → (∀ x, divergence w x = 0) →
    ∀ (z : Vec3) (ε : ℝ), 0 < ε →
    ∃ d v, Seed.Field d v ∧ Seed.Near v w ε ∧ ∃ f : Seed.Frame (Seed.single z) v,
      ∃ Hv, 1 ≤ Hv ∧ ∀ᶠ u in atTop, ∃ (a : Schedule p₀ u W) (t : ℝ), Clock p₀ u t ∧
        ∀ D c, Prescription D c → ∃ h : Realization a Hv f t c,
          Geometric D h ∧ (D = 0 → h.labels = {(2*π)⁻¹ • z}) := by
  obtain ⟨W₀,hm,run⟩ := Seed.single_tree
  refine ⟨W₀,hm,?_⟩
  intro W mw lw p₀ hp w sw pw dw z ε he
  obtain ⟨d,v,fv,near,f,available⟩ := run W mw lw p₀ hp sw pw dw z ε he
  obtain ⟨H,hH,real⟩ := realize hp available
  refine ⟨d,v,fv,near,f,H,hH,?_⟩
  filter_upwards [real] with u hu
  obtain ⟨a,t,clock,all⟩ := hu
  refine ⟨a,t,clock,fun D c which => ?_⟩
  obtain ⟨h⟩ := all c
  have one : Fintype.card (Seed.single z).Index = 1 := Fintype.card_unit
  refine ⟨h,h.geometric which (.inl one),?_⟩
  rintro rfl
  have atZero : ∀ i : (h.seq 0).labels.Index, (h.seq 0).labels.z i = z := by
    rw [h.play.1]
    exact fun _ => rfl
  obtain ⟨o⟩ := (h.seq 0).labels.populated
  exact (h.point which one o).trans (by rw [atZero])

open Four

theorem four_geometry :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w : Vec3 → Vec3},
    ContDiff ℝ ∞ w → periodic (2*π) w → (∀ x, divergence w x = 0) →
    ∀ z : Vec3, ∃ (b : Roots.Frame) (M : ℝ), 0 < M ∧ ∀ᶠ N in atTop,
      ∃ F : Forest p₀ W w z b M (mesh N),
        ∃ Hv, 1 ≤ Hv ∧ ∀ᶠ u in atTop, ∃ (a : Schedule p₀ u W) (t : ℝ), Clock p₀ u t ∧
          ∀ D c, Prescription D c → ∃ h : Realization a Hv F.frame t c,
            Geometric D h ∧ ∀ y : Vec3, ∃ o : Fin 4,
              Transverse F h.start h.seq t y o ∧ Drift F h.seq t y o := by
  obtain ⟨W₀,hm,run⟩ := four_tree
  refine ⟨W₀,hm,?_⟩
  intro W mw lw p₀ hp w sw pw dw z
  obtain ⟨b,M,hM,make⟩ := run W mw lw p₀ hp sw pw dw z
  refine ⟨b,M,hM,?_⟩
  filter_upwards [make] with N hN
  obtain ⟨F⟩ := hN
  obtain ⟨H,hH,real⟩ := realize_four hp F
  refine ⟨F,H,hH,?_⟩
  filter_upwards [real] with u hu
  obtain ⟨a,t,clock,all⟩ := hu
  refine ⟨a,t,clock,fun D c which => ?_⟩
  obtain ⟨h,obs⟩ := all c
  exact ⟨h,h.geometric which (.inr (Fintype.card_fin 4)),obs⟩

end
end FractalPaper.Bands
