import FractalPaper.BandEvolution
import FractalPaper.BandFlatDistance

/-! Uniform convergence of projected forward flows, up to and including the
terminal time. Equivariance on the common slab ensures that the choice of
lift used to define either flow is immaterial there. -/

open Filter Set TorusEuler
open scoped Real

namespace FractalPaper.Bands.Realization
noncomputable section

open Handover
local notation "Q" => UnitAddTorus (Fin 3)

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}
    (h : Realization a Hv f t c)

def approxFlow (j : ℕ) : Velocity :=
  Endpoint.Period.unit (2*π) ((h.seq j).stage.Z 0)

def torusApprox (j : ℕ) (s : ℝ) (y : Q) : Q :=
  toUnitTorus (h.approxFlow j s (toUnitTorus_surjective y).choose)

def torusFlow (s : ℝ) (y : Q) : Q :=
  toUnitTorus (h.flow s (toUnitTorus_surjective y).choose)

private theorem projected_apply {g : Vec3 → Vec3}
    (he : ∀ n x, g (x + latticeVector n) = g x + latticeVector n) (x : Vec3) :
    toUnitTorus (g (toUnitTorus_surjective (toUnitTorus x)).choose) = toUnitTorus (g x) := by
  obtain ⟨n,hn⟩ := (toUnitTorus_eq_iff _ _).mp
    (toUnitTorus_surjective (toUnitTorus x)).choose_spec
  exact (toUnitTorus_eq_iff _ _).mpr ⟨n,by rw [hn,he]⟩

theorem torusApprox_apply (clock : Clock p₀ u t) (j : ℕ) (s : ℝ) (hs : s ∈ Icc 0 t)
    (x : Vec3) : h.torusApprox j s (toUnitTorus x) = toUnitTorus (h.approxFlow j s x) := by
  refine projected_apply (g := h.approxFlow j s) ?_ x
  intro n y
  have eq := (h.seq j).stage.result.stage.flow_equivariant (h.seq j).stage.input.pos
    (h.seq j).stage.result.flow (left_mem_Icc.mpr (h.seq j).stage.input.pos.le)
    (Icc_subset_Icc_right (clock.bracket j).2.le hs) n ((2*π) • y)
  unfold approxFlow Endpoint.Period.unit
  rw [smul_add,eq,smul_add,inv_smul_smul₀ (by positivity : 2*π ≠ 0)]

theorem torusFlow_apply (clock : Clock p₀ u t) (s : ℝ) (hs : s ∈ Icc 0 t) (x : Vec3) :
    h.torusFlow s (toUnitTorus x) = toUnitTorus (h.flow s x) :=
  projected_apply (g := h.flow s) (h.play.unit_equivariant a.degree_two
    (by linarith only [a.hundred]) (fun j => (clock.bracket j).2.le) s hs) x

theorem uniform_flow_lift (clock : Clock p₀ u t) :
    TendstoUniformlyOn (fun j => Function.uncurry (h.approxFlow j))
      (Function.uncurry h.flow) atTop (Icc 0 t ×ˢ univ) :=
  Endpoint.Period.unit_uniform (U := fun j => (h.seq j).stage.Z 0)
    (h.play.flow_uniform a.degree_two (by linarith only [a.hundred])
      (fun j => (clock.bracket j).2.le))

/-- The convergence holds in the Euclidean geodesic distance of the flat torus. -/
theorem uniform_flow_flat (clock : Clock p₀ u t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ s ∈ Icc 0 t, ∀ y : Q,
      torusEuclideanDistance (h.torusApprox j s y) (h.torusFlow s y) < ε := by
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform_flow_lift clock) ε he] with j hj
  intro s hs y
  obtain ⟨x,rfl⟩ := toUnitTorus_surjective y
  rw [h.torusApprox_apply clock j s hs,h.torusFlow_apply clock s hs]
  refine (torusEuclideanDistance_le_lift _ _).trans_lt ?_
  rw [← dist_eq_norm,dist_comm]
  exact hj (s,x) ⟨hs,mem_univ _⟩

/-- Uniform convergence on the closed slab in the product metric. -/
theorem uniform_flow (clock : Clock p₀ u t) :
    TendstoUniformlyOn (fun j => Function.uncurry (h.torusApprox j))
      (Function.uncurry h.torusFlow) atTop (Icc 0 t ×ˢ univ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [h.uniform_flow_flat clock ε he] with j hj
  intro p hp
  rw [dist_comm]
  exact (dist_le_torusEuclideanDistance _ _).trans_lt (hj p.1 hp.1 p.2)

end
end FractalPaper.Bands.Realization
