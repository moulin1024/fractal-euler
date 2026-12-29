import FractalPaper.CostSelf
import FractalPaper.CostSites
import FractalPaper.CostPerimeter
import FractalPaper.CostShear
import FractalPaper.CostEnergy
import FractalPaper.CostFrozen
import FractalPaper.BandEvolution
import FractalPaper.Models

/-!
# Companion results on packet estimates and frozen models

The four parts are stated separately and proved together. Space is the unit torus. Passing from the
paper's period `2π` to period one multiplies a pressure Hessian bound `C' ρ³ A² |x - y|⁻⁵` by
`(2π)² (2π)³ (2π)⁻⁵ = 1` when the velocity is kept, so the constant `C'` is the same in both units.
The hypothesis `‖w‖∞ ≤ C h M` of the paper is the case `A = C h M`.
-/

open Filter Set Topology Asymptotics TorusEuler
open scoped ContDiff

namespace FractalPaper.Cost

open Bands Handover Control

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- **Frozen model (i).** The first clause says that the self-induced pressure is well defined. The
constant `C'` serves the pressure tail and the lattice sum. The last two clauses are the shear waves
with nonparallel covectors `e₁`, `e₂` and common polarization `e₃`. -/
def PartOne : Prop :=
  (∀ w : Vec3 → Vec3, IsSmoothDivFree w → ∃! P, IsSelfPressure w P) ∧
  (∃ C' : ℝ, 0 < C' ∧ PressureTail C' ∧
    ∀ (S : Finset (ℤ × ℤ)) (a ρ A : ℝ) (Y : ℤ × ℤ → Vec3) (w : ℤ × ℤ → Vec3 → Vec3)
      (P : ℤ × ℤ → Vec3 → ℝ), IsPlanarLattice S a Y → 0 < ρ → 2 * ρ ≤ a →
      (∀ m ∈ S, IsPacket (w m) (P m) (Y m) ρ A) → ∀ n ∈ S,
        ∑ m ∈ S.erase n, ‖fderiv ℝ (fderiv ℝ (P m)) (Y n)‖ ≤
          C' * ρ ^ 3 * A ^ 2 * (a ^ 5)⁻¹ * latticeConstant) ∧
  latticeConstant ∈ Ioo (5.09025 : ℝ) 5.09026 ∧
  (∀ (p : Plane) (a : ℝ) (m : ℕ), 0 < a → 0 < m →
    square p (m * a) = ⋃ i < m, ⋃ j < m, square (tileCorner p a i j) a ∧
    perimeter (square p (m * a)) = 1 / m *
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, perimeter (square (tileCorner p a i j) a)) ∧
  (∀ ξ : Vec3 → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → ∃ C : ℝ, 0 < C ∧
    ∀ h M : ℝ, 0 < h → h ≤ 1 → 0 < M → ∀ x : Vec3,
      ‖shearPair ξ h M x - shearLeading ξ h M x‖ ≤ C * (h ^ 2 * M) ∧
      ‖fderiv ℝ (fun y => shearPair ξ h M y - shearLeading ξ h M y) x‖ ≤ C * (h * M) ∧
      ‖fderiv ℝ (shearPair ξ h M) x (shearPair ξ h M x)‖ ≤ C * (h ^ 2 * M ^ 2)) ∧
  ∀ h M : ℝ, h ≠ 0 →
    LinearIndependent ℝ ![(EuclideanSpace.single 0 1 : Vec3), EuclideanSpace.single 1 1] ∧
    (∀ n : ℤ, h⁻¹ = 2 * Real.pi * n → SpatiallyPeriodic (shearPair (fun _ => 1) h M)) ∧
    (∀ x, shearPair (fun _ => 1) h M x =
      (h * M * (Real.sin (x 0 / h) + Real.sin (x 1 / h))) • EuclideanSpace.single 2 1) ∧
    ∀ x, fderiv ℝ (shearPair (fun _ => 1) h M) x (shearPair (fun _ => 1) h M x) = 0

/-- **Frozen model (ii).** A `Stage` is one step of the construction with its actual velocities `U`
before and `Y` after the step. In the notation of the paper `stageVolume S = V_j = N_j ρ_j³`,
`stageDuration p₀ u j = Δ_j`, `Carrier.width M = δ_j` and `exp (scaleQ p₀ u W (j + 1)) = L_j`. The
constant is absolute, and the correction in the exponent depends only on the parameters. -/
def PartTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p₀ : ℕ) (W : ℕ → ℝ), 400 ^ 3 ≤ p₀ → ∀ᶠ u : ℝ in atTop,
    let M := Parameters.M (Real.log (p₀ * u))
    (∀ {j : ℕ} {Hv : ℝ} {I : Labels} (S : Stage p₀ u Hv W j I),
      stageEnergy S ≤ ENNReal.ofReal (C * (stageDuration p₀ u j *
        (stageVolume S * (Carrier.width (M j) * M j ^ 2) +
          Real.exp (scaleQ p₀ u W (j + 1)) ^ (-(2 / 3 : ℝ)))))) ∧
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      (∀ {j : ℕ} {Hv : ℝ} {I : Labels} (S : Stage p₀ u Hv W j I),
        stageEnergy S ≤ ENNReal.ofReal (stageVolume S * M j ^ (-(5 / 2) + e j : ℝ))) ∧
      ∀ {Hv : ℝ} {I : ℕ → Labels} (S : ∀ j, Stage p₀ u Hv W j (I j)),
        Tendsto (fun j => stageEnergy (S j)) atTop (𝓝 0)

/-- **Frozen model (iii).** The pair `(z, w)` is the solution of `z' = w`, `w' = W z`, `w(0) = z(0)`,
which exists and is unique. The first clause holds along it. The second clause is the single-step
estimate at the cutoff `τ = 2 / √κ`, where `b ∈ [b₁, b₂]` expresses `b_* ≍ 1`, the number `θ` is the
damping factor and `2 / (√(2 b M) √κ)` is the physical duration. -/
def PartThree : Prop :=
  (∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ η : ℝ, 0 < η →
    (∃ z w, IsFrozenPair κ η z w) ∧
    (∀ z w z' w', IsFrozenPair κ η z w → IsFrozenPair κ η z' w' →
      EqOn z z' (Ici 0) ∧ EqOn w w' (Ici 0)) ∧
    ∀ z w, IsFrozenPair κ η z w →
      (∀ τ, 0 ≤ τ → couplingRatio κ τ (w τ / z τ) ∈ Icc (1 / √2) (1 + κ + 2 * √(2 * κ))) ∧
      1 < couplingRatio κ (1 / κ) (w (1 / κ) / z (1 / κ)) ∧
      0.18 < daughterRatio κ (2 / √κ) (w (2 / √κ) / z (2 / √κ))) ∧
  ∀ b₁ b₂ c : ℝ, 0 < b₁ → b₁ ≤ b₂ → 0 < c → ∃ C ν₀ : ℝ, 0 < C ∧ 0 < ν₀ ∧ ν₀ < 1 ∧
    ∀ κ b M ε₀ ν θ : ℝ, 0 < κ → κ ≤ 1 / 100 → b ∈ Icc b₁ b₂ → 0 < M → 0 < ε₀ →
      0 < ν → ν < ν₀ → 0 < θ → θ ≤ 1 → ∀ η z w, IsFrozenPair κ η z w →
      c * ν ^ (-(1 / 2) : ℝ) ≤ z (2 / √κ) / z 0 * θ →
      (2 / (√(2 * b * M) * √κ) ≤ ε₀ * κ → C * (ε₀ ^ 2)⁻¹ * |Real.log ν| ^ 6 ≤ M) ∧
      (2 / (√(2 * b * M) * √κ) ≤ ε₀ → C * (ε₀ ^ 2)⁻¹ * |Real.log ν| ^ 2 ≤ M)

/-- **Frozen model (iv).** -/
def PartFour : Prop :=
  ∀ (D : ℝ) (k u Δ : ℕ → ℝ), (∀ j, 0 < k j) → (∀ j, 0 < u j) → (∀ j, 0 < Δ j) →
    Tendsto k atTop atTop →
    ((fun j => k j ^ (-(3 - D)) * u j ^ 3 * k j) =Θ[atTop] fun _ => (1 : ℝ)) →
    (Δ =Θ[atTop] fun j => (u j * k j) ^ (-(1 / 2) : ℝ)) →
    (Tendsto (fun j => k j ^ (-(3 - D)) * (u j * k j) ^ 2 * Δ j) atTop atTop ↔ 1 < D) ∧
    (Tendsto (fun j => k j ^ (-(3 - D)) * u j ^ 2 / (u j * k j / k j ^ 2)) atTop atTop ↔ 2 < D)

theorem part_one : PartOne := by
  obtain ⟨C', hC, tail⟩ := pressure_tail
  exact ⟨fun _ hw => existsUnique_selfPressure hw.smooth hw.periodic, ⟨C', hC, tail, planar_pressure_sum hC.le tail⟩, latticeConstant_mem,
    fun p a m ha hm => perimeter_identity p ha hm, fun _ hξ hs => shearPair_interaction hξ hs,
    fun _ M hh => shearPair_const hh M⟩

theorem part_two : PartTwo := by
  obtain ⟨C, hC, bound⟩ := stage_energy
  refine ⟨C, hC, fun p₀ W hp => ?_⟩
  have hp0 : 0 < (p₀ : ℝ) := by exact_mod_cast (show 0 < p₀ by omega)
  have ht : Tendsto (fun u : ℝ => Real.log (p₀ * u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp0)
  filter_upwards [eventual_schedule W hp, ht.eventually (eventually_ge_atTop 1000000)] with u a hq
  exact ⟨fun S => bound a hq S, stage_energy_rate a hq⟩

theorem part_three : PartThree := ⟨frozen_ratios, conditional_wall⟩

theorem part_four : PartFour := fun D k u Δ hk hu hd ht flux dur =>
  Models.duration_thresholds D k u Δ hk hu hd ht flux dur

/-- The four companion results together. -/
theorem frozen_models : PartOne ∧ PartTwo ∧ PartThree ∧ PartFour :=
  ⟨part_one, part_two, part_three, part_four⟩

/-- Part (ii) along a realized Euler evolution: the energies of its increments tend to zero. -/
theorem realization_energy {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels} {V : Vec3 → Vec3}
    {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern} (h : Realization a Hv f t c)
    (hq : 1000000 ≤ Real.log (p₀ * u)) :
    Tendsto (fun j => stageEnergy (h.seq j).stage) atTop (𝓝 0) := by
  obtain ⟨_, _, _, lim⟩ := stage_energy_rate a hq
  exact lim fun j => (h.seq j).stage

end FractalPaper.Cost
