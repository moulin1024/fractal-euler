import FractalPaper.ConeTheorem

/-! Consequences in the physical chart. Use the cone proved for this
realization and the Sobolev trace of the same solution. -/

open Filter MeasureTheory Set TorusEuler
open InnerProductSpace
open NormedSpace (normalize)
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace

namespace FractalPaper.Bands.Sample

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
    (s : Sample p₀ W w z D n)

/-- All space-time approaches to the terminal point, including fixed
positions and the actual trajectory. -/
theorem joint_limits {y : Vec3} (hy : y ∈ s.X s.duration '' s.labels) :
    let l := (𝓝[<] s.duration) ×ˢ 𝓝 y
    let G := fun z : ℝ × Vec3 => fderiv ℝ (s.U z.1) z.2
    let vort := fun z : ℝ × Vec3 => curl (s.U z.1) z.2
    Tendsto (fun z => ‖vort z‖) l atTop ∧
    Tendsto (fun z => normalize (G z)) l (𝓝 (rankOne ℝ (s.A y) (s.K y))) ∧
    Tendsto (fun z => normalize (vort z)) l (𝓝 (cross3 (s.K y) (s.A y))) ∧
    Tendsto (fun z => ‖vort z‖ / ‖G z‖) l (𝓝 1) ∧
    Tendsto (fun z => ‖vort z‖⁻¹) l (𝓝 0) := by
  obtain ⟨α,ha,rfl⟩ := hy
  exact s.cone.joint_limits s.frame ha

end FractalPaper.Bands.Sample
