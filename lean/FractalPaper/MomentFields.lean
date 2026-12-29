import FractalPaper.MomentCritical
import FractalPaper.MomentGrowth
import FractalPaper.MomentPost
import FractalPaper.MomentPower
import FractalPaper.MomentQuiet
import FractalPaper.MomentLoud

/-! The dyadic and moment fields of the measurements for one family. The
degree thresholds depend on the prescribed loss alone. -/

open MeasureTheory TorusEuler Set Filter
open scoped ENNReal NNReal Topology

namespace FractalPaper.Moment

noncomputable section

open Bands

/-- The fields that hold for every placement. -/
structure MomentFields (d : ℕ → ℝ) (v : Vec3 → Vec3) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop where
  dyadic : DyadicSumsVanish v u T
  tuned : Tuned u T d
  post : ∀ φ, IsDyadicPartition φ → ∀ n,
    ∃ d', Admissible d' ∧ Tendsto d' atTop atTop ∧ PostLoss φ (u n) (T n) d'
  adaptive : AdaptiveMomentsVanish u T
  growth : MomentsGrow u T

theorem fields_attainable {d : ℕ → ℝ} (hd : Admissible d) (ht : Tendsto d atTop atTop) :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W → ∀ p₀, 400^3 ≤ p₀ →
      ∀ {w : Vec3 → Vec3}, IsSmoothDivFree w → ∀ (z : Vec3) (D C : ℝ)
        (test : ℝ → (ℕ → Pattern) → Prop),
        Attainable p₀ W w z D C test (MomentFields d w) := by
  obtain ⟨W₀, m₀, tune⟩ := tuned_attainable hd ht
  refine ⟨W₀, m₀, fun W mw lw p₀ hp w hw z D C test => ?_⟩
  have post : Attainable p₀ W w z D C test (fun u T => (∀ φ, IsDyadicPartition φ → ∀ n,
      ∃ d', Admissible d' ∧ Tendsto d' atTop atTop ∧ PostLoss φ (u n) (T n) d') ∧
      MomentsGrow u T) := Attainable.of_all fun F _ => ⟨fun φ hφ n => by
    obtain ⟨d', a, l, h⟩ := post_all F n
    exact ⟨d', a, l, h φ hφ⟩, growth_all F⟩
  exact (((dyadic_attainable hp mw hw).and (tune W mw lw p₀ hp hw z D C test)).and
    (post.and (adaptive_attainable hp mw hw))).mono
      fun _ _ h => ⟨h.1.1, h.1.2, h.2.1.1, h.2.2, h.2.1.2⟩

end
end FractalPaper.Moment
