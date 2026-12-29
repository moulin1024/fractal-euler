import FractalPaper.StageGate
import FractalPaper.Parameters

/-! The paper's recursive tower supplies the schedules of every stage.
Here scaleQ j is Q_{j-1} and scaleDeg j is p_j. The lower bound on
the initial frequency is chosen before quantifying over generations. -/

open Filter TorusEuler

namespace FractalPaper.Control.Seed
noncomputable section
open StepTail

variable {ψ : TorusEuler.Vec3 → ℝ} {σ : Symbol ψ} {g : Gate σ}
  {p₀ : ℕ} {Qi : ℝ} {W : ℕ → ℝ}

/-- Initial conditions for the whole tower. A larger monotone threshold
may be used if other parts of the construction also impose lower bounds. -/
structure Tower (g : Gate σ) (p₀ : ℕ) (Qi : ℝ) (W : ℕ → ℝ) : Prop where
  degree : 400^3 ≤ p₀
  mono : Monotone W
  dominates : g.W ≤ W
  large : W p₀ ≤ Qi
  log : 1000000 ≤ Real.log (p₀ * Qi)
  floor : Real.log floorK ≤ scaleσ p₀ Qi 0
  cap : scaleσ p₀ Qi 0 ≤ (p₀ * Qi)^(1/3:ℝ)

namespace Tower
variable (a : Tower g p₀ Qi W)

/-- Only the update threshold changes. The cost and exponent at each
possible depth are those of the original gate. -/
private def growth : GrowthGate (extra σ) :=
  { g.chart with
    W := W
    mono := a.mono
    positive := fun p => (g.chart.positive p).trans
      ((le_max_right _ _).trans (a.dominates p))
    log_gate := fun p x hx => g.chart.log_gate p x
      ((le_max_right _ _).trans ((a.dominates p).trans hx)) }

include a

theorem one : 1 ≤ Qi := (a.growth.positive p₀).trans a.large

theorem floor_at (j : ℕ) : Real.log floorK ≤ scaleσ p₀ Qi j := by
  refine a.floor.trans ?_
  have hq : 0 ≤ Real.log (p₀ * Qi) := (by norm_num : (0:ℝ) ≤ 1000000).trans a.log
  unfold scaleσ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.zero_le j))
    (pow_nonneg hq _)

theorem bounds (j : ℕ) :
    W (scaleDeg p₀ Qi W j) ≤ scaleQ p₀ Qi W j ∧
    scaleσ p₀ Qi j ≤ scaleQ p₀ Qi W (j+1) ^ (1/3:ℝ) ∧
    Real.exp (scaleQ p₀ Qi W (j+1)) ^ (-(1/3:ℝ)) ≤
      Parameters.M (Real.log (p₀ * Qi)) j ^ (-100:ℝ) := by
  have hq : 0 ≤ Real.log (p₀ * Qi) := (by norm_num : (0:ℝ) ≤ 1000000).trans a.log
  have hs : 0 ≤ scaleσ p₀ Qi 0 := by unfold scaleσ; positivity
  have hs' (i : ℕ) : scaleσ p₀ Qi (i+1) = 400 * scaleσ p₀ Qi i := by
    unfold scaleσ
    rw [pow_succ]
    ring
  obtain ⟨hl,hu,_,hp⟩ := a.growth.tower (d := scaleDeg p₀ Qi W)
    (q := scaleQ p₀ Qi W) (z := scaleσ p₀ Qi) a.degree a.large hs a.cap
    (scaleDeg_succ p₀ Qi W) (scaleQ_succ p₀ Qi W) hs' j
  exact ⟨hl,hu,hp⟩

/-- All input slots, including the depth of the next generation, are
fixed by the same recursive tower. -/
def schedule (j : ℕ) :
    Schedule g (Real.exp (scaleQ p₀ Qi W j)) (Real.exp (scaleQ p₀ Qi W (j+1)))
      (Parameters.M (Real.log (p₀ * Qi)) j) (scaleh p₀ Qi W j)
      (scaleDeg p₀ Qi W j) (scaleDeg p₀ Qi W (j+1)) where
  Q := scaleQ p₀ Qi W j
  b := scaleσ p₀ Qi j
  degree := a.degree.trans (le_scaleDeg p₀ Qi W j)
  next := by rw [scaleDeg_succ]; split <;> simp
  large := (a.dominates _).trans (a.bounds j).1
  floor := a.floor_at j
  cap := (a.bounds j).2.1
  freq := rfl
  high := rfl
  strength := rfl
  wave := rfl

end Tower

/-- Eventual in the initial frequency, uniformly over all generations. -/
theorem Gate.eventually_tower_of_le (g : Gate σ) (hp : 400^3 ≤ p₀)
    (hm : Monotone W) (hw : g.W ≤ W) :
    ∀ᶠ Qi : ℝ in atTop, Tower g p₀ Qi W := by
  have hp' : 2 ≤ p₀ := by omega
  have hp₁ : (1:ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by omega)
  have ht : Tendsto (fun u : ℝ => Real.log (p₀ * u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (zero_lt_one.trans_le hp₁))
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (W p₀),
    ht.eventually (eventually_ge_atTop (1000000:ℝ)),
    ht.eventually (eventually_ge_atTop (Real.log floorK)),
    (Parameters.fixed_index_limit hp' 3 0).eventually (gt_mem_nhds zero_lt_one)]
      with Qi hi hW hq hf hl
  have hq₁ : 1 ≤ Real.log (p₀ * Qi) := (by norm_num : (1:ℝ) ≤ 1000000).trans hq
  have hi₀ := zero_lt_one.trans_le hi
  refine ⟨hp,hm,hw,hW,hq,?_,?_⟩
  · rw [scaleσ,pow_zero,mul_one]
    exact hf.trans (le_self_pow₀ hq₁ (by decide : (3:ℕ) ≠ 0))
  · have hσ : 0 ≤ scaleσ p₀ Qi 0 := by
      have := zero_le_one.trans hq₁
      unfold scaleσ
      positivity
    have hu : scaleσ p₀ Qi 0 ^ (3:ℝ) ≤ p₀ * Qi :=
      ((div_lt_iff₀ hi₀).mp hl).le.trans
        (by rw [one_mul]; exact le_mul_of_one_le_left hi₀.le hp₁)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hσ _) hu (by norm_num : (0:ℝ) ≤ 1/3)
    rwa [← Real.rpow_mul hσ, show (3:ℝ) * (1/3) = 1 by norm_num,Real.rpow_one] at h

end
end FractalPaper.Control.Seed
