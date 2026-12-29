import FractalPaper.Loss

/-! Quantifier reductions in the continuation criteria. All analytic inputs, including the
unweighted continuation theorem, occur as ordinary arguments. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal NNReal Topology

namespace FractalPaper

def Tuned (u : ℕ → Velocity) (T : ℕ → ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ φ, IsDyadicPartition φ → ∀ α ∈ Ico (0 : ℝ) 1, ∀ c > (0 : ℝ),
    (∀ n, critical φ (u n) (T n) α d c < ⊤) ∧
    Tendsto (fun n => critical φ (u n) (T n) α d c) atTop (𝓝 0)

/-- Universal continuation under the all-coefficients test, for a given loss. -/
def LossTest (φ : DyadicSymbol) (α : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ T u q, IsEulerSolution T u q →
    (∀ c > (0 : ℝ), critical φ u T α d c < ⊤) → HasSmoothContinuation T u

theorem admissible_dichotomy {d : ℕ → ℝ} (hd : Admissible d) :
    BddAbove (range d) ∨ Tendsto d atTop atTop := by
  by_cases h : BddAbove (range d)
  · exact Or.inl h
  · right
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨k,hk⟩ : ∃ k, b < d k := by
      by_contra! h'
      exact h ⟨b, forall_mem_range.mpr h'⟩
    exact (eventually_ge_atTop k).mono fun _ hn => hk.le.trans (hd.1 hn)

theorem loss_iff (line : DyadicContinuation)
    (examples : ∀ d, Admissible d → Tendsto d atTop atTop →
      ∃ (u : ℕ → Velocity) (T : ℕ → ℝ) (P : ℕ → Pressure),
        (∀ n, IsMaximalEulerSolution (T n) (u n) (P n)) ∧ Tuned u T d)
    {φ : DyadicSymbol} (hφ : IsDyadicPartition φ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {d : ℕ → ℝ} (hd : Admissible d) :
    LossTest φ α d ↔ BddAbove (range d) := by
  constructor
  · intro test
    rcases admissible_dichotomy hd with hb | ht
    · exact hb
    obtain ⟨u,T,P,hu,h⟩ := examples d hd ht
    exact ((isMaximalEulerSolution_iff.mp (hu 0)).2
      (test _ _ _ (hu 0).1 (fun c hc => (h φ hφ α hα c hc).1 0))).elim
  · rintro ⟨c,hc⟩ T u q hu hall
    have hc' : ∀ k, d k ≤ c := forall_mem_range.mp hc
    exact bounded_loss line hφ hu ⟨hα.1,hα.2.le⟩ hd hc'
      (hall c (zero_lt_one.trans_le ((hd.2 0).trans (hc' 0))))

/-- A single sequence simultaneously witnessing all the finite Osgood integrals
suffices for the necessity direction. No separate counterexample for each f. -/
theorem osgood_iff (suff : ∀ f, IsOsgoodWeight f → osgoodIntegral f = ⊤ →
    ∀ T u P, IsEulerSolution T u P → stretchingIntegral f u T < ⊤ → HasSmoothContinuation T u)
    {U : ℕ → Velocity} {t : ℕ → ℝ} {p : ℕ → Pressure}
    (hmax : ∀ n, IsMaximalEulerSolution (t n) (U n) (p n))
    (hvan : StretchingVanishes U t) : OsgoodDichotomy := by
  intro f hf
  refine ⟨fun h => ?_, suff f hf⟩
  by_contra hfin
  obtain ⟨n,hn⟩ := ((hvan f hf (lt_top_iff_ne_top.mpr hfin)).eventually_lt_const
    (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top)).exists
  exact (isMaximalEulerSolution_iff.mp (hmax n)).2 (h _ _ _ (hmax n).1 hn)

/-- A posteriori divergence and tuning cannot hold for the same sequence and
loss. The witness d here is chosen *after* the entire sequence. -/
theorem cannot_swap {U : ℕ → Velocity} {t : ℕ → ℝ}
    {φ : DyadicSymbol} (hφ : IsDyadicPartition φ)
    (h : ∀ n, ∃ d, Admissible d ∧ Tendsto d atTop atTop ∧ PostLoss φ (U n) (t n) d) :
    ∃ d, Admissible d ∧ Tendsto d atTop atTop ∧ ¬ Tuned U t d := by
  obtain ⟨d,hd,ht,hp⟩ := postLoss_countable h
  refine ⟨d,hd,ht,fun htune => ?_⟩
  have ha : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  exact (htune φ hφ 0 ha 1 one_pos).1 0 |>.ne <| hp 0 0 ha 1 one_pos

end FractalPaper
