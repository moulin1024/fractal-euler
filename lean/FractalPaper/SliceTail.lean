import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! A summable majorant for the spatial norms on each time slice passes
to the limit before the terminal time. A second application of Fatou
uses only the almost everywhere trace of the limiting field. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace FractalPaper.Bands

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞}

/-- The tail is independent of the chosen time slice. -/
theorem slice_tail {F : ℕ → α → E} {G : α → E} (hp : 1 ≤ p)
    (meas : ∀ j, AEStronglyMeasurable (F j) μ) {b : ℕ → ℝ}
    (inc : ∀ j, eLpNorm (F (j+1) - F j) p μ ≤ ENNReal.ofReal (b j))
    (lim : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (G x))) (j : ℕ) :
    eLpNorm (G - F j) p μ ≤ ∑' k, ENNReal.ofReal (b (k+j)) := by
  let D (k : ℕ) := F (k+j+1) - F (k+j)
  have bound (n : ℕ) :
      eLpNorm (F (n+j) - F j) p μ ≤ ∑' k, ENNReal.ofReal (b (k+j)) := by
    have eq : ∑ k ∈ Finset.range n, D k = F (n+j) - F j := by
      simpa only [D,Nat.add_right_comm _ 1 j,zero_add] using
        Finset.sum_range_sub (fun k => F (k+j)) n
    rw [← eq]
    refine (eLpNorm_sum_le (f := D) (fun k _ => (meas _).sub (meas _)) hp).trans ?_
    exact (Finset.sum_le_sum (fun k _ => inc (k+j))).trans (ENNReal.sum_le_tsum _)
  refine Lp.eLpNorm_le_of_ae_tendsto (f := fun n => F (n+j) - F j)
    (u := atTop) (Eventually.of_forall bound) (fun n => (meas _).sub (meas _)) ?_
  exact ae_of_all _ fun x => ((lim x).comp (tendsto_add_atTop_nat j)).sub_const (F j x)

/-- A terminal trace obtained on the regular region suffices for strong
convergence. The approximations need only converge at times below T. -/
theorem slice_terminal {F : ℕ → ℝ → α → E} {G : ℝ → α → E} {T : ℝ} (hT : 0 < T)
    (hp : 1 ≤ p) {b : ℕ → ℝ} (hb : Summable b)
    (meas : ∀ j s, AEStronglyMeasurable (F j s) μ)
    (measG : ∀ s, AEStronglyMeasurable (G s) μ)
    (mem : ∀ j, MemLp (F j T) p μ)
    (inc : ∀ j, ∀ s ∈ Ico 0 T, eLpNorm (F (j+1) s - F j s) p μ ≤ ENNReal.ofReal (b j))
    (lim : ∀ s ∈ Ico 0 T, ∀ x, Tendsto (fun j => F j s x) atTop (𝓝 (G s x)))
    (trace : ∀ j x, Tendsto (fun s => F j s x) (𝓝[<] T) (𝓝 (F j T x)))
    (cont : ∀ j, Tendsto (fun s => eLpNorm (F j s - F j T) p μ) (𝓝[<] T) (𝓝 0))
    (far : ∀ᵐ x ∂μ, Tendsto (fun s => G s x) (𝓝[<] T) (𝓝 (G T x))) :
    MemLp (G T) p μ ∧ Tendsto (fun s => eLpNorm (G s - G T) p μ) (𝓝[<] T) (𝓝 0) := by
  let B (j : ℕ) := ∑' k, ENNReal.ofReal (b (k+j))
  have small : Tendsto B atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add _ hb.tsum_ofReal_ne_top
  have early : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := by
    rw [← nhdsWithin_Ico_eq_nhdsLT hT]
    exact self_mem_nhdsWithin
  have approx (j : ℕ) : ∀ᶠ s in 𝓝[<] T, eLpNorm (G s - F j s) p μ ≤ B j := by
    filter_upwards [early] with s hs
    exact slice_tail (F := fun n => F n s) hp (fun n => meas n s)
      (fun n => inc n s hs) (lim s hs) j
  have terminal (j : ℕ) : eLpNorm (F j T - G T) p μ ≤ B j := by
    rw [eLpNorm_sub_comm]
    refine Lp.eLpNorm_le_of_ae_tendsto (f := fun s => G s - F j s)
      (approx j) (fun s => (measG s).sub (meas j s)) ?_
    exact far.mono fun x hx => hx.sub (trace j x)
  refine ⟨Lp.memLp_of_cauchy_tendsto hp mem (G T) (measG T)
    (tendsto_nhds_bot_mono' small terminal),ENNReal.tendsto_nhds_zero.mpr ?_⟩
  intro ε hε
  have twice : Tendsto (fun j => B j + B j) atTop (𝓝 0) := by simpa using small.add small
  obtain ⟨j,hj⟩ := (twice.eventually (gt_mem_nhds hε)).exists
  have hlim : Tendsto (fun s => B j + eLpNorm (F j s - F j T) p μ + B j)
      (𝓝[<] T) (𝓝 (B j + B j)) := by
    simpa only [add_zero] using ((cont j).const_add (B j)).add_const (B j)
  filter_upwards [approx j,hlim.eventually (gt_mem_nhds hj)] with s hs hε'
  have eq : G s - G T = (G s - F j s + (F j s - F j T)) + (F j T - G T) := by abel
  rw [eq]
  have u := (measG s).sub (meas j s)
  have v := (meas j s).sub (meas j T)
  refine (eLpNorm_add_le (u.add v) ((meas j T).sub (measG T)) hp).trans ?_
  exact (add_le_add ((eLpNorm_add_le u v hp).trans (add_le_add_left hs _))
    (terminal j)).trans hε'.le

end FractalPaper.Bands
