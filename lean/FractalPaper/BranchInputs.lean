import FractalPaper.BranchRelay

/-! Bound the selected order-n mean before solving the oscillatory
equation. The only invocation of the inverse at this level consumes
the force made out of levels strictly below n. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

variable [Nonempty ι]
variable (hn : n ∈ Finset.Icc 2 s.N) (hb : D ≤ B)
  (old : ∀ j, 1 ≤ j → j < n → p.Level j B) (u : Update s.N n K D B Z)

include hn old in
theorem mean_estimate :
    s.MeanBound n (meanCost s.N n K B * amp L h n / L^(3/2:ℝ)) :=
  s.mean_step_of_seed c p.centered p.parent hn p.active.seedV p.active.seedP p.frame
    (fun t ht j hj hj' => (old j hj hj').mean t ht)
    (fun t ht j hj hj' θ d hd x _ => (old j hj hj').phys t ht θ d hd x)

include hn old in
theorem mean_fields :
    (∀ t ∈ I(T), Weighted (order s.N n) L (Z * amp L h n) (field X (s.u.B n) t)) ∧
    s.plain (order s.N n) (s.u.B n) ≤ u.A * amp L h n := by
  obtain ⟨_,_,_,hw⟩ := p.mean_estimate hn old
  have ha := amp_nonneg s.d.bg.freq p.parent.pos n
  have hm := mean_nonneg s.N n s.d.bg.size B
  have hl := zero_le_one.trans s.d.bg.freq
  have h (t) (ht : t ∈ I(T)) := (hw t ht).1.mono hl
    (div_le_self (mul_nonneg hm ha) (Real.one_le_rpow s.d.bg.freq (by norm_num : (0:ℝ) ≤ 3/2)))
  refine ⟨fun t ht => (h t ht).mono hl (mul_le_mul_of_nonneg_right u.mean ha), ?_⟩
  apply (s.mean_label n _ h).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right u.label ha

include hn hb old in
theorem global_curl :
    s.plain (order s.N n) (s.u.C (n-1)) ≤ u.A * amp L h n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  have l := old (n-1) (by omega) (by omega)
  have hc := c.plain_le s.d.bg.pos L (order s.N n) p.active.start p.active.stop.le
    p.β p.cont p.pos p.peak (p.curl n) (p.curl_piece hn)
    (fun t ht he x θ => ((s.support_and_tail (isClosed_iUnion_of_finite c.closed)
      p.active.seedV p.active.seedP).1 (n-1)).2.1 (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inl he⟩)
    (p.curl_bound hn (p.nonneg.trans hb) l)
  apply hc.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right u.globalCurl (amp_nonneg s.d.bg.freq p.parent.pos _)

include hn hb old in
theorem products (i : ι) :
    s.Inputs (p.win i) n h u.A D (fun j => p.y j i) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  have hb₀ := p.nonneg.trans hb
  have ha := (le_add_of_nonneg_right hb₀).trans u.carry
  have hr (j) (hj : j < n) : order s.N n + 1 ≤ order s.N j := by unfold order; omega
  have he (j) := mul_le_mul_of_nonneg_right ha (amp_nonneg s.d.bg.freq p.parent.pos j)
  have hc : order s.N n ≤ order s.N 1 := by unfold order; omega
  refine ⟨p.parent.pos,p.nonneg,hb₀.trans ha,p.coframe _ hc,p.phase _ hc,?_,?_,?_,?_⟩
  · intro j hj hj'
    have h := (p.monoW i (hr j hj') _).trans (((old j hj hj').full i).trans (he j))
    exact ⟨(p.monoW i (Nat.le_succ _) _).trans h,h⟩
  · intro j hj hj'
    have l := old j hj hj'
    apply (monoU s (hr j hj') _).trans
    apply (map_add_le_add _ _ _).trans
    apply (add_le_add l.plainY l.plainB).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right u.carry (amp_nonneg s.d.bg.freq p.parent.pos _)
  · intro j hj hj'
    rcases hj'.eq_or_lt with rfl | hj'
    · exact (p.mean_fields hn old u).2
    exact (monoU s (Nat.le_of_succ_le (hr _ hj')) _).trans
      ((old _ hj hj').plainB.trans (he _))
  · intro j hj hj'
    rcases hj'.eq_or_lt with rfl | hj'
    · exact p.global_curl hn hb old u
    exact (monoU s (Nat.le_of_succ_le (hr _ hj')) _).trans
      ((old _ (by omega) hj').plainC.trans (he _))

include hn hb old in
theorem source_step (b : p.Seed) (i : ι) :
    s.W (p.win i) (order s.N n) (s.piece c (s.supported c p.active hn) i) ≤
      sourceCost s.N n D u.A u.R * amp L h n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  obtain ⟨g,hg,h⟩ := p.relay_bound b hn hb (old _ (by omega) (by omega)) i
  rw [s.local_source c p.active i hn hg (y := fun j => p.y j i) (fun j _ _ => p.yp j i)]
  apply s.source_bound _ (p.products hn hb old u i)
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left p.nonneg).trans u.relay) (amp_nonneg s.d.bg.freq p.parent.pos n))

end Series.Scheme
end
end FractalPaper.Branch
