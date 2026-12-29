import FractalPaper.BranchSolve
import FractalPaper.BranchGrowth

/-! All orders with the same envelope and constants. -/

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

theorem y_global (j : ℕ) {A : ℝ} (h : ∀ i, s.W (p.win i) (order s.N j) (p.y j i) ≤ A) :
    s.plain (order s.N j) (s.u.Y j) ≤ count (order s.N j) * K * A := by
  refine c.plain_le s.d.bg.pos L _ p.active.start p.active.stop.le p.β p.cont p.pos
    p.peak _ (p.yp j) ?_ h
  intro t ht he x θ
  have sup := (s.support_and_tail (isClosed_iUnion_of_finite c.closed)
    p.active.seedV p.active.seedP).1
  have hv : (s.u.V j).val.val.val (t,x,θ) = 0 :=
    (sup j).1 (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inl he⟩
  have hc : (s.u.C (j-1)).val.val.val (t,x,θ) = 0 :=
    (sup _).2.1 (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inl he⟩
  exact (congrArg₂ (· + ·) hv hc).trans (zero_add _)

theorem step (b : p.Seed) (hn : n ∈ Finset.Icc 2 s.N) (hb : D ≤ B)
    (old : ∀ j, 1 ≤ j → j < n → p.Level j B) (u : Update s.N n K D B Z) :
    p.Level n Z := by
  have ha := amp_nonneg s.d.bg.freq p.parent.pos n
  have hy := p.y_step hn hb old u b
  have hg := p.y_global n hy
  have hl := zero_le_one.trans s.d.bg.freq
  have hw : 0 ≤ D * sourceCost s.N n D u.A u.R := by
    have hr := (add_nonneg p.nonneg (mul_nonneg (relay_nonneg _ _)
      (add_nonneg (p.nonneg.trans hb) (p.nonneg.trans hb)))).trans u.relay
    exact mul_nonneg p.nonneg (source_nonneg _ _ p.nonneg hr _)
  have hA := ((le_add_of_nonneg_left hw).trans u.sum).trans u.localized
  have he := mul_le_mul_of_nonneg_right hA ha
  obtain ⟨hm,hb'⟩ := p.mean_fields hn old u
  refine ⟨hm,hb'.trans he,?_,(p.global_curl hn hb old u).trans he,?_,?_,
    fun i => (hy i).trans (mul_le_mul_of_nonneg_right u.localized ha),?_,?_⟩
  · apply hg.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right u.globalY ha
  · intro t hT θ
    refine (physical_weighted s.d.bg 1 _ (s.u.Y n) hg hT θ).mono hl ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right u.phys ha)
    unfold physicalCost
    exact le_of_eq (by ring)
  · intro i
    exact (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr p.parent.pos.le)
      (apply_nonneg _ _))).trans ((p.solve hn hb old u b i).trans
        (mul_le_mul_of_nonneg_right u.solve ha))
  · intro hj i
    exact (p.source_step hj hb old u b i).trans (mul_le_mul_of_nonneg_right u.source ha)
  · intro hj i
    exact (le_add_of_nonneg_left (apply_nonneg _ _)).trans
      ((p.solve hj hb old u b i).trans (mul_le_mul_of_nonneg_right u.solve ha))

theorem first (b : p.Seed) : p.Level 1 (price s.N K D 1) := by
  let u := update s.N 1 s.d.bg.size p.nonneg p.nonneg
  have ha := amp_nonneg s.d.bg.freq p.parent.pos 1
  have hl := zero_le_one.trans s.d.bg.freq
  have hz : D ≤ price s.N K D 1 := u.old
  have he := mul_le_mul_of_nonneg_right hz ha
  have hw := mul_nonneg (p.nonneg.trans hz) ha
  have hr := (add_nonneg p.nonneg (mul_nonneg (relay_nonneg _ _)
    (add_nonneg p.nonneg p.nonneg))).trans u.relay
  have hD := ((le_add_of_nonneg_right p.nonneg).trans u.carry).trans
    ((le_add_of_nonneg_left (mul_nonneg p.nonneg
      (source_nonneg _ _ p.nonneg hr u.A))).trans u.sum)
  have hy (i) : p.y 1 i = s.leadV c p.active i := by
    have e : s.u.Y 1 = s.u.V 1 := by
      rw [HierarchyProfiles.Y, (s.zero (i := 1-1) (.inl rfl)).2.1, add_zero]
    exact (p.yp 1 i).unique (e.symm ▸ s.leading_piece c p.active i)
  have hwY (i) : s.W (p.win i) (order s.N 1) (p.y 1 i) ≤ u.Y * amp L h 1 := by
    rw [hy i]
    exact (b.velocity i).trans (mul_le_mul_of_nonneg_right hD ha)
  have hg := p.y_global 1 hwY
  refine ⟨?_,?_,?_,?_,?_,?_,fun i => (hwY i).trans (mul_le_mul_of_nonneg_right u.localized ha),
    fun hj => False.elim (by have := (Finset.mem_Icc.mp hj).1; omega),
    fun hj => False.elim (by have := (Finset.mem_Icc.mp hj).1; omega)⟩
  · intro t _ j _ x
    rw [s.leading.2.2.1, show field X (0 : VP T k) t = 0 by rfl]
    simpa using mul_nonneg hw (pow_nonneg hl j)
  · rw [s.leading.2.2.1, map_zero]
    exact hw
  · apply hg.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right u.globalY ha
  · rw [(s.zero (i := 1-1) (.inl rfl)).2.1,map_zero]
    exact hw
  · intro t ht θ
    refine (physical_weighted s.d.bg 1 _ (s.u.Y 1) hg ht θ).mono hl ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right u.phys ha)
    unfold physicalCost
    exact le_of_eq (by ring)
  · intro i
    rw [(p.vp 1 i).unique (s.leading_piece c p.active i)]
    exact (b.velocity i).trans he

theorem levels (b : p.Seed) (j : ℕ) (hj : 1 ≤ j) (hN : j ≤ s.N) :
    p.Level j (price s.N K D j) := by
  obtain ⟨hm,hp⟩ := price_mono s.N s.d.bg.size p.nonneg
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j = 1
    · subst j
      exact p.first b
    have hn : j ∈ Finset.Icc 2 s.N := Finset.mem_Icc.mpr ⟨by omega,hN⟩
    have old (i) (hi : 1 ≤ i) (hij : i < j) : p.Level i (price s.N K D (j-1)) :=
      (ih i hij hi (by omega)).mono (hm (by omega))
    have hu : Update s.N j K D (price s.N K D (j-1)) (price s.N K D j) := by
      obtain _|j := j
      · omega
      exact update s.N _ s.d.bg.size p.nonneg (hp j)
    exact p.step b hn (hm (Nat.zero_le _)) old hu

end Series.Scheme
end
end FractalPaper.Branch
