import FractalPaper.BranchLast

/-! Quadratic products above the retained depth. The last completion
is included, and the fast diagonal starts at N+2. -/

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

variable [Nonempty ι] {m : ℕ}

def total (m : ℕ) (K D B : ℝ) := B + B + costLast m K D B

theorem extended (b : p.Seed) (hm : m+1 ≤ order s.N s.N) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (s.N+1)) :
    let a := total m K D p.budget * amp L h j
    s.plain m (s.u.B j) ≤ a ∧ s.plain m (s.u.Y j) ≤ a ∧
      s.plain m (s.u.C (j-1)) ≤ a ∧ s.plain m (s.u.Z j) ≤ a := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have ha := amp_nonneg s.d.bg.freq p.parent.pos j
  have hb := p.budget_nonneg
  have hc := last_nonneg (D := D) m s.d.bg.size hb
  have ht := le_add_of_nonneg_right (a := p.budget+p.budget) hc
  have hv := (le_add_of_nonneg_right hb).trans ht
  have hz := mul_nonneg (hb.trans hv) ha
  by_cases hn : j ≤ s.N
  · have l := p.uniform_level b (n := j) (Finset.mem_Icc.mpr ⟨hl,hn⟩)
    have hr : m ≤ order s.N j := by unfold order at *; omega
    have e := mul_le_mul_of_nonneg_right hv ha
    have hB := (monoU s hr _).trans l.plainB
    have hY := (monoU s hr _).trans l.plainY
    refine ⟨hB.trans e,hY.trans e,((monoU s hr _).trans l.plainC).trans e,?_⟩
    refine (map_add_le_add _ _ _).trans ((add_le_add hY hB).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ht ha
  have e : j = s.N+1 := by omega
  subst j
  have he := s.zero (i := s.N+1) (.inr (by omega))
  have hC := (p.last_curl b hm).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (add_nonneg hb hb)) ha)
  simp only [HierarchyProfiles.Z,HierarchyProfiles.Y,he.1,he.2.2.1,zero_add,add_zero,
    Nat.add_sub_cancel,map_zero]
  exact ⟨hz,hC,hC,hC⟩

theorem amp_le {i j : ℕ} (hl : 1 ≤ L) (hh : 0 < h) (hr : h*L^4 ≤ 1) (hi : 1 ≤ i)
    (hj : i ≤ j) : amp L h j ≤ amp L h i := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have e : amp L h (j+1) = amp L h j * (h*L^4) := by
      unfold amp
      rw [show weight (j+1) = weight j + 4 by unfold weight; omega, pow_add L,pow_succ h]
      ring
    rw [e]
    exact (mul_le_of_le_one_right (amp_nonneg hl hh _) hr).trans ih

theorem tail_indices {N d : ℕ} {a : ℕ × ℕ} (h : a ∈ hierarchyTailPairs N d) :
    a.1 ∈ Finset.Icc 1 (N+1) ∧ a.2 ∈ Finset.Icc 1 (N+1) ∧
      d+1 ≤ a.1 ∧ N+d < a.1+a.2 := by
  obtain ⟨h,h'⟩ := Finset.mem_filter.mp h
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  exact ⟨Finset.mem_Icc.mpr ⟨by omega,hu⟩,hj,hl,h'⟩

def width (m : ℕ) (K D B : ℝ) := total m K D B + total (m+1) K D B

theorem width_ge (m : ℕ) (hk : 1 ≤ K) (hb : 0 ≤ B) :
    0 ≤ width m K D B ∧ total m K D B ≤ width m K D B ∧
      total (m+1) K D B ≤ width m K D B := by
  have ht (r : ℕ) : 0 ≤ total r K D B :=
    add_nonneg (add_nonneg hb hb) (last_nonneg r hk hb)
  exact ⟨add_nonneg (ht _) (ht _),le_add_of_nonneg_right (ht _),le_add_of_nonneg_left (ht _)⟩

theorem slow_upper (b : p.Seed) (hm : m+2 ≤ order s.N s.N) (hr : h*L^4 ≤ 1)
    {j : ℕ × ℕ} (hj : j ∈ hierarchyTailPairs s.N 0) :
    s.plain m (s.d.op.labelProduct s.u j) ≤
      3 * quad m D (width m K D p.budget) * amp L h (s.N+1) := by
  obtain ⟨hi,hj',_,he⟩ := tail_indices hj
  have hl := s.d.bg.freq
  have hh := p.parent.pos
  have hd := p.nonneg
  have hc : m ≤ order s.N 1 := by have := s.depth; unfold order at *; omega
  have hq := sq_nonneg (hierarchyQuadraticConstant (Fin 4) m)
  have e := unweightedSeminorm_labelAdv_le s.d.bg.pos s.d.G s.d.M s.d.κ
    (s.u.Z j.1) (s.u.Z j.2) L⁻¹ 1 (by positivity) m (p.coframe _ hc)
  let A := width m K D p.budget
  obtain ⟨ha,h₁,h₂⟩ := width_ge (D := D) m s.d.bg.size p.budget_nonneg
  have hu := (p.extended b (m := m) (by omega) hi).2.2.2.trans
    (mul_le_mul_of_nonneg_right h₁ (amp_nonneg hl hh _))
  have hv := (p.extended b (m := m+1) hm hj').2.2.2.trans
    (mul_le_mul_of_nonneg_right h₂ (amp_nonneg hl hh _))
  refine e.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv
    (apply_nonneg _ _) (mul_nonneg (by positivity) ((apply_nonneg _ _).trans hu))).trans ?_)
  have hcost : 0 ≤ 3 * quad m D A := by unfold quad; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((slow_le hl hh (j.1+j.2)).trans (amp_le (i := s.N+1) hl hh hr (by omega) (by omega))) hcost)
  rw [← slow_loss (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj').1 rfl]
  unfold quad A
  exact le_of_eq (by ring)

theorem fast_upper (b : p.Seed) (hm : m+2 ≤ order s.N s.N) (hr : h*L^4 ≤ 1)
    {j : ℕ × ℕ} (hj : j ∈ hierarchyTailPairs s.N 1) :
    s.plain m (s.d.op.completionPhaseProduct s.u j + s.d.op.meanPhaseProduct s.u j) ≤
      2 * quad m D (width m K D p.budget) * amp L h (s.N+1) := by
  obtain ⟨hi,hj',hi',he⟩ := tail_indices hj
  have hl := s.d.bg.freq
  have hh := p.parent.pos
  have hd := p.nonneg
  have hc : m ≤ order s.N 1 := by have := s.depth; unfold order at *; omega
  have hq := sq_nonneg (hierarchyQuadraticConstant (Fin 4) m)
  let A := width m K D p.budget
  obtain ⟨ha,h₁,h₂⟩ := width_ge (D := D) m s.d.bg.size p.budget_nonneg
  have hv := (p.extended b (m := m+1) hm hj').2.1.trans
    (mul_le_mul_of_nonneg_right h₂ (amp_nonneg hl hh _))
  have hi₀ := p.extended b (m := m) (by omega) hi
  have hf (z : VP T k) (hz : s.plain m z ≤ total m K D p.budget * amp L h j.1) :
      s.plain m (s.d.op.phaseAdv z (s.u.Y j.2)) ≤ quad m D A * amp L h (s.N+1) := by
    have hu := hz.trans (mul_le_mul_of_nonneg_right h₁ (amp_nonneg hl hh _))
    have ht := unweightedSeminorm_phaseAdv_le L⁻¹ 1 one_ne_zero m s.d.bg.pos
      s.d.G s.d.M s.d.κ z (s.u.Y j.2)
    have hp := mul_le_mul_of_nonneg_left (p.phase m hc) hq
    have hu' := mul_le_mul hp hu (apply_nonneg _ _) (by positivity)
    refine ht.trans ((mul_le_mul hu' hv (apply_nonneg _ _)
      (mul_nonneg (by positivity) ((apply_nonneg _ _).trans hu))).trans ?_)
    have hcost : 0 ≤ quad m D A := by unfold quad; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (amp_le (i := s.N+1) (j := j.1+j.2-1) hl hh hr (by omega) (by omega)) hcost)
    rw [← fast_loss hh hi' (Finset.mem_Icc.mp hj').1 (by omega : j.1+j.2=j.1+j.2-1+1)]
    unfold A quad
    exact le_of_eq (by ring)
  refine (map_add_le_add _ _ _).trans
    ((add_le_add (hf _ hi₀.2.2.1) (hf _ hi₀.1)).trans ?_)
  unfold A
  exact le_of_eq (by ring)

end Series.Scheme
end
end FractalPaper.Branch
