import FractalPaper.SyncTree

/-! The root relation records the actual parent of each successive
choice. Its induction principle retains the whole Euler transfer. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

set_option maxHeartbeats 850000
variable {p₀ : ℕ} {u H : ℝ} {W : ℕ → ℝ} {I J : Labels} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)

inductive FromRoot (S : Stage p₀ u H W 0 I) (o : I.Index) :
    ∀ {j : ℕ} {J : Labels}, Stage p₀ u H W j J → J.Index → Prop where
  | root : FromRoot S o S o
  | child {j : ℕ} {J : Labels} {B : Stage p₀ u H W j J} {C : Children B}
      {N : Stage p₀ u H W (j+1) C.labels} (h : Follows C N) (i : C.labels.Index)
      (prev : FromRoot S o B (C.parent i)) : FromRoot S o N i

variable {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
    {seq : ∀ j, Position p₀ u H W j}

theorem Plays.from_root (h : Plays S rule seq) (j : ℕ) :
    ∀ i : (seq j).labels.Index, ∃ o, FromRoot S o (seq j).stage i := by
  induction j with
  | zero =>
    rw [h.1]
    exact fun i => ⟨i,.root⟩
  | succ j ih =>
    let C := rule j (seq j)
    obtain ⟨N,hn,eq⟩ := h.2 j
    rw [eq]
    intro i
    obtain ⟨o,prev⟩ := ih (C.parent i)
    exact ⟨o,.child hn i prev⟩

theorem Stage.axis_drift (B : Stage p₀ u H W j J) (i : J.Index) (l : Fin 3)
    {t : ℝ} (ht : t ∈ Icc (s q₀ j) (T q₀ j)) :
    ‖axes (B.a i t) (B.k i t) l -
      axes (B.a i (s q₀ j)) (B.k i (s q₀ j)) l‖ ≤ 3*M q₀ j^(-(6/25:ℝ)) := by
  have hq := (B.synced i).large
  obtain ⟨hl,hm,hu⟩ := times hq j
  let m := M q₀ j^(1/100:ℝ)
  let a := B.a i
  let k := B.k i
  have hd (x : ℝ) (hx : x ∈ Icc (s q₀ j) (T q₀ j)) :
      ∃ D, HasDerivWithinAt (fun y => axes (a y) (k y) l) D (Icc (s q₀ j) (T q₀ j)) x ∧
        ‖D‖ ≤ 3*m := by
    have sub : Icc (s q₀ j) (T q₀ j) ⊆ Icc (s q₀ (j-1)) (T q₀ j) := Icc_subset_Icc_left hm
    obtain ⟨D,d,b⟩ := (B.node i).pair.axis_speed (sub hx) l
    exact ⟨D,d.mono sub,b.trans (mul_le_mul_of_nonneg_left
      (B.input.grad x ⟨(hl.trans hm).trans hx.1,hx.2⟩ _) (by norm_num))⟩
  choose! d hd hb using hd
  have cmp := (convex_Icc (s q₀ j) (T q₀ j)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr hu.le) ht
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1)] at cmp
  refine cmp.trans ?_
  have hM : 1 ≤ M q₀ j := one_le_two.trans (M_two (by linarith only [hq]) j)
  have len : t-s q₀ j ≤ M q₀ j^(-(1/4:ℝ)) := by
    have := ht.2
    unfold T at this
    linarith only [this]
  unfold m
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left len (by positivity)).trans ?_)
    (by norm_num)
  rw [← Real.rpow_add (zero_lt_one.trans_le hM)]
  exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

end
end FractalPaper.Handover
