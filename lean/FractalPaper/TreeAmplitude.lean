import FractalPaper.TreeDirection

/-! The positive first amplitude coordinate fixes the sign throughout
the handover. The other coordinates are paid for before summing the
turns over the actual ancestral chain. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

open NormedSpace (normalize)

set_option maxHeartbeats 250000

private theorem amp_turn {o : Axes} {u : Vec3} {l M ε J : ℝ} {y : Col}
    (ho : Orthonormal ℝ o) (hl : 0 < l) (hM : 0 < M) (hj : 1 ≤ J) (hi : l⁻¹ ≤ ε)
    (small : ε*J^2 ≤ 1/10000000000)
    (hy : y = amp l M o u) (h₀ : 0 < y 0) (ha : |y 1/y 0| ≤ 3) (hb : |y 2/y 0| ≤ 30*J^2) :
    ‖normalize u - o 0‖ ≤ 66*(ε*J^2) := by
  let B := M*y 0
  have pos : 0 < B := mul_pos hM h₀
  have hε := (inv_nonneg.mpr hl.le).trans hi
  have e := expand_axes ho u
  rw [Fin.sum_univ_three,proj_amp hl hM hy h₀] at e
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val, mul_one] at e
  have eq : u - B • o 0 =
      (B*(y 1/y 0/l)) • o 1 + (B*(y 2/y 0/l)) • o 2 := by
    rw [← e]
    unfold B
    abel
  have near : ‖u - B • o 0‖ ≤ 33*(ε*J^2)*B := by
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,ho.norm_eq_one,mul_one,abs_mul,abs_of_pos pos,
      abs_div (_ / _) l,abs_of_pos hl]
    rw [div_eq_mul_inv _ l,div_eq_mul_inv _ l]
    have h₁ := mul_le_mul ha hi (inv_nonneg.mpr hl.le) (by norm_num)
    have h₂ := mul_le_mul hb hi (inv_nonneg.mpr hl.le) (by positivity)
    have sum : |y 1/y 0| * l⁻¹ + |y 2/y 0| * l⁻¹ ≤ 33*(ε*J^2) := by
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (one_le_pow₀ hj (n := 2)) hε]
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left sum pos.le).trans_eq (mul_comm _ _)
  exact (Limits.cone_normalize (ho.norm_eq_one 0) pos
    (by linarith only [small] : 33*(ε*J^2) ≤ 1/2) near).2.2.trans_eq (by ring)

private theorem amp_ratios {T l κ J δ η r : ℝ} {B D : ℝ → Mat}
    {p y : ℝ → Col} (h : Accurate T l κ J δ η B D p y)
    (hη : 0 < η) (ht : r ∈ Icc 0 T) :
    0 < y r 0 ∧ |y r 1/y r 0| ≤ 3 ∧ |y r 2/y r 0| ≤ 30*J^2 := by
  obtain ⟨z,w,h₀,f⟩ := frozen_exists h.positive h.cap hη
  have hz := h.amplitude (f T) h₀ r ht
  obtain ⟨hpos,_,_,ha,hb⟩ := direction (f T) h.positive h.cap ht h.length h.nonneg h.small
    hz (h.cov r ht).1 (h.ortho r ht)
  exact ⟨hpos,ha,hb⟩

section

variable {s T l M Ω κ b J ε η : ℝ} {A E Y : ℝ → Op} {a k u v : ℝ → Vec3}

/-- Alignment of the amplitudes on the entire untruncated transfer window. -/
theorem Window.amplitude_turn (h : Window s T l M Ω κ b J ε A E a k)
    (d : Daughter s T l M Ω η A E a k u v) (hη : 0 < η) {r : ℝ} (ht : r ∈ Icc 0 T) :
    ‖NormedSpace.normalize (u (physical s Ω r)) - NormedSpace.normalize (a (physical s Ω r))‖ ≤
      66*(ε*J^2) := by
  obtain ⟨hpos,ha,hb⟩ := amp_ratios (h.accurate d) hη ht
  have ho := h.parent.orthonormal (physical_mem s h.speed_pos ht)
  have turn := amp_turn ho h.stretch h.mass_pos h.long h.inv (h.power (by decide : 2 ≤ 20))
    (u := u (physical s Ω r)) (y := coordinatesA s Ω l M a k u r) rfl hpos ha hb
  have id (x y : Vec3) : axes x y 0 = NormedSpace.normalize x := rfl
  rw [id] at turn
  exact turn

variable {q : ℝ} {j : ℕ}

theorem Passage.amplitude_turn (h : Passage q j b κ A Y a k u v) (hs : Synced q j b κ) :
    ‖normalize (u (Parameters.s q (j+1))) - normalize (a (Parameters.s q (j+1)))‖ ≤
      66 * Parameters.M q j^(-(1/6:ℝ)) := by
  obtain ⟨hb,hb',hk,_⟩ := hs.bounds
  obtain ⟨hd,hJ,eq,_⟩ := transfer_clock hs.large j (by linarith only [hb] : 1/2 ≤ b)
    (by linarith only [hb']) hs.secondary_pos hk
  obtain ⟨η,hη,d⟩ := h.daughter
  have hi : effective q j b κ / κ ∈ Icc 0 (effective q j b κ / κ + 1) :=
    ⟨div_nonneg (zero_le_one.trans hd) hs.secondary_pos.le,le_add_of_nonneg_right zero_le_one⟩
  have e := h.window.amplitude_turn d hη hi
  rw [eq] at e
  have hm : 1 ≤ Parameters.M q j := one_le_two.trans (M_two (by linarith only [hs.large]) j)
  have nonneg := zero_le_one.trans hm
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h.window.long) hJ 2)
    (Real.rpow_nonneg nonneg _)).trans ?_
  rw [← Real.rpow_mul_natCast nonneg,← Real.rpow_add (zero_lt_one.trans_le hm)]
  exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

end

variable {p₀ : ℕ} {Qi H : ℝ} {W : ℕ → ℝ} {I J : Labels} {j : ℕ}
local notation "q₀" => Real.log (p₀*Qi)

variable {S : Stage p₀ Qi H W 0 I} {B : Stage p₀ Qi H W j J}
    {o : I.Index} {i : J.Index}

theorem Stage.a_drift (X : Stage p₀ Qi H W j J) (i : J.Index) {t : ℝ}
    (ht : t ∈ Icc (s q₀ j) (T q₀ j)) :
    ‖normalize (X.a i t) - normalize (X.a i (s q₀ j))‖ ≤ 3*turn q₀ j :=
  (X.axis_drift i 0 ht).trans (mul_le_mul_of_nonneg_left (drift_le_turn (X.synced i).large j)
    (by norm_num))

theorem FromRoot.amplitude_cost (h : FromRoot S o B i) :
    ‖normalize (B.a i (s q₀ j)) - normalize (S.a o 0)‖ + 140*turn q₀ j ≤
      140*turn q₀ 0 := by
  induction h with
  | root => simp [s]
  | @child j J B C N hn i prev ih =>
    have hq := (B.synced (C.parent i)).large
    have hstep := (hn.passage i).amplitude_turn (B.synced (C.parent i))
    have step : ‖normalize (N.a i (s q₀ (j+1))) -
        normalize (B.a (C.parent i) (s q₀ (j+1)))‖ ≤ 66 * turn q₀ j :=
      hstep.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (refK_pos q₀ j).le)
        (by norm_num))
    obtain ⟨hl,hu,ht⟩ := nested hq j
    have mem : s q₀ (j+1) ∈ Icc (s q₀ j) (T q₀ j) :=
      ⟨(le_add_of_nonneg_right (inv_pos.mpr (Ω_pos q₀ j)).le).trans hl.le,(hu.trans ht).le⟩
    have drift := B.a_drift (C.parent i) mem
    have h₁ := (norm_sub_le_norm_sub_add_norm_sub _
      (normalize (B.a (C.parent i) (s q₀ (j+1)))) _).trans (add_le_add step drift)
    refine (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _
      (normalize (B.a (C.parent i) (s q₀ j))) _) _).trans ?_
    linarith only [ih,h₁,turn_half hq j,turn_pos q₀ j]

theorem FromRoot.amplitude_active (h : FromRoot S o B i)
    {t : ℝ} (ht : t ∈ Icc (s q₀ j) (T q₀ j)) :
    ‖normalize (B.a i t) - normalize (S.a o 0)‖ ≤ 140*turn q₀ 0 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (normalize (B.a i (s q₀ j))) _).trans ?_
  linarith only [B.a_drift i ht,h.amplitude_cost,turn_pos q₀ j]

theorem FromRoot.frame (h : FromRoot S o B i)
    {t : ℝ} (ht : t ∈ Icc (s q₀ j) (T q₀ j)) :
    ‖normalize (B.a i t) - normalize (S.a o 0)‖ +
      ‖normalize (B.k i t) - normalize (S.k o 0)‖ ≤ 350*turn q₀ 0 :=
  (add_le_add (h.amplitude_active ht) (h.active ht)).trans_eq (by ring)

/-- The cutoff precedes the choice of strategy, root, generation and vertex. -/
theorem frame_coherence (hp : 1 ≤ p₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Qi : ℝ in atTop, ∀ {H : ℝ} {W : ℕ → ℝ} {I J : Labels} {j : ℕ}
      {S : Stage p₀ Qi H W 0 I} {B : Stage p₀ Qi H W j J}
      {o : I.Index} {i : J.Index}, FromRoot S o B i →
        ∀ t ∈ Icc (s (Real.log (p₀*Qi)) j) (T (Real.log (p₀*Qi)) j),
          ‖normalize (B.a i t) - normalize (S.a o 0)‖ +
          ‖normalize (B.k i t) - normalize (S.k o 0)‖ ≤ δ := by
  have ht := (turn_limit hp).const_mul 350
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with Qi hq
  intro H W I J j S B o i h t ht
  exact (h.frame ht).trans (le_of_lt hq)

end
end FractalPaper.Handover
