import FractalPaper.ExistCauchy
import FractalPaper.ExistComplete
import FractalPaper.ExistCurve

/-! The limit of the Galerkin solutions solves the projected equation in
every order. -/

open MeasureTheory Set TorusEuler Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Exist

noncomputable section

variable {a b : ℝ} {d f W : ℝ → X} {w₀ : X} {w : ℕ → ℝ → X}

/-- Convergence in every order, uniformly in time. -/
def Conv (J : Set ℝ) (w : ℕ → ℝ → X) (W : ℝ → X) : Prop :=
  ∀ m, ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, nm m (w n t - W t) ≤ ε

theorem eq_of_small {u v : X} (h : ∀ ε > (0 : ℝ), nm 0 (u - v) ≤ ε) : u = v := by
  have h1 : nm 0 (u - v) = 0 := le_antisymm (le_of_forall_gt_imp_ge_of_dense h) (nm_nonneg _ _)
  exact sub_eq_zero.mp (eq_zero_of_ip 0 _ (by rw [← nm_sq, h1]; norm_num))

theorem nm_triangle (m : ℕ) (u v z : X) : nm m (u - z) ≤ nm m (u - v) + nm m (v - z) := by
  have h := nm_add m (u - v) (v - z)
  rwa [sub_add_sub_cancel] at h

theorem Approx.exists_conv (h : Approx a b d f w₀ w) : ∃ W : ℝ → X, Conv (Icc a b) w W := by
  have hC (t : ℝ) (ht : t ∈ Icc a b) : Cau fun n => w n t := fun m ε hε => by
    obtain ⟨N, hN⟩ := h.cauchy m ε hε
    exact ⟨N, fun n hn k hk => hN n hn k hk t ht⟩
  choose! W hW using fun t ht => (hC t ht).exists_limit
  refine ⟨W, fun m ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.cauchy m (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn t ht => ?_⟩
  obtain ⟨k, hk, hkN⟩ := (((hW t ht m).eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop N)).exists
  exact (nm_triangle m _ (w k t) _).trans (by linarith [hN n hn k hkN t ht])

theorem Conv.tendsto {J : Set ℝ} (h : Conv J w W) (m : ℕ) :
    TendstoUniformlyOn (fun n t => toH m (w n t)) (fun t => toH m (W t)) atTop J := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := h m (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun n hn t ht => ?_⟩
  rw [dist_comm, dist_eq_norm, ← map_sub]
  exact (hN n hn t ht).trans_lt (half_lt_self hε)

theorem Approx.limit_continuous (h : Approx a b d f w₀ w) (hW : Conv (Icc a b) w W) :
    Curve 0 (Icc a b) W := fun m => contDiffOn_zero.mpr <|
  (hW.tendsto m).continuousOn (Frequently.of_forall fun n t ht =>
    ((h.flow n).deriv m t ht).continuousWithinAt)

/-- The right sides converge as well. -/
theorem Approx.conv_rhs (h : Approx a b d f w₀ w) (hW : Conv (Icc a b) w W) :
    Conv (Icc a b) (fun n t => proj n (rhs (d t) (f t) (w n t)))
      fun t => leray (rhs (d t) (f t) (W t)) := by
  intro m ε hε
  have hWc := h.limit_continuous hW
  have hd0 : Curve 0 (Icc a b) d := fun m => (h.drift m).of_le (by simp)
  have hf0 : Curve 0 (Icc a b) f := fun m => (h.force m).of_le (by simp)
  obtain ⟨R, hR, hw⟩ := h.bound (m + 4)
  obtain ⟨S, hS, hWb⟩ := hWc.bounded (m + 4)
  obtain ⟨D, hD, hd⟩ := h.drift.bounded (m + 4)
  obtain ⟨F, hF, hFb⟩ := (hd0.rhs hf0 hWc).bounded (m + 1)
  have hc := (cP_pos m).le
  let K : ℝ := 3 * cP m * (R + 2 * D + S)
  have hK : 0 ≤ K := by positivity
  obtain ⟨N₁, hN₁⟩ := hW (m + 4) (ε / (2 * (K + 1))) (by positivity)
  have hδ : 0 < ε / (2 * (F + 1)) := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_err.eventually (gt_mem_nhds hδ))
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn) t ht
  have h2 := (hN₂ n ((le_max_right _ _).trans hn)).le
  refine (nm_triangle m _ (proj n (rhs (d t) (f t) (W t))) _).trans ?_
  have h3 : nm m (proj n (rhs (d t) (f t) (w n t)) - proj n (rhs (d t) (f t) (W t))) ≤ ε / 2 := by
    rw [← map_sub]
    refine (nm_proj _ _ _).trans ((nm_rhs_sub m _ _ _ _).trans ?_)
    calc _ ≤ (K + 1) * (ε / (2 * (K + 1))) := by
          refine mul_le_mul (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (le_add_of_nonneg_right zero_le_one)) h1 (nm_nonneg _ _) (by positivity)
          linarith [hw n t ht, hd t ht, hWb t ht]
      _ = ε / 2 := by field_simp
  have h4 : nm m (proj n (rhs (d t) (f t) (W t)) - leray (rhs (d t) (f t) (W t))) ≤ ε / 2 := by
    refine (nm_proj_sub_leray m n _).trans ?_
    calc _ ≤ ε / (2 * (F + 1)) * (F + 1) :=
          mul_le_mul h2 ((hFb t ht).trans (by linarith)) (nm_nonneg _ _) hδ.le
      _ = ε / 2 := by field_simp
  linarith

theorem Approx.limit_deriv (h : Approx a b d f w₀ w) (hW : Conv (Icc a b) w W) (m : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) : HasDerivWithinAt (fun t => toH m (W t))
      (toH m (leray (rhs (d t) (f t) (W t)))) (Icc a b) t := by
  have hd0 : Curve 0 (Icc a b) d := fun m => (h.drift m).of_le (by simp)
  have hf0 : Curve 0 (Icc a b) f := fun m => (h.force m).of_le (by simp)
  have hG := (((hd0.rhs hf0 (h.limit_continuous hW)).leray) m).continuousOn t ht
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hu⟩ := Metric.continuousWithinAt_iff.mp hG (c / 2) (half_pos hc)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hsδ
  obtain ⟨N, hN⟩ := h.conv_rhs hW m (c / 2) (half_pos hc)
  have h1 : Tendsto (fun n => ‖toH m (w n s) - toH m (w n t) -
      (s - t) • toH m (leray (rhs (d t) (f t) (W t)))‖) atTop (𝓝 ‖toH m (W s) - toH m (W t) -
      (s - t) • toH m (leray (rhs (d t) (f t) (W t)))‖) :=
    ((((hW.tendsto m).tendsto_at hs).sub ((hW.tendsto m).tendsto_at ht)).sub_const _).norm
  refine le_of_tendsto h1 (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  have hcv : Convex ℝ (Icc a b ∩ Metric.ball t δ) := (convex_Icc a b).inter (convex_ball t δ)
  have h2 := hcv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := c) (x := t) (y := s)
    (f := fun r => toH m (w n r) - (r - t) • toH m (leray (rhs (d t) (f t) (W t))))
    (f' := fun r => toH m (proj n (rhs (d r) (f r) (w n r))) -
      (1 : ℝ) • toH m (leray (rhs (d t) (f t) (W t))))
    (fun r hr => (((h.flow n).deriv m r hr.1).mono inter_subset_left).sub
      ((((hasDerivAt_id r).sub_const t).smul_const _).hasDerivWithinAt))
    (fun r hr => by
      have h3 := hN n hn r hr.1
      have h4 := (hu hr.1 hr.2).le
      rw [dist_eq_norm] at h4
      have h5 : ‖toH m (proj n (rhs (d r) (f r) (w n r))) - toH m (leray (rhs (d r) (f r) (W r)))‖ ≤
          c / 2 := by rw [← map_sub]; exact h3
      rw [one_smul, ← sub_add_sub_cancel _ (toH m (leray (rhs (d r) (f r) (W r))))]
      exact (norm_add_le _ _).trans (by linarith))
    ⟨ht, Metric.mem_ball_self hδ⟩ ⟨hs, hsδ⟩
  simp only [sub_self, zero_smul, sub_zero] at h2
  refine le_trans (le_of_eq (congrArg norm ?_)) h2
  abel

theorem Approx.limit_mem (h : Approx a b d f w₀ w) (hW : Conv (Icc a b) w W) {t : ℝ}
    (ht : t ∈ Icc a b) : W t ∈ Sol := by
  have e : leray (W t) = W t := by
    refine eq_of_small fun ε hε => ?_
    obtain ⟨N, hN⟩ := hW 0 (ε / 2) (half_pos hε)
    have h1 := hN N le_rfl t ht
    have h2 : nm 0 (leray (W t) - w N t) ≤ ε / 2 := by
      have h3 := nm_leray 0 (W t - w N t)
      rw [map_sub, leray_of_mem ((h.flow N).mem t).2] at h3
      rw [nm_sub_comm] at h1
      exact h3.trans h1
    linarith [nm_triangle 0 (leray (W t)) (w N t) (W t)]
  rw [← e]
  exact leray_mem _

theorem Approx.limit_initial (h : Approx a b d f w₀ w) (hW : Conv (Icc a b) w W) (hab : a ≤ b) :
    W a = w₀ := by
  refine eq_of_small fun ε hε => ?_
  obtain ⟨N₁, hN₁⟩ := hW 0 (ε / 2) (half_pos hε)
  have hδ : 0 < ε / (2 * (nm 1 w₀ + 1)) := div_pos hε (by linarith [nm_nonneg 1 w₀])
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_err.eventually (gt_mem_nhds hδ))
  let n := max N₁ N₂
  have h1 := hN₁ n (le_max_left _ _) a (left_mem_Icc.mpr hab)
  have h2 := (hN₂ n (le_max_right _ _)).le
  have h3 := nm_sub_proj 0 n h.datum
  have h4 : err n * nm 1 w₀ ≤ ε / 2 := by
    have hp := nm_nonneg 1 w₀
    calc _ ≤ ε / (2 * (nm 1 w₀ + 1)) * (nm 1 w₀ + 1) := mul_le_mul h2 (by linarith) hp hδ.le
      _ = ε / 2 := by field_simp
  rw [nm_sub_comm] at h1
  rw [nm_sub_comm, ← h.initial n] at h3
  linarith [nm_triangle 0 (W a) (w n a) w₀]

/-- The equation raises the regularity in time step by step. -/
theorem Approx.limit_smooth (h : Approx a b d f w₀ w) (hW : Conv (Icc a b) w W) (hab : a < b) :
    Curve ∞ (Icc a b) W := by
  have key (k : ℕ) : Curve k (Icc a b) W := by
    induction k with
    | zero => exact h.limit_continuous hW
    | succ k ih =>
      have hd : Curve k (Icc a b) d := fun m => (h.drift m).of_le (by simp)
      have hf : Curve k (Icc a b) f := fun m => (h.force m).of_le (by simp)
      exact fun m => contDiffOn_succ_curve hab (fun t ht => h.limit_deriv hW m ht)
        ((hd.rhs hf ih).leray m)
  exact fun m => contDiffOn_infty.mpr fun k => key k m

end

end FractalPaper.Exist
