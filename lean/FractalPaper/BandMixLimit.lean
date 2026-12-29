import FractalPaper.BandSingleLimit
import FractalPaper.BandLoss

/-! Mixed populations on the full tree. The choice at parent level j
determines the exponent at child level j+1. The error tends to zero
for arbitrary interleavings, with arbitrary positive initial population. -/

open Filter
open scoped Topology

namespace FractalPaper.Bands
noncomputable section

open Layers

set_option maxHeartbeats 550000

def mixedCount (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (D : ℝ)
    (dense : ℕ → Prop) [DecidablePred dense] (j : ℕ) : ℕ :=
  if dense j then denseCount p₀ u W j * g p₀ u W j ^ 2
  else singleCount D (scaleQ p₀ u W j) (scaleQ p₀ u W (j+1))

variable {p₀ : ℕ} {u D : ℝ} {W : ℕ → ℝ} {N : ℕ → ℕ}
local notation "Q" => scaleQ p₀ u W
local notation "R" => ρ p₀ u W
local notation "A" => (fun j => Real.log (1 / R j))
local notation "G" => g p₀ u W

namespace Schedule

variable (a : Schedule p₀ u W)
include a

private theorem next_radius_top : Tendsto (fun j => A (j+1)) atTop atTop :=
  tendsto_atTop_mono (fun j => (a.radius_log (j+1)).1) a.child_frequency_limit

private theorem log_pos (j : ℕ) : 0 < A j :=
  (one_pos.trans_le (a.q_ge j)).trans_le (a.radius_log j).1

theorem single_branch_limit (hD : 0 ≤ D) (hD' : D ≤ 2) :
    Tendsto (fun j => Real.log (singleCount D (Q j) (Q (j+1))) / A (j+1)) atTop (𝓝 D) := by
  have ht := (a.singleG_limit (D := D)).mul a.frequency_radius_limit
  rw [mul_one] at ht
  have gLim : Tendsto (fun j => singleG D (Q j) / A j) atTop (𝓝 D) :=
    ht.congr (fun j => div_mul_div_cancel₀ (one_pos.trans_le (a.q_ge j)).ne')
  have lim := (gLim.comp (tendsto_add_atTop_nat 1)).sub (gLim.mul a.limits.2.1)
  rw [mul_zero,sub_zero] at lim
  refine tendsto_log_floor (Y := fun j => Real.exp (singleG D (Q (j+1)) - singleG D (Q j)))
    (fun j => (Nat.one_le_floor_iff _).mp
      (a.single_count (by linarith only [a.hundred]) hD hD' j).1) a.next_radius_top ?_
  refine lim.congr (fun j => ?_)
  simp only [Function.comp_apply,Real.log_exp,sub_div,div_mul_div_cancel₀ (a.log_pos j).ne']

theorem dense_normal_limit :
    Tendsto (fun j => Real.log (denseCount p₀ u W j) / A (j+1)) atTop (𝓝 0) := by
  refine tendsto_log_floor (Y := fun j => Real.exp (Real.sqrt (Q (j+1) * Q j)))
    (fun _ => Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)) a.next_radius_top ?_
  simp only [Real.log_exp]
  have h := a.limits.2.1.sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero (fun j => div_nonneg (Real.sqrt_nonneg _) (a.log_pos _).le) ?_ h
  intro j
  have hp := a.log_pos (j+1)
  have hq := zero_le_one.trans (a.q_ge j)
  have hq' := zero_le_one.trans (a.q_ge (j+1))
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,Real.sq_sqrt (mul_nonneg hq' hq),div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  calc
    _ ≤ A (j+1)*A j*A (j+1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (a.radius_log (j+1)).1 (a.radius_log j).1 hq hp.le) hp.le
    _ = _ := by ring

theorem mix_side_limit :
    Tendsto (fun j => Real.log (G j) / A (j+1)) atTop (𝓝 1) := by
  refine tendsto_log_floor (Y := fun j => R j / (256 * R (j+1)))
    (fun j => (one_le_div (mul_pos (by norm_num) (radius_pos p₀ u W (j+1)))).mpr
      (a.step j)) a.next_radius_top ?_
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub a.limits.2.1).sub
    (a.next_radius_top.const_div_atTop (Real.log 256))
  rw [sub_zero,sub_zero] at h
  refine h.congr (fun j => ?_)
  have hr := radius_pos p₀ u W j
  have hr' := radius_pos p₀ u W (j+1)
  have he : Real.log (R j / (256 * R (j+1))) = A (j+1) - A j - Real.log 256 := by
    dsimp only
    rw [Real.log_div hr.ne' (by positivity),Real.log_mul (by norm_num) hr'.ne',
      one_div,one_div,Real.log_inv,Real.log_inv]
    ring
  rw [he,sub_div,sub_div,div_self (a.log_pos (j+1)).ne']

theorem dense_branch_limit :
    Tendsto (fun j => Real.log ((denseCount p₀ u W j * G j ^ 2 : ℕ) : ℝ) / A (j+1))
      atTop (𝓝 2) := by
  have h := a.dense_normal_limit.add (a.mix_side_limit.const_mul 2)
  rw [zero_add,mul_one] at h
  refine h.congr (fun j => ?_)
  have hp : (denseCount p₀ u W j : ℝ) ≠ 0 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mp (a.dense_planes j).1
  have hg : (G j : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp (a.side_count j)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul hp (pow_ne_zero _ hg),Real.log_pow]
  push_cast
  ring

variable {dense : ℕ → Prop} [DecidablePred dense]
local notation "B" => mixedCount p₀ u W D dense

theorem mixed_count_pos (dense : ℕ → Prop) [DecidablePred dense]
    (hD : 0 ≤ D) (hD' : D ≤ 2) (j : ℕ) : 0 < mixedCount p₀ u W D dense j := by
  unfold mixedCount
  split
  · exact Nat.mul_pos (a.dense_planes j).1 (pow_pos (a.side_count j) _)
  · exact (a.single_count (by linarith only [a.hundred]) hD hD' j).1

theorem mixed_branch_error (dense : ℕ → Prop) [DecidablePred dense]
    (hD : 0 ≤ D) (hD' : D ≤ 2) :
    Tendsto (fun j => Real.log (mixedCount p₀ u W D dense j) / A (j+1) -
      (if dense j then 2 else D)) atTop (𝓝 0) := by
  have hd := a.dense_branch_limit.sub_const 2
  have hs := (a.single_branch_limit hD hD').sub_const D
  rw [sub_self] at hd hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hd ε hε,Metric.tendsto_nhds.mp hs ε hε] with j h₁ h₂
  unfold mixedCount
  split
  · exact h₁
  · exact h₂

theorem mixed_error (hD : 0 ≤ D) (hD' : D ≤ 2) (hN : 0 < N 0)
    (next : ∀ j, N (j+1) = N j * B j) :
    Tendsto (fun j => Real.log (N (j+1)) / A (j+1) - (if dense j then 2 else D))
      atTop (𝓝 0) := by
  let d (j : ℕ) := if dense (j-1) then 2 else D
  let E (j : ℕ) := Real.log (N j) / A j - d j
  have dn (j : ℕ) : 0 ≤ d j := by unfold d; split <;> linarith only [hD]
  have du (j : ℕ) : d j ≤ 2 := by unfold d; split <;> linarith only [hD']
  have pos (j : ℕ) : 0 < N j := by
    induction j with
    | zero => exact hN
    | succ j ih => rw [next]; exact Nat.mul_pos ih (a.mixed_count_pos dense hD hD' j)
  have bd (j : ℕ) := div_nonneg (a.log_pos j).le (a.log_pos (j+1)).le
  have ht := a.limits.2.1.mul_const 2
  rw [zero_mul] at ht
  have small : Tendsto (fun j => A j / A (j+1) * d j) atTop (𝓝 0) :=
    squeeze_zero (fun j => mul_nonneg (bd j) (dn j))
      (fun j => mul_le_mul_of_nonneg_left (du j) (bd j)) ht
  have hr := small.add (a.mixed_branch_error dense hD hD')
  rw [add_zero] at hr
  have he : Tendsto E atTop (𝓝 0) := by
    refine tendsto_of_recursion a.limits.2.1 hr (Eventually.of_forall fun j => ?_)
    have bne : (B j : ℝ) ≠ 0 := by
      exact_mod_cast (a.mixed_count_pos dense hD hD' j).ne'
    have nne : (N j : ℝ) ≠ 0 := by exact_mod_cast (pos j).ne'
    have eq : d (j+1) = if dense j then 2 else D := by simp [d]
    unfold E
    rw [eq,next,Nat.cast_mul,Real.log_mul nne bne,add_div,mul_sub,
      mul_comm (A j / A (j+1)) (Real.log (N j) / A j),div_mul_div_cancel₀ (a.log_pos j).ne']
    ring
  simpa only [Function.comp_def,E,d,Nat.add_sub_cancel] using he.comp (tendsto_add_atTop_nat 1)

theorem mixed_single_subseq (hD : 0 ≤ D) (hD' : D ≤ 2) (hN : 0 < N 0)
    (next : ∀ j, N (j+1) = N j * B j)
    {f : ℕ → ℕ} (ht : Tendsto f atTop atTop) (hf : ∀ᶠ j in atTop, ¬ dense (f j)) :
    Tendsto (fun j => Real.log (N (f j+1)) / A (f j+1)) atTop (𝓝 D) := by
  have h := ((a.mixed_error hD hD' hN next).comp ht).add_const D
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hf] with j hj
  simp only [Function.comp_apply,hj,↓reduceIte,sub_add_cancel]

theorem mixed_lower (hD : 0 ≤ D) (hD' : D ≤ 2) (hN : 0 < N 0)
    (next : ∀ j, N (j+1) = N j * B j) {s : ℝ} (hs : s < D) :
    ∀ᶠ j in atTop, s < Real.log (N j) / A j := by
  have h := (a.mixed_error hD hD' hN next).eventually (lt_mem_nhds (sub_neg.mpr hs))
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (k+1)] with j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have he : s - D < Real.log (N (i+1)) / A (i+1) - (if dense i then 2 else D) :=
    hk i (by omega)
  split at he <;> linarith only [he,hD']

theorem mixed_two (hN : 0 < N 0)
    (next : ∀ j, N (j+1) = N j * mixedCount p₀ u W 2 dense j) :
    Tendsto (fun j => Real.log (N j) / A j) atTop (𝓝 2) := by
  have h := (a.mixed_error (by norm_num : (0:ℝ) ≤ 2) le_rfl hN next).add_const 2
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [ite_self,sub_add_cancel,zero_add] using h

end Schedule

end
end FractalPaper.Bands
