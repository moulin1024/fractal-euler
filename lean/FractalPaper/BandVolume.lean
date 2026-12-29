import FractalPaper.Layers

/-! Full-tree slice volumes for one or four roots. All scalar schedules use
the paper's level index, including zero. The factor `b j` counts children of
one parent at level j, and thus uses the new scales at j+1. -/
open Filter Topology

namespace FractalPaper.Layers
noncomputable section

/-- The nonintegral cap is the same at every switch of the placement rule. -/
def branchCap (ρ ν p q S τ : ℝ) : ℝ :=
  supply ρ q τ * demand ν p q * (ρ / (256 * radius q S)) ^ 2

/-- For main-plane grids the two normal counts are bounded separately.
In the unlayered and dense rules the second count is one. -/
theorem grid_cap {ρ ν p q S τ : ℝ} {m n : ℕ} (hρ : 0 < ρ)
    (hm : (m:ℝ) ≤ supply ρ q τ) (hn : (n:ℝ) ≤ demand ν p q) :
    ((m * n * ⌊ρ / (256 * radius q S)⌋₊ ^ 2 : ℕ) : ℝ) ≤ branchCap ρ ν p q S τ := by
  have hr : 0 < radius q S := Real.exp_pos _
  have hg := Nat.floor_le (show 0 ≤ ρ / (256 * radius q S) by positivity)
  unfold branchCap
  push_cast
  exact mul_le_mul (mul_le_mul hm hn (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hm))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hg _) (sq_nonneg _) (by
      exact mul_nonneg ((Nat.cast_nonneg _).trans hm) ((Nat.cast_nonneg _).trans hn))

def scalarVolume (N : ℕ → ℕ) (ρ : ℕ → ℝ) (j : ℕ) : ℝ := N j * ρ j ^ 3

variable {N b : ℕ → ℕ} {ρ ν p q S τ : ℕ → ℝ}

private theorem scalar_step {j : ℕ} (hρ : 0 < ρ j) (hN : N (j+1) = N j * b j) :
    scalarVolume N ρ (j+1) =
      scalarVolume N ρ j * (b j * (ρ (j+1) / ρ j) ^ 3) := by
  unfold scalarVolume
  rw [hN,Nat.cast_mul]
  field_simp

private theorem scalar_initial {n : ℕ} {P Q R : ℝ} (hn : n = 1 ∨ n = 4)
    (hp : 1 ≤ P) (hq : 0 ≤ Q) (hS : 1 ≤ R) :
    (n:ℝ) * radius Q R ^ 3 ≤ Real.exp (-(Q / (2 * P))) := by
  have h₀ : (n:ℝ) ≤ Real.exp 3 := by
    have e := Real.add_one_le_exp 3
    have hn' : (n : ℝ) ≤ 4 := by rcases hn with rfl | rfl <;> norm_num
    linarith
  have t := div_le_self hq (by linarith : 1 ≤ 2 * P)
  unfold radius
  refine (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ Real.exp (-Q - 320 * R) ^ 3)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  linarith

/-- Levelwise bound, allowing the rule and layer exponent to vary. -/
theorem scalar_slice_volume (hN₀ : N 0 = 1 ∨ N 0 = 4)
    (hN : ∀ j, N (j+1) = N j * b j) (hrad : ∀ j, ρ j = radius (q j) (S j))
    (hp : ∀ j, 1 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hS : ∀ j, 1 ≤ S j)
    (hτ : ∀ j, 0 ≤ τ j) (hν : ∀ j, ν j ≤ 1/2)
    (hb : ∀ j, (b j:ℝ) ≤ branchCap (ρ j) (ν (j+1)) (p (j+1)) (q (j+1))
      (S (j+1)) (τ (j+1))) (j : ℕ) :
    scalarVolume N ρ j ≤ Real.exp (-(q j / (2 * p j))) := by
  have hr (k : ℕ) : 0 < ρ k := by rw [hrad]; exact Real.exp_pos _
  induction j with
  | zero =>
    rw [scalarVolume,hrad]
    exact scalar_initial hN₀ (hp 0) (hq 0) (hS 0)
  | succ j ih =>
    have hv : scalarVolume N ρ j ≤ 1 :=
      ih.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (div_nonneg (hq j) (by linarith [hp j]))))
    rw [scalar_step (hr j) (hN j)]
    refine (mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (hr _).le (hr _).le) _)) hv).trans ?_
    refine (mul_le_mul_of_nonneg_right (hb j)
      (pow_nonneg (div_nonneg (hr _).le (hr _).le) _)).trans ?_
    rw [branchCap, hrad (j+1),nominal_volume_ratio (hr j)]
    refine (div_le_self (Real.exp_pos _).le (by norm_num : 1 ≤ (1024*256^2:ℝ))).trans ?_
    rw [Real.exp_le_exp]
    have e : -(1/2 - ν (j+1) + ν (j+1)/p (j+1))*q (j+1) =
        -(q (j+1)/2 - ν (j+1)*(1-1/p (j+1))*q (j+1)) := by ring
    linarith [deficit (hν (j+1)) (hp (j+1)) (hq (j+1)),hS (j+1),hτ (j+1)]

/-- Counts when both normal directions are filled to the prescribed
threshold. There are four integer parts, retaining the square grid. -/
def fullBranch (ρ ν p q S τ : ℝ) : ℕ :=
  ⌊supply ρ q τ⌋₊ * ⌊demand ν p q⌋₊ * ⌊ρ / (256 * radius q S)⌋₊ ^ 2

theorem fullBranch_cap {r v P Q R t : ℝ} (hr : 0 < r) :
    (fullBranch r v P Q R t : ℝ) ≤ branchCap r v P Q R t := by
  exact grid_cap hr (Nat.floor_le (by unfold supply; positivity))
    (Nat.floor_le (Real.exp_pos _).le)

/-- The four floor losses cost a factor at most 16. -/
private theorem full_step {r P Q R t : ℝ} (hr : 0 < r) (hp : 1 ≤ P) (hq : 0 ≤ Q)
    (hH : 1 ≤ supply r Q t) (hstep : 256 * radius Q R ≤ r) :
    let a := (fullBranch r (1/2) P Q R t : ℝ) * (radius Q R / r) ^ 3
    let l := Real.exp (-(Q/(2*P)) - 320 * R - t) / (1024 * 256^2)
    l / 16 ≤ a ∧ a ≤ l := by
  have b := volume_ratio hr hH (demand_ge_one (by norm_num : (0:ℝ) ≤ 1/2) hp hq) hstep
  have he : -(1/2 - 1/2 + (1/2)/P)*Q = -(Q/(2*P)) := by ring
  simpa only [fullBranch,Nat.cast_mul,Nat.cast_pow,he] using b

private theorem log_loss_limit {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hS : Tendsto (fun j => S j / L j) atTop (𝓝 0))
    (hτ : Tendsto (fun j => τ j / L j) atTop (𝓝 0)) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun j => -Real.log (Real.exp (-L j - 320 * S j - τ j) / k) / L j)
      atTop (𝓝 1) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).add (hS.const_mul 320)).add hτ).add
    (hL.const_div_atTop (Real.log k))
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with j hj
  rw [Real.log_div (Real.exp_pos _).ne' hk.ne', Real.log_exp]
  field_simp
  ring

/-- A scalar form of the full-dimensional recursion, independent of the
starting population. The denominator grows fast enough to discard all
earlier losses. -/
private theorem log_loss_recursion {V A L : ℕ → ℝ}
    (hV : 0 < V 0) (hstep : ∀ j, V (j+1) = V j * A j)
    (hA : ∀ j,
      let l := Real.exp (-L (j+1) - 320 * S (j+1) - τ (j+1)) / (1024 * 256^2)
      l / 16 ≤ A j ∧ A j ≤ l)
    (hL : Tendsto L atTop atTop)
    (hprev : Tendsto (fun j => L j / L (j+1)) atTop (𝓝 0))
    (hS : Tendsto (fun j => S j / L j) atTop (𝓝 0))
    (hτ : Tendsto (fun j => τ j / L j) atTop (𝓝 0)) :
    Tendsto (fun j => -Real.log (V j) / L j) atTop (𝓝 1) := by
  have pos (j : ℕ) : 0 < A j := lt_of_lt_of_le (by positivity) (hA j).1
  have pV (j : ℕ) : 0 < V j := by
    induction j with
    | zero => exact hV
    | succ j ih => rw [hstep]; exact mul_pos ih (pos j)
  have hc : Tendsto (fun j => -Real.log (A j) / L (j+1)) atTop (𝓝 1) := by
    have low := (log_loss_limit hL hS hτ (by norm_num : (0:ℝ) < 1024 * 256 ^ 2)).comp
      (tendsto_add_atTop_nat 1)
    have high := (log_loss_limit hL hS hτ (by norm_num : (0:ℝ) < 1024 * 256 ^ 2 * 16)).comp
      (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
    · filter_upwards [(hL.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0] with j hj
      exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (pos j) (hA j).2)) hj.le
    · filter_upwards [(hL.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0] with j hj
      simp only [Function.comp_apply,← div_div (b := (1024*256^2:ℝ)) (c := 16)]
      exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by positivity) (hA j).1)) hj.le
  refine tendsto_of_recursion hprev hc ?_
  filter_upwards [hL.eventually_gt_atTop 0] with j hj
  rw [hstep,Real.log_mul (pV j).ne' (pos j).ne',mul_comm (L j / L (j+1)),div_mul_div_cancel₀ hj.ne']
  ring

/-- Sharp loss at D=3, with the original level indices. The extra initial
factor from the four-root construction is absorbed by the same recursion. -/
theorem scalar_full_dimension_loss (hN₀ : N 0 = 1 ∨ N 0 = 4)
    (hN : ∀ j, N (j+1) = N j * b j) (hrad : ∀ j, ρ j = radius (q j) (S j))
    (hp : ∀ j, 4 ≤ p j) (hq : ∀ j, 0 < q j) (hS : ∀ j, 0 ≤ S j)
    (hτ : ∀ j, 0 ≤ τ j ∧ τ j ≤ 4 * S j)
    (hpstep : ∀ j, p (j+1) ≤ 2 * p j) (hqstep : ∀ j, q (j+1) = p j * q j)
    (hSstep : ∀ j, S (j+1) = 400 * S j) (hp' : Tendsto p atTop atTop)
    (hH : ∀ j, 1 ≤ supply (ρ j) (q (j+1)) (τ (j+1)))
    (hstep : ∀ j, 256 * ρ (j+1) ≤ ρ j)
    (hb : ∀ j, b j = fullBranch (ρ j) (1/2) (p (j+1)) (q (j+1)) (S (j+1)) (τ (j+1))) :
    Tendsto (fun j => -Real.log (scalarVolume N ρ j) / (q j / (2 * p j))) atTop (𝓝 1) := by
  let L (j : ℕ) := q j / (2 * p j)
  obtain ⟨_,hL,prev,small⟩ :=
    loss_scale_limits (ℓ := L) hp hq hS hpstep hqstep hSstep (fun _ => rfl) hp'
  have hSL : Tendsto (fun j => S j / L j) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using small 1
  have hτL : Tendsto (fun j => τ j / L j) atTop (𝓝 0) := by
    have e := hSL.const_mul 4
    rw [mul_zero] at e
    have hpos (j : ℕ) : 0 ≤ L j := div_nonneg (hq j).le (by linarith [hp j])
    exact squeeze_zero (fun j => div_nonneg (hτ j).1 (hpos j)) (fun j => by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hτ j).2 (hpos j)) e
  have hr (k : ℕ) : 0 < ρ k := by rw [hrad]; exact Real.exp_pos _
  refine log_loss_recursion (V := scalarVolume N ρ)
    (A := fun j => (b j : ℝ) * (ρ (j+1) / ρ j) ^ 3) ?_
    (fun j => scalar_step (hr j) (hN j)) ?_ hL prev hSL hτL
  · have hn : 0 < (N 0 : ℝ) := by rcases hN₀ with h | h <;> norm_num [h]
    exact mul_pos hn (pow_pos (hr 0) _)
  · intro j
    have hs := hstep j
    rw [hrad (j+1)] at hs
    rw [hb,hrad (j+1)]
    exact full_step (hr j) (by linarith [hp (j+1)]) (hq (j+1)).le (hH j) hs

end
end FractalPaper.Layers
