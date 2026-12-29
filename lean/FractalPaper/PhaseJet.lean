import FractalPaper.PhaseWindow
import FractalPaper.PowerCost

/-! Derivatives of the cut-off linear phase. The undifferentiated
linear factor contributes a radius on the support of the window. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Control.Phase
noncomputable section
open Endpoint

set_option maxHeartbeats 650000

variable {L K ρ : ℝ} {ν x : Vec3}

def kernel (ρ : ℝ) (ν x : Vec3) := window ρ x * ⟪ν,x⟫_ℝ

theorem kernel_smooth (ν : Vec3) (hr : 0 < ρ) : ContDiff ℝ ∞ (kernel ρ ν) :=
  (window_smooth hr).mul (innerSL ℝ ν).contDiff

theorem kernel_one (ν : Vec3) (hr : 0 < ρ) (hx : ‖x‖ ≤ 4*ρ) :
    kernel ρ ν x = ⟪ν,x⟫_ℝ := by
  rw [kernel,window_one hr hx,one_mul]

theorem kernel_zero (ν : Vec3) (hr : 0 < ρ) (hx : 5*ρ ≤ ‖x‖) :
    kernel ρ ν x = 0 := by
  rw [kernel,window_zero hr hx,zero_mul]

theorem kernel_far (ν : Vec3) (hr : 0 < ρ) (hx : 5*ρ < ‖x‖) :
    kernel ρ ν =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact kernel_zero ν hr (le_of_lt hy)

def windowCost (m : ℕ) := ∑ i ∈ Finset.range (m+2), (window_jet i).choose

theorem windowCost_nonneg (m : ℕ) : 0 ≤ windowCost m :=
  Finset.sum_nonneg fun i _ => (window_jet i).choose_spec.1.le

def jetCost (m : ℕ) (K : ℝ) := 2^(m+1) * (windowCost m * 5) * K^2 * (8*K^32)^m

theorem jet_growth (m : ℕ) : PolyGrowth (jetCost m) :=
  ((PolyGrowth.const (2^(m+1) * (windowCost m * 5))).mul (PolyGrowth.id.pow 2)).mul
    (((PolyGrowth.const 8).mul (PolyGrowth.id.pow 32)).pow m)

theorem jet_nonneg (m : ℕ) (K : ℝ) : 0 ≤ jetCost m K := by
  have hc := windowCost_nonneg m
  unfold jetCost
  positivity

private theorem linear_bound (ν : Vec3) (hr : 0 < ρ) (hx : ‖x‖ ≤ 5*ρ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (innerSL ℝ ν) x‖ ≤ (5 * ρ * ‖ν‖) * ρ⁻¹ ^ j := by
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one,mul_comm (5 * ρ)]
    exact (norm_inner_le_norm ν x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  | succ i =>
    have h : fderiv ℝ (innerSL ℝ ν) = fun _ => innerSL ℝ ν :=
      funext fun _ => (innerSL ℝ ν).fderiv
    rw [← norm_iteratedFDeriv_fderiv,h]
    by_cases hi : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero,pow_one,
        show 5 * ρ * ‖ν‖ * ρ⁻¹ = 5 * ‖ν‖ by field_simp]
      have hν : ‖innerSL ℝ ν‖ ≤ ‖ν‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => norm_inner_le_norm ν y)
      exact hν.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
    · rw [iteratedFDeriv_const_of_ne hi,Pi.zero_apply,norm_zero]
      positivity

private theorem product_bound {w : Vec3 → ℝ} (cw : ContDiff ℝ ∞ w) {j : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i ≤ j, ‖iteratedFDeriv ℝ i w x‖ ≤ C * ρ⁻¹^i)
    (ν : Vec3) (hr : 0 < ρ) (hx : ‖x‖ ≤ 5*ρ) :
    ‖iteratedFDeriv ℝ j (fun y => w y * ⟪ν,y⟫_ℝ) x‖ ≤
      2^j * (C * (5 * ρ * ‖ν‖) * ρ⁻¹^j) := by
  refine (norm_iteratedFDeriv_mul_le cw (innerSL ℝ ν).contDiff x (n := j) (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (C * (5 * ρ * ‖ν‖) * ρ⁻¹^j) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      calc
        _ ≤ (j.choose i : ℝ) * (C * ρ⁻¹^i) * ((5 * ρ * ‖ν‖) * ρ⁻¹^(j-i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hw i hij) (by positivity))
            (linear_bound ν hr hx (j-i)) (norm_nonneg _) (by positivity)
        _ = _ := by
          have hp : ρ⁻¹^i * ρ⁻¹^(j-i) = ρ⁻¹^j := by rw [← pow_add,Nat.add_sub_of_le hij]
          rw [← hp]
          ring
    _ = _ := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

theorem weighted (m : ℕ) (hl : 1 ≤ L) (hk : 1 ≤ K) (hr : 0 < ρ)
    (hi : ρ⁻¹ ≤ 8*(L*K^32)) (hv : ‖ν‖ ≤ K^2) :
    Weighted m L (jetCost m K) (fderiv ℝ (kernel ρ ν)) := by
  intro j hj x
  rw [norm_iteratedFDeriv_fderiv]
  by_cases hx : 5*ρ < ‖x‖
  · rw [((kernel_far ν hr hx).iteratedFDeriv ℝ (j+1)).eq_of_nhds,
      iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg (jet_nonneg m K) (pow_nonneg (zero_le_one.trans hl) _)
  have hc := windowCost_nonneg m
  have hw (i : ℕ) (hij : i ≤ j+1) :
      ‖iteratedFDeriv ℝ i (window ρ) x‖ ≤ windowCost m * ρ⁻¹^i := by
    refine ((window_jet i).choose_spec.2 ρ hr x).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact Finset.single_le_sum (f := fun z => (window_jet z).choose)
      (fun z _ => (window_jet z).choose_spec.1.le) (Finset.mem_range.mpr (by omega))
  refine (product_bound (window_smooth hr) hc hw ν hr (le_of_not_gt hx)).trans ?_
  have hL := zero_lt_one.trans_le hl
  have hp : ρ⁻¹^j ≤ (8*K^32)^m * L^j := by
    rw [mul_left_comm] at hi
    refine (pow_le_pow_left₀ (by positivity) hi j).trans ?_
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk)) hj) (by positivity)
  calc
    _ = 2^(j+1) * (windowCost m * 5) * ‖ν‖ * (ρ⁻¹^j) := by
      rw [pow_succ ρ⁻¹]
      field_simp
    _ ≤ 2^(m+1) * (windowCost m * 5) * K^2 * ((8*K^32)^m * L^j) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_succ hj)) (by positivity))
        hv (norm_nonneg _) (by positivity)) hp (by positivity) (by positivity)
    _ = _ := by rw [jetCost,← mul_assoc]

end
end FractalPaper.Control.Phase
