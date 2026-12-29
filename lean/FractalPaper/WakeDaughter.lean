import FractalPaper.WakeStep
import FractalPaper.ConeLimit

/-! The packets of the last counted generation before their own transfer.
Their strength is already comparable to the final one and their covector is
transverse to the observer, since it has aligned with the maternal one. -/

open Set Filter TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

theorem refK_limit {q : ℝ} (hq : 1000000 ≤ q) : Tendsto (refK q) atTop (𝓝 0) := by
  have root : Tendsto (fun j => √(refK q j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun j => le_add_of_nonneg_right (Real.rpow_nonneg (Real.exp_pos _).le _)) (bend_zero hq)
  have lim := root.pow 2
  rw [zero_pow two_ne_zero] at lim
  exact lim.congr fun j => Real.sq_sqrt (refK_pos q j).le

theorem normalize_near {x y : Vec3} {ε : ℝ} (pos : 0 < ‖x‖) (h : ‖y-x‖ ≤ ε*‖x‖) :
    ‖normalize y - normalize x‖ ≤ 2*ε := by
  have hy := NormedSpace.norm_smul_normalize y
  have hx := NormedSpace.norm_smul_normalize x
  have e : ‖x‖ • (normalize y - normalize x) = (‖x‖-‖y‖) • normalize y + (y-x) := by
    rw [smul_sub,hx,sub_smul,hy]
    abel
  have n := congrArg norm e
  rw [norm_smul,norm_norm] at n
  have h₁ : ‖(‖x‖-‖y‖) • normalize y‖ ≤ ‖y-x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (normalize_le y)).trans (abs_norm_sub_norm_le y x)
  have h₂ : ‖x‖*‖normalize y - normalize x‖ ≤ ‖x‖*(2*ε) := by
    rw [n]
    refine (norm_add_le _ _).trans ?_
    linarith only [h,h₁]
  exact le_of_mul_le_mul_left h₂ pos

/-- The two small errors in the direction of a daughter. -/
def twist (q : ℝ) (k : ℕ) : ℝ := 80*refK q k + 2*((M q k^(1/100:ℝ))^3*span q k)

theorem twist_limit {q : ℝ} (hq : 1000000 ≤ q) : Tendsto (twist q) atTop (𝓝 0) := by
  have big : Tendsto (M q) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    unfold sigma
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 400)).const_mul_atTop
      (by positivity)
  have small : Tendsto (fun k => M q k^(-(47/100:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 47/100)).comp big
  have lim := ((refK_limit hq).const_mul 80).add (small.const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at lim
  refine squeeze_zero (fun k => ?_) (fun k => ?_) lim
  · have h₁ := refK_pos q k
    have h₂ := span_pos q k
    have h₃ : 0 < M q k := Real.exp_pos _
    unfold twist
    positivity
  · have hM : 0 < M q k := Real.exp_pos _
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have e : (M q k^(1/100:ℝ))^3 = M q k^(-(47/100:ℝ))*√(M q k) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hM.le,Real.sqrt_eq_rpow,← Real.rpow_add hM]
      norm_num
    have hs : 0 < √(M q k) := Real.sqrt_pos.mpr hM
    have le : √(M q k) ≤ Ω q k := Real.sqrt_le_sqrt (by linarith only [hM])
    rw [e,span,mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [mul_one_div,div_le_one (by have := Ω_pos q k; positivity)]
    linarith only [hs,le]

namespace Realization

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "M₀" => M (Real.log (p₀*u))

variable (h : Realization a Hv f t c)
variable {V₀ V₁ α₀ β V α : ℝ} {o : (h.seq 0).labels.Index} {v x ξ : Vec3} {k : ℕ}

theorem daughter (w : (h.seq (k+1)).labels.Index) {τ : ℝ} (hτ : τ ∈ lastWindow q₀ k) :
    1/2 ≤ ‖(h.seq (k+1)).stage.k w τ‖ ∧
      M₀ (k+1)/10 ≤ ‖(h.seq (k+1)).stage.a w τ‖*‖(h.seq (k+1)).stage.k w τ‖ ∧
      ‖normalize ((h.seq (k+1)).stage.k w τ) -
        normalize ((h.seq (k+1)).stage.k w (s q₀ (k+1)))‖ ≤ twist q₀ k := by
  have hq := h.log_large
  obtain ⟨m,pass,-⟩ := (h.play.2 k).ancestry w
  have sync := (h.seq k).stage.synced m
  have hE : s q₀ (k+1) ∈ lastWindow q₀ k :=
    ⟨by have := span_pos q₀ k; unfold span at this; linarith only [this],le_rfl⟩
  have last := ((h.seq (k+1)).stage.node w).terminal
  have hR : 0 < M₀ (k+1) := Real.exp_pos _
  obtain ⟨b₁,b₂,b₃⟩ := pass.before sync last hR hτ
  obtain ⟨-,-,c₃⟩ := pass.before sync last hR hE
  have mem (r : ℝ) (hr : r ∈ lastWindow q₀ k) : r ∈ Icc (s q₀ (k-1)) (T q₀ k) :=
    ⟨(clock_mono hq (by omega)).trans (lastWindow_start hq hr),(lastWindow_time hq k hr).2⟩
  have len : |τ-s q₀ (k+1)| ≤ span q₀ k := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hτ.2)]
    have := hτ.1
    unfold span
    linarith only [this]
  have turn : ‖normalize ((h.seq k).stage.k m τ) - normalize ((h.seq k).stage.k m (s q₀ (k+1)))‖ ≤
      2*((M₀ k^(1/100:ℝ))^3*span q₀ k) := by
    have pos := (h.seq k).stage.covector_pos m (mem _ hE)
    have change := ((h.seq k).stage.covector_change m (mem _ hτ) (mem _ hE)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left len
        (pow_nonneg (zero_le_one.trans (h.seq k).stage.input.one) 3)) pos.le)
    exact normalize_near pos change
  have tri : normalize ((h.seq (k+1)).stage.k w τ) -
        normalize ((h.seq (k+1)).stage.k w (s q₀ (k+1))) =
      (normalize ((h.seq (k+1)).stage.k w τ) - normalize ((h.seq k).stage.k m τ)) +
      (normalize ((h.seq k).stage.k m τ) - normalize ((h.seq k).stage.k m (s q₀ (k+1)))) -
      (normalize ((h.seq (k+1)).stage.k w (s q₀ (k+1))) -
        normalize ((h.seq k).stage.k m (s q₀ (k+1)))) := by abel
  refine ⟨b₁,b₂,?_⟩
  rw [tri]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  unfold twist
  linarith only [b₃,c₃,turn]

theorem daughter_angle (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ) (small : 2*twist q₀ k ≤ α₀)
    {w : (h.seq (k+1)).labels.Index} (hw : w ∈ h.kept o (k+1)) {r : ℝ}
    (hr : r ∈ lastWindow q₀ k) :
    3/2*α ≤ |⟪ξ,normalize (h.covector k β (k+1) w r)⟫_ℝ| := by
  have main := x'.normal (k+1) w (h.kept_root (k+1) w hw) (s q₀ (k+1))
    (left_mem_Icc.mpr (times h.log_large (k+1)).2.2.le)
  have near := (h.daughter w (slowed_mem x'.frame hr)).2.2
  have e : ⟪ξ,normalize ((h.seq (k+1)).stage.k w (s q₀ (k+1)))⟫_ℝ =
      ⟪ξ,normalize (h.covector k β (k+1) w r)⟫_ℝ -
      ⟪ξ,normalize (h.covector k β (k+1) w r) -
        normalize ((h.seq (k+1)).stage.k w (s q₀ (k+1)))⟫_ℝ := by
    rw [← inner_sub_right,sub_sub_cancel]
  rw [e] at main
  have err := (abs_real_inner_le_norm ξ (normalize (h.covector k β (k+1) w r) -
    normalize ((h.seq (k+1)).stage.k w (s q₀ (k+1))))).trans_eq (by rw [x'.unit,one_mul])
  have total := main.trans (abs_sub _ _)
  have near' := err.trans near
  linarith only [total,near',small,x'.wide]

end Realization
end
end FractalPaper.Bands
