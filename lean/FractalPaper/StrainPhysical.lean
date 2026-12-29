import FractalPaper.StrainRealize
import FractalPaper.StrainHeight
import FractalPaper.StrainExact

/-! All generations of a constructed solution in physical time. Their
excesses are uniformly bounded, which gives the exact stretching law. -/

open Set Filter MeasureTheory TorusEuler
open scoped Real InnerProductSpace Topology ContDiff

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Metric Handover Strain Parameters
variable {p₀ : ℕ} {u Hv t l : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)

/-- A size in both units. The factor l is at most a small power of M. -/
theorem height_bounds {A σ w : ℝ} (hl : 0 < l) (small : Real.log l ≤ σ) (hA : 1 ≤ A)
    (low : Real.exp σ/2 ≤ w) (up : w ≤ A*Real.exp σ) :
    σ - Real.log l - 1 ≤ Real.log (Real.exp 1 + l⁻¹*w) ∧
      Real.log (Real.exp 1 + l⁻¹*w) ≤ σ - Real.log l + Real.log (A+3) := by
  have hσ := Real.exp_pos σ
  have hw : 0 < w := by linarith only [hσ,low]
  have hi := inv_pos.mpr hl
  have he := Real.exp_pos (1:ℝ)
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity),Real.exp_sub,Real.exp_sub,Real.exp_log hl]
    have h₁ : Real.exp σ/l/Real.exp 1 ≤ l⁻¹*(Real.exp σ/2) := by
      rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
      have : (Real.exp 1)⁻¹ ≤ 2⁻¹ := inv_anti₀ zero_lt_two (by
        linarith only [Real.add_one_le_exp (1:ℝ)])
      have := mul_le_mul_of_nonneg_left this (mul_pos hσ hi).le
      linarith only [this]
    linarith only [h₁,mul_le_mul_of_nonneg_left low hi.le,he]
  · have h₁ : 1 ≤ l⁻¹*Real.exp σ := by
      rw [inv_mul_eq_div,le_div_iff₀ hl,one_mul]
      exact (Real.log_le_iff_le_exp hl).mp small
    have h₂ : Real.exp 1 + l⁻¹*w ≤ (A+3)*(l⁻¹*Real.exp σ) := by
      have := Real.exp_one_lt_d9
      linarith only [this,h₁,mul_le_mul_of_nonneg_left up hi.le]
    refine (Real.log_le_log (by positivity) h₂).trans_eq ?_
    rw [Real.log_mul (by linarith only [hA]) (by positivity),Real.log_mul hi.ne' hσ.ne',
      Real.log_inv,Real.log_exp]
    ring

theorem exists_least (h : Realization a Hv f t c) {j : ℕ} (L : h.Lineage j) :
    ∃ μ, Least q₀ j L.b L.κ μ := by
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image (Finset.univ : Finset (h.seq (j+1)).labels.Index)
    (fun v => breadth q₀ j (L.b v) (L.κ v)) Finset.univ_nonempty
  exact ⟨_,fun w => hv w (Finset.mem_univ w),v,rfl⟩

namespace Realization
variable (h : Realization a Hv f t c) (clock : Clock p₀ u t) (hl : 0 < l)

/-- The solution in physical units. -/
def body (l : ℝ) : Velocity := physicalVelocity l h.velocity

include hl in
theorem body_euler : IsEulerSolution (l*t) (h.body l) (physicalPressure l h.P) :=
  (h.evolution.physical hl).euler

include hl in
theorem body_height {s : ℝ} (hs : s ∈ Ico 0 t) :
    height (h.body l) (l*s) = Real.log (Real.exp 1 + l⁻¹*h.vortex s) :=
  congrArg Real.log (physical_scale h.evolution.euler hl hs (h.body_euler hl))

include hl in
theorem body_rate {s : ℝ} (hs : s ∈ Ico 0 t) :
    l*rate (h.body l) (l*s) = h.tension s/(h.vortex s + Real.exp 1*l) :=
  physical_rate h.evolution.euler hl hs (h.body_euler hl)

include clock

include hl in
/-- The pointwise bound of the normalized stretching in one generation. -/
theorem rate_bound {j : ℕ} (L : h.Lineage j) {μ x : ℝ} (m : Least q₀ j L.b L.κ μ)
    (hx : x ∈ Ioc 0 (lag q₀ j)) :
    l*rate (h.body l) (l*(s q₀ j + x)) ≤ cut q₀ j μ x + Strain.excess q₀ j μ x := by
  have S := L.slab clock
  have hx' := Ioc_subset_Icc_self hx
  have hW : 0 < h.vortex (s q₀ j + x) :=
    (half_pos (Real.exp_pos _)).trans_le (S.floor x hx')
  rw [h.body_rate hl (Lineage.slab_open (h := h) clock hx'),div_le_iff₀ (by positivity)]
  have hμ := (S.least_range m).2.2
  have b : 0 ≤ cut q₀ j μ x + Strain.excess q₀ j μ x := by
    refine add_nonneg ?_ (excess_nonneg S.large hμ hx.1)
    unfold cut
    split
    · exact (modelRate_pos hμ hx.1).le
    · exact le_rfl
  have key := S.dominated m hx
  change h.tension _ ≤ h.vortex _*(cut q₀ j μ x + Strain.excess q₀ j μ x) at key
  have : 0 ≤ (cut q₀ j μ x + Strain.excess q₀ j μ x)*(Real.exp 1*l) := by positivity
  linarith only [key,this]

omit clock in
theorem change_time (l : ℝ) (j : ℕ) (g : ℝ → ℝ) :
    ∫ r in l*s q₀ j..l*s q₀ (j+1), g r = ∫ x in 0..lag q₀ j, l*g (l*(s q₀ j + x)) := by
  have h := intervalIntegral.mul_integral_comp_mul_add (f := g) (a := 0) (b := lag q₀ j) l
    (l*s q₀ j)
  rw [mul_zero,zero_add,show l*lag q₀ j + l*s q₀ j = l*s q₀ (j+1) by unfold lag; ring] at h
  rw [← h,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  change l*g (l*x+l*s q₀ j) = l*g (l*(s q₀ j + x))
  congr 2
  ring

include hl in
theorem rate_shift_continuous (j : ℕ) :
    ContinuousOn (fun x => l*rate (h.body l) (l*(s q₀ j + x))) (Icc 0 (lag q₀ j)) := by
  refine continuousOn_const.mul ((rate_continuous (h.body_euler hl)).comp (by fun_prop) ?_)
  intro x hx
  have := Lineage.slab_open (h := h) clock hx
  exact ⟨mul_nonneg hl.le this.1,mul_lt_mul_of_pos_left this.2 hl⟩

include hl in
theorem mass_bound (j : ℕ) :
    ∫ r in l*s q₀ j..l*s q₀ (j+1), rate (h.body l) r ≤ gain q₀ j + 1000 := by
  obtain ⟨L⟩ := h.lineage j
  obtain ⟨μ,m⟩ := exists_least h L
  have S := L.slab clock
  obtain ⟨_,hμ',hμ⟩ := S.least_range m
  have hΔ := lag_pos S.large j
  obtain ⟨i₁,m₁⟩ := cut_mass S.large hμ hμ'
  obtain ⟨i₂,m₂⟩ := excess_mass S.large hμ hμ'
  rw [change_time,intervalIntegral.integral_of_le hΔ.le]
  refine (setIntegral_mono_on ?_ (i₁.add i₂) measurableSet_Ioc
    fun x hx => h.rate_bound clock hl L m hx).trans ?_
  · exact ((h.rate_shift_continuous clock hl j).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · refine (integral_add i₁ i₂).trans_le ?_
    rw [m₁]
    linarith only [m₂]

omit clock in
include h in
theorem sigma_first (j : ℕ) : 10^18 ≤ sigma q₀ 0 ∧ sigma q₀ 0 ≤ sigma q₀ j := by
  have hq := h.large j
  refine ⟨Strain.sigma_large hq 0,?_⟩
  unfold sigma
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.zero_le j))
    (pow_nonneg (by linarith only [hq]) 3)

include hl in
theorem heights (near : |Real.log l| ≤ sigma q₀ 0/8) (j : ℕ) :
    (∀ x ∈ Icc 0 (lag q₀ j), sigma q₀ j - Real.log l - 1 ≤ height (h.body l) (l*(s q₀ j + x)) ∧
      height (h.body l) (l*(s q₀ j + x)) ≤ sigma q₀ (j+1) - Real.log l + 3) ∧
    height (h.body l) (l*s q₀ j) ≤ sigma q₀ j - Real.log l + 3 := by
  obtain ⟨L⟩ := h.lineage j
  have S := L.slab clock
  obtain ⟨big,le⟩ := h.sigma_first j
  have le' := (h.sigma_first (j+1)).2
  have hlog := (le_abs_self _).trans near
  have log₇ : Real.log (4+3) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)
    linarith only [this]
  have log₈ : Real.log (5+3) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)
    linarith only [this]
  have hΔ := lag_pos S.large j
  have zero : (0:ℝ) ∈ Icc 0 (lag q₀ j) := ⟨le_rfl,hΔ.le⟩
  have mono : Real.exp (sigma q₀ j) ≤ Real.exp (sigma q₀ (j+1)) := S.next_large
  constructor
  · intro x hx
    rw [h.body_height hl (Lineage.slab_open (h := h) clock hx)]
    have low := S.floor x hx
    have up := S.ceiling hx
    have w₀ := Real.exp_pos (sigma q₀ (j+1))
    have w₁ := Real.exp_pos (sigma q₀ j)
    constructor
    · have k := height_bounds (l := l) (σ := sigma q₀ j)
        (A := max 1 (h.vortex (s q₀ j + x)/Real.exp (sigma q₀ j))) hl
        (by linarith only [hlog,le,big]) (le_max_left _ _) low (by
          rw [← div_le_iff₀ w₁]
          exact le_max_right _ _)
      exact k.1
    · let v := max (h.vortex (s q₀ j + x)) (Real.exp (sigma q₀ (j+1))/2)
      have k := height_bounds (l := l) (σ := sigma q₀ (j+1)) (A := 4) (w := v) hl
        (by linarith only [hlog,le',big]) (by norm_num) (le_max_right _ _)
        (max_le up (by linarith only [w₀]))
      have hv : 0 < h.vortex (s q₀ j + x) := (half_pos w₁).trans_le low
      refine (Real.log_le_log (by positivity) (add_le_add_right
        (mul_le_mul_of_nonneg_left (show _ ≤ v from le_max_left _ _) (inv_pos.mpr hl).le) _)).trans ?_
      exact k.2.trans (add_le_add_right log₇ _)
  · have e : l*s q₀ j = l*(s q₀ j + 0) := by rw [add_zero]
    rw [e,h.body_height hl (Lineage.slab_open (h := h) clock zero)]
    have k := height_bounds (l := l) (σ := sigma q₀ j) (A := 5) hl
      (by linarith only [hlog,le,big]) (by norm_num) (S.floor 0 zero) S.launch
    exact k.2.trans (add_le_add_right log₈ _)

include hl in
/-- The ledger of a constructed solution, with a universal constant. -/
theorem ledger (near : |Real.log l| ≤ sigma q₀ 0/8) :
    Ledger (h.body l) (l*t) (fun j => l*s q₀ j) (sigma q₀) 1004 := by
  have step (j : ℕ) : sigma q₀ (j+1) = 400*sigma q₀ j := by unfold sigma; rw [pow_succ]; ring
  have locate (j : ℕ) (r : ℝ) (hr : r ∈ Icc (l*s q₀ j) (l*s q₀ (j+1))) :
      ∃ x ∈ Icc 0 (lag q₀ j), r = l*(s q₀ j + x) := by
    refine ⟨r/l - s q₀ j,⟨?_,?_⟩,by field_simp; ring⟩
    · rw [sub_nonneg,le_div_iff₀ hl]
      linarith only [hr.1]
    · unfold lag
      rw [sub_le_sub_iff_right,div_le_iff₀ hl]
      linarith only [hr.2]
  have hlog := abs_le.mp near
  refine ⟨⟨_,h.body_euler hl⟩,by simp [s],?_,?_,?_,step,by norm_num,?_,?_,?_,?_⟩
  · refine strictMono_nat_of_lt_succ fun j => mul_lt_mul_of_pos_left ?_ hl
    have := lag_pos (h.large j) j
    unfold lag at this
    linarith only [this]
  · exact clock.left.const_mul l
  · linarith only [(h.sigma_first 0).1]
  · linarith only [(h.sigma_first 0).1]
  · intro j r hr
    obtain ⟨x,hx,rfl⟩ := locate j r hr
    have := ((h.heights clock hl near j).1 x hx).1
    linarith only [this,hlog.2,(h.sigma_first j).1,(h.sigma_first j).2]
  · intro j r hr
    obtain ⟨x,hx,rfl⟩ := locate j r hr
    have := ((h.heights clock hl near j).1 x hx).2
    linarith only [this,hlog.1,(h.sigma_first (j+1)).1,(h.sigma_first (j+1)).2]
  · intro j
    have h₁ := h.mass_bound clock hl j
    have h₂ := (h.heights clock hl near j).2
    have zero : (0:ℝ) ∈ Icc 0 (lag q₀ (j+1)) := ⟨le_rfl,(lag_pos (h.large j) (j+1)).le⟩
    have h₃ := ((h.heights clock hl near (j+1)).1 0 zero).1
    rw [add_zero] at h₃
    unfold gain at h₁
    linarith only [h₁,h₂,h₃]

end Realization
end
end FractalPaper.Bands
