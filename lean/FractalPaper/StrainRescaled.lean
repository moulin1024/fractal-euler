import FractalPaper.StrainSchedule
import FractalPaper.StrainProfile
import FractalPaper.PickRich

/-! The rescaled stretching of the constructed solutions has the universal
limit profile, with the exact size of its distance. -/

open Set Filter MeasureTheory TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Strain Parameters
variable {p₀ n : ℕ} {u Hv t l : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)

namespace Realization
variable (h : Realization a Hv f t c) (clock : Clock p₀ u t) (hl : 0 < l)

/-- The minimal width before division by the logarithmic growth. -/
def breadthOf (j : ℕ) := (h.schedule hl).width j*gain q₀ j

/-- The rescaled normalized stretching of one generation. -/
def rescaledOf (j : ℕ) := (h.schedule hl).rescaled (h.body l) j

theorem pitch_width (j : ℕ) : pitch q₀ j (h.breadthOf hl j) = (h.schedule hl).width j := by
  have hH : 0 < gain q₀ j := by linarith only [gain_large (h.large j) j]
  exact mul_div_cancel_right₀ _ hH.ne'

theorem rescaled_inside {j : ℕ} {ξ : ℝ} (hξ : ξ ∈ Ioo 0 (horizon q₀ j (h.breadthOf hl j))) :
    h.rescaledOf hl j ξ = pitch q₀ j (h.breadthOf hl j)/gain q₀ j*
      (l*Strain.rate (h.body l) (l*(s q₀ j + pitch q₀ j (h.breadthOf hl j)*ξ))) := by
  have hξ' : ξ ∈ Ioo 0 ((s q₀ (j+1) - s q₀ j)/(h.schedule hl).width j) := by
    rwa [horizon,pitch_width] at hξ
  rw [pitch_width]
  unfold rescaledOf FractalPaper.Schedule.rescaled
  refine (ite_eq_left hξ').trans ?_
  change l*(h.schedule hl).width j/gain q₀ j*(stretching (h.body l) (l*(s q₀ j +
    (h.schedule hl).width j*ξ))/vorticityScale (h.body l) (l*(s q₀ j +
    (h.schedule hl).width j*ξ))) = _
  unfold Strain.rate
  ring

theorem rescaled_outside {j : ℕ} {ξ : ℝ} (hξ : ξ ∉ Ioo 0 (horizon q₀ j (h.breadthOf hl j))) :
    h.rescaledOf hl j ξ = 0 := by
  have hξ' : ξ ∉ Ioo 0 ((s q₀ (j+1) - s q₀ j)/(h.schedule hl).width j) := by
    rwa [horizon,pitch_width] at hξ
  exact ite_eq_right hξ'

include clock hl in
/-- After the crossover the rate is at least the model rate up to small
relative errors. -/
theorem rate_reverse {j : ℕ} (L : h.Lineage j) {μ x : ℝ} (m : Least q₀ j L.b L.κ μ)
    (small : Real.exp 1*l ≤ M q₀ j) (hx : x ∈ Icc (Strain.start q₀ j) (lag q₀ j))
    (hZ : 12 ≤ model q₀ j μ x) :
    (1-2000*root q₀ j-5/model q₀ j μ x)*modelRate μ x - 7*noise q₀ j ≤
      l*Strain.rate (h.body l) (l*(s q₀ j + x)) := by
  have S := L.slab clock
  have hx' : x ∈ Icc 0 (lag q₀ j) := Slab.tail_mem hx
  rw [h.body_rate hl (Lineage.slab_open (h := h) clock hx')]
  let w := h.vortex (s q₀ j + x)
  let Z := model q₀ j μ x
  let A := modelRate μ x
  have hM : 0 < M q₀ j := Real.exp_pos _
  have hZ₀ : 0 < Z := Real.exp_pos _
  have hA : 0 < A := modelRate_pos (S.least_range m).2.2 ((start_pos q₀ j).trans_le hx.1)
  have hn := (noise_bounds S.large j).1
  have hr := root_pos q₀ j
  have hr' := root_small S.large j
  have str := S.strength m hx
  change (1-Strain.eta q₀ j)*(M q₀ j*Z) ≤ w + 3*M q₀ j at str
  have big : M q₀ j*Z*(3/5) ≤ w := by
    have h₁ := mul_le_mul_of_nonneg_right (eta_small S.large j).2.1 (mul_pos hM hZ₀).le
    have h₂ := mul_le_mul_of_nonneg_left (show 12 ≤ Z from hZ) hM.le
    linarith only [str,h₁,h₂,hM]
  have hw : 2*M q₀ j < w := by
    have := mul_le_mul_of_nonneg_left (show 12 ≤ Z from hZ) hM.le
    linarith only [big,this,hM]
  have rev := S.reverse m hx hw
  change (w-2*M q₀ j)*((1-2000*root q₀ j)*A) - 7*noise q₀ j*w ≤ h.tension (s q₀ j + x) at rev
  have hw₀ : 0 < w := by linarith only [hw,hM]
  have he : 0 < Real.exp 1*l := by positivity
  change _ ≤ h.tension (s q₀ j + x)/(w + Real.exp 1*l)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ rev
  let α := 1-2000*root q₀ j
  have hα : 0 < α := by unfold α; linarith only [hr']
  have hα' : α ≤ 1 := by unfold α; linarith only [hr]
  have five : 3*M q₀ j ≤ 5/Z*w := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hZ₀]
    linarith only [big]
  change ((α-5/Z)*A-7*noise q₀ j)*(w+Real.exp 1*l) ≤ (w-2*M q₀ j)*(α*A)-_
  have k₁ : (α-5/Z)*(w+Real.exp 1*l) ≤ (w-2*M q₀ j)*α := by
    have g₁ := mul_le_mul_of_nonneg_left small hα.le
    have g₂ := mul_le_mul_of_nonneg_right hα' hM.le
    have g₃ : 0 ≤ 5/Z*(Real.exp 1*l) := by positivity
    linarith only [five,g₁,g₂,g₃]
  have k₂ := mul_le_mul_of_nonneg_right k₁ hA.le
  have k₃ : 0 ≤ noise q₀ j*(Real.exp 1*l) := by positivity
  linarith only [k₂,k₃]

include clock in
/-- Every generation has the required shape in rescaled time. -/
theorem shape_of (near : |Real.log l| ≤ sigma q₀ 0/8) (j : ℕ) :
    Shape q₀ j (h.breadthOf hl j) (h.rescaledOf hl j) := by
  obtain ⟨L⟩ := h.lineage j
  have m : Least q₀ j L.b L.κ (h.breadthOf hl j) := h.schedule_least clock hl L
  have S := L.slab clock
  obtain ⟨lo,hi,hμ⟩ := S.least_range m
  have hH : 0 < gain q₀ j := by linarith only [gain_large (h.large j) j]
  have hp : 0 < pitch q₀ j (h.breadthOf hl j) := div_pos hμ hH
  have hΔ := lag_pos S.large j
  have ph : pitch q₀ j (h.breadthOf hl j)*horizon q₀ j (h.breadthOf hl j) = lag q₀ j :=
    mul_div_cancel₀ _ hp.ne'
  have hh : 0 < horizon q₀ j (h.breadthOf hl j) := div_pos hΔ hp
  have mem {ξ : ℝ} (hξ : ξ ∈ Ioo 0 (horizon q₀ j (h.breadthOf hl j))) :
      pitch q₀ j (h.breadthOf hl j)*ξ ∈ Ioo 0 (lag q₀ j) := by
    refine ⟨mul_pos hp hξ.1,?_⟩
    rw [← ph]
    exact mul_lt_mul_of_pos_left hξ.2 hp
  have small : Real.exp 1*l ≤ M q₀ j := by
    obtain ⟨big,le⟩ := h.sigma_first j
    rw [← Real.exp_log hl,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith only [(le_abs_self _).trans near,big,le]
  let g (x : ℝ) := l*Strain.rate (h.body l) (l*(s q₀ j + x))
  have cg : ContinuousOn g (Icc 0 (lag q₀ j)) := h.rate_shift_continuous clock hl j
  have ig : IntervalIntegrable (fun ξ => g (pitch q₀ j (h.breadthOf hl j)*ξ)) volume 0
      (horizon q₀ j (h.breadthOf hl j)) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hh.le (cg.comp (by fun_prop) fun ξ hξ => ?_)
    refine ⟨mul_nonneg hp.le hξ.1,?_⟩
    rw [← ph]
    exact mul_le_mul_of_nonneg_left hξ.2 hp.le
  have ex : h.rescaledOf hl j = (Ioo 0 (horizon q₀ j (h.breadthOf hl j))).indicator
      (fun ξ => pitch q₀ j (h.breadthOf hl j)/gain q₀ j*g (pitch q₀ j (h.breadthOf hl j)*ξ)) := by
    funext ξ
    by_cases hξ : ξ ∈ Ioo 0 (horizon q₀ j (h.breadthOf hl j))
    · rw [indicator_of_mem hξ,h.rescaled_inside hl hξ]
    · rw [indicator_of_notMem hξ,h.rescaled_outside hl hξ]
  refine ⟨S.large,lo,hi,fun ξ hξ => h.rescaled_outside hl hξ,fun ξ => ?_,fun ξ hξ => ?_,
    fun ξ hξ hZ => ?_,?_,?_⟩
  · rw [ex]
    exact indicator_nonneg (fun ξ _ => mul_nonneg (div_pos hp hH).le
      (mul_nonneg hl.le (rate_nonneg _ _))) ξ
  · rw [h.rescaled_inside hl hξ]
    exact mul_le_mul_of_nonneg_left (h.rate_bound clock hl L m (Ioo_subset_Ioc_self (mem hξ)))
      (div_pos hp hH).le
  · have hξ' : ξ ∈ Ioo 0 (horizon q₀ j (h.breadthOf hl j)) := ⟨one_pos.trans hξ.1,hξ.2⟩
    have late : Strain.start q₀ j ≤ pitch q₀ j (h.breadthOf hl j)*ξ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hξ.1.le hp.le)
      rw [mul_one,pitch,le_div_iff₀ hH,Strain.start]
      have r₁ := root_decay S.large j
      have r₂ : Real.exp (-(j:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr j.cast_nonneg)
      have r₃ : gain q₀ j*root q₀ j ≤ 1/100 := by linarith only [r₁,r₂]
      have := mul_le_mul_of_nonneg_right r₃ (tick_pos q₀ j).le
      linarith only [this,lo,tick_pos q₀ j]
    have key := mul_le_mul_of_nonneg_left (h.rate_reverse clock hl L m small
      ⟨late,(mem hξ').2.le⟩ hZ) (div_pos hp hH).le
    rw [h.rescaled_inside hl hξ']
    have e := Stretching.rate_scale hμ hH hξ'.1
    change pitch q₀ j (h.breadthOf hl j)/gain q₀ j*modelRate (h.breadthOf hl j)
      (pitch q₀ j (h.breadthOf hl j)*ξ) = shape q₀ j ξ at e
    rw [← e]
    linarith only [key]
  · rw [ex,integrable_indicator_iff measurableSet_Ioo]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hh.le).mp ig).const_mul _
  · rw [ex,integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hh.le,intervalIntegral.integral_const_mul,
      div_mul_eq_mul_div,intervalIntegral.mul_integral_comp_mul_left (f := g),mul_zero,ph,
      ← change_time]
    have τ₀ : 0 ≤ s q₀ j := (times S.large j).1.trans (times S.large j).2.1
    have τ₁ : s q₀ j ≤ s q₀ (j+1) := by
      unfold lag at hΔ
      linarith only [hΔ]
    have step := height_step (h.body_euler hl) (mul_nonneg hl.le τ₀)
      (mul_le_mul_of_nonneg_left τ₁ hl.le)
      (mul_lt_mul_of_pos_left (clock.bracket (j+1)).1 hl)
    have h₂ := (h.heights clock hl near j).2
    have h₃ := ((h.heights clock hl near (j+1)).1 0 ⟨le_rfl,(lag_pos S.large (j+1)).le⟩).1
    rw [add_zero] at h₃
    rw [le_div_iff₀ hH,sub_mul,div_mul_cancel₀ _ hH.ne',one_mul]
    unfold gain
    linarith only [step,h₂,h₃]

end Realization
end
end FractalPaper.Bands
