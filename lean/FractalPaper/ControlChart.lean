import FractalPaper.ControlPackets
import FractalPaper.Chart

/-! Launching the transverse solves from the paper data. Simultaneous
normalization of the space and angle periods preserves the covector.
The Fourier index and the parameter L stay unchanged. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open Branch Period MeasureTheory

variable {ι : Type*} {o : ι → Vec3} {τ h c M : ℝ} {κ a : ι → ℝ → Vec3}

def centers (c : ℝ) (o : ι → Vec3) (j : ι) := c⁻¹ • o j
def chartFlow (c : ℝ) (X : ℝ → Velocity) (s : ℝ) := unit c (X s)
def radius (c L K : ℝ) := c⁻¹ * (L*K^32)⁻¹

/-- Keep the actual Fourier cutoff when passing to the unit chart. -/
theorem chart_background (bg : Input c T L K H U X) (hc : 1 ≤ c) :
    Background T L K H (unit c U) (chartFlow c X) := by
  refine { bg.to_unit hc with freq := bg.freq, band := ?_ }
  intro t ht n hn
  simp only [unit,map_smul,smul_comm (fourierMode (-n) _ : ℂ) c⁻¹]
  rw [integral_smul,bg.band t ht n hn,smul_zero]

theorem Waves.chart (w : Waves U X o τ T K κ a) (hc : 0 < c) :
    Waves (unit c U) (chartFlow c X) (centers c o) τ T K κ a := by
  refine ⟨?_,?_,w.orthogonal,w.lower,w.upper,w.pos,w.ratio⟩
  · intro j t ht
    rw [unit_deriv hc,chartFlow,centers,unit,smul_inv_smul₀ hc.ne',smul_inv_smul₀ hc.ne']
    exact w.covector j t ht
  · intro j t ht
    rw [unit_deriv hc,chartFlow,centers,unit,smul_inv_smul₀ hc.ne',smul_inv_smul₀ hc.ne']
    exact w.wave j t ht

theorem chart_pull (hc : 0 < c) :
    pull (chartFlow c X) (centers c o) τ κ = pull X o τ κ := by
  funext j
  simp only [pull,F,chartFlow,unit_deriv hc,centers,smul_inv_smul₀ hc.ne']

theorem chart_sep (hc : 0 < c)
    (sep : ∀ i j, i ≠ j → ∀ n, 12*(L*K^32)⁻¹ ≤ ‖o i - o j + c • latticeVector n‖) :
    ∀ i j, i ≠ j → ∀ n, 12*radius c L K ≤ ‖centers c o i - centers c o j + latticeVector n‖ := by
  intro i j hij n
  have he := mul_le_mul_of_nonneg_left (sep i j hij n) (inv_nonneg.mpr hc.le)
  rw [← Real.norm_of_nonneg (inv_nonneg.mpr hc.le),← norm_smul,smul_add,smul_sub,
    inv_smul_smul₀ hc.ne',Real.norm_of_nonneg (inv_nonneg.mpr hc.le),mul_left_comm] at he
  exact he

def floorK := max 16 Distance.threshold

theorem radius_bounds (hc : c ∈ Icc (1:ℝ) 8) (hl : 1 ≤ L) (hk : floorK ≤ K) :
    0 < radius c L K ∧ radius c L K ≤ 1/16 ∧
    (radius c L K)⁻¹ ≤ 8*(L*K^32) ∧ radius c L K ≤ (L*K^32)⁻¹ := by
  have hc' := zero_lt_one.trans_le hc.1
  have hl' := zero_lt_one.trans_le hl
  have h₀ : 16 ≤ K := (le_max_left _ _).trans hk
  have hk' : 1 ≤ K := by linarith
  have hn := zero_lt_one.trans_le hk'
  have hu : radius c L K ≤ (L*K^32)⁻¹ :=
    mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hc.1)
  refine ⟨by unfold radius; positivity,hu.trans ?_,?_,hu⟩
  · rw [one_div,inv_le_inv₀ (by positivity) (by norm_num)]
    exact h₀.trans ((le_self_pow₀ hk' (by norm_num : (32:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hl))
  · rw [radius,mul_inv,inv_inv,inv_inv]
    exact mul_le_mul_of_nonneg_right hc.2 (by positivity)

theorem peak_bound (hm : 2 ≤ M) : 4*M ≤ M^10 := by
  have hm' : 1 ≤ M := by linarith
  have h₄ : 4 ≤ M^2 := by nlinarith
  calc
    _ ≤ M^2*M := mul_le_mul_of_nonneg_right h₄ (by linarith)
    _ = M^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hm' (by decide)

end
end FractalPaper.Control
