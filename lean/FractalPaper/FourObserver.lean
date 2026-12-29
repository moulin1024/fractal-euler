import FractalPaper.Roots

/-! A selected root controls a whole cone of covectors and a ball of
velocities. Both tolerances are uniform over constant observers. -/
open TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Four
open Roots

/-- All scales and all majorants of the seed size work at this same root. -/
structure Observed (μ : ℝ) (ν w c : Vec3) : Prop where
  unit : ‖axis w c‖ = 1
  lower : ∀ l : ℝ, 0 < l → l*μ ≤ speed l w c
  upper : ∀ {B : ℝ}, 1 + ‖w‖ ≤ B → ∀ l : ℝ, 0 < l → speed l w c ≤ l*B
  aperture_lower : ∀ {B : ℝ}, 1 + ‖w‖ ≤ B → μ/(4*B) ≤ aperture w c ν
  product : ∀ l : ℝ, 0 < l → l*μ/4 ≤ aperture w c ν * speed l w c
  direction : ∀ {B : ℝ}, 1 + ‖w‖ ≤ B → ∀ k : Vec3, ‖k-ν‖ ≤ μ/(4*B) →
    2*aperture w c ν ≤ |⟪axis w c,k⟫_ℝ|
  drift : ∀ l : ℝ, 0 < l → ∀ y : Vec3, ‖y-l • w‖ ≤ l*μ/8 →
    ‖(1+‖c‖)⁻¹ • (y + l • c) - speed l w c • axis w c‖ ≤ aperture w c ν * speed l w c / 2

theorem observed_of_projection {ν w c : Vec3} {μ : ℝ} (hμ : 0 < μ) (hn : ‖ν‖ = 1)
    (h : μ*(1+‖c‖) ≤ |⟪ν,w+c⟫_ℝ|) : Observed μ ν w c := by
  have hd : 0 < 1+‖c‖ := by positivity
  have lo : μ*(1+‖c‖) ≤ ‖w+c‖ := by
    simpa only [hn,one_mul] using h.trans (abs_real_inner_le_norm _ _)
  have hw := (mul_pos hμ hd).trans_le lo
  have hi {B : ℝ} (hb : 1 + ‖w‖ ≤ B) : ‖w+c‖ ≤ B*(1+‖c‖) := by
    refine (norm_add_le _ _).trans ?_
    have hb' : 1 ≤ B := by linarith only [hb,norm_nonneg w]
    linarith only [hb,le_mul_of_one_le_left (norm_nonneg c) hb']
  have proj : μ*(1+‖c‖) ≤ 4*aperture w c ν * ‖w+c‖ := by
    rw [aperture,axis,real_inner_smul_left,real_inner_comm ν,abs_mul,abs_of_pos (inv_pos.mpr hw)]
    exact h.trans_eq (by field_simp)
  have ap {B : ℝ} (hb : 1 + ‖w‖ ≤ B) : μ/(4*B) ≤ aperture w c ν := by
    have hB := lt_of_lt_of_le (by positivity) hb
    have hp : 0 ≤ aperture w c ν := by unfold aperture; positivity
    rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith only [proj,mul_le_mul_of_nonneg_left (hi hb) hp]
  have prod (l : ℝ) (hl : 0 < l) : l*μ/4 ≤ aperture w c ν * speed l w c := by
    rw [speed,← mul_div_assoc,le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left proj hl.le]
  refine ⟨?_,?_,?_,fun hb => ap hb,prod,fun hb k hk => stable_direction hw (hk.trans (ap hb)),?_⟩
  · rw [axis,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le),inv_mul_cancel₀ hw.ne']
  · intro l hl
    rw [speed,le_div_iff₀ hd,mul_assoc]
    exact mul_le_mul_of_nonneg_left lo hl.le
  · intro B hb l hl
    rw [speed,div_le_iff₀ hd,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi hb) hl.le
  · intro l hl y hy
    have e : ‖l⁻¹ • y - w‖ ≤ μ/8 := by
      have eq : l⁻¹ • y - w = l⁻¹ • (y - l • w) := by
        rw [smul_sub,inv_smul_smul₀ hl.ne']
      rw [eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.le),inv_mul_le_iff₀ hl]
      exact hy.trans_eq (by ring)
    exact (drift_bound hl hw e).trans (by linarith only [prod l hl])

variable {ν w : Fin 4 → Vec3} {μ : ℝ} (hμ : 0 < μ) (hn : ∀ i, ‖ν i‖ = 1)
    (h : ∀ c : Vec3, ∃ i, μ*(1+‖c‖) ≤ |⟪ν i,w i+c⟫_ℝ|)
include hμ hn h

theorem observer_root (c : Vec3) : ∃ i, Observed μ (ν i) (w i) c := by
  obtain ⟨i,hi⟩ := h c
  exact ⟨i,observed_of_projection hμ (hn i) hi⟩

end FractalPaper.Four
