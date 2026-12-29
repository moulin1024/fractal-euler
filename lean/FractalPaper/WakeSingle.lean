import FractalPaper.WakeStep

/-! The first counted generation at dimension two. The window is so short
that the observer meets at most one plane, and crosses it once. -/

open Set MeasureTheory TorusEuler InnerProductSpace
open scoped Real InnerProductSpace

namespace FractalPaper.Bands.Realization
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "M₀" => M (Real.log (p₀*u))
local notation "R" => ρ p₀ u W

variable (h : Realization a Hv f t c) (clock : Clock p₀ u t)
variable {V₀ V₁ α₀ β V α : ℝ} {o : (h.seq 0).labels.Index} {v x ξ : Vec3} {k i : ℕ}

theorem lastWindow_dist {q r r' : ℝ} (hr : r ∈ lastWindow q k) (hr' : r' ∈ lastWindow q k) :
    |r-r'| ≤ span q k := by
  have h₁ := hr.1
  have h₂ := hr'.1
  change _ - span q k ≤ _ at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [hr.2,h₂],by linarith only [hr'.2,h₁]⟩

include clock in
theorem first_step (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ)
    (big : Ready p₀ u W V₁ α₀ i) (big' : Ready p₀ u W V₁ α₀ (i+1)) (hi : i ≤ k)
    (up : M₀ i ≤ M₀ (i+1)) (rest : 512*(h.G i).m*(M₀ (i+1)*span q₀ k) ≤ R i) :
    volume (h.visits k v β x o (i+1) (R (i+1)/4)) ≤
      ENNReal.ofReal (2*M₀ i*R (i+1)/(α₀*V₀)) := by
  rcases (h.visits k v β x o (i+1) (R (i+1)/4)).eq_empty_or_nonempty with e | ⟨r₀,hB⟩
  · rw [e,measure_empty]
    exact bot_le
  have hβ := x'.frame
  have hα := x'.opening
  have hV := x'.positive
  have hρ := radius_pos p₀ u W i
  have hρ' := radius_pos p₀ u W (i+1)
  have hM : 0 < M₀ i := Real.exp_pos _
  have hM' : 0 < M₀ (i+1) := Real.exp_pos _
  have hm : (1:ℝ) ≤ (h.G i).m := by exact_mod_cast (h.G i).hm
  have hL := span_pos q₀ k
  have move : 512*(M₀ (i+1)*span q₀ k) ≤ R i := by
    refine le_trans ?_ rest
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) hm
  have dist (y : ℝ) (hy : y ∈ lastWindow q₀ k) : 512*(M₀ i*|y-r₀|) ≤ R i := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) move
    exact mul_le_mul up (lastWindow_dist hy hB.1) (abs_nonneg _) (hM.le.trans up)
  obtain ⟨w,hw,n,-,near,one⟩ := h.cluster hβ subset_rfl hB.1 (fun y hy =>
    (h.spot_move hβ x'.slow x'.one big.swift hy hB.1).trans (by linarith only [dist y hy,hρ])) hB
  obtain ⟨e,d,he,cov,d₁,d₂,d₃,plane⟩ := h.normal_frame i w
  obtain ⟨A,hA,speed⟩ := h.rate clock x' big (by omega) subset_rfl hB.1 (fun y hy => by
    linarith only [dist y hy,hρ,a.radius_small i]) hw cov
    (fun y hy => (near y hy).trans (by linarith only [hρ]))
    (fun y hy => h.kept_angle x' hi hw hy)
  have pA : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hd : 0 < d := by linarith only [d₃,hρ']
  let b := (h.seq i).labels.z w + (2*π) • latticeVector n
  let ψ := fun r => ⟪e,h.spot k v β x (i+1) r - b⟫_ℝ
  have close (y : ℝ) (hy : y ∈ h.visits k v β x o (i+1) (R (i+1)/4)) :
      ∃ p : ℤ, |ψ y - p*d| ≤ R (i+1)/4 := by
    obtain ⟨l,hl⟩ := one y hy.1 hy
    obtain ⟨p,hp⟩ := plane l
    refine ⟨p,?_⟩
    rw [← hp,← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he,one_mul]
    exact hl
  have slow (y y' : ℝ) (hy : y ∈ lastWindow q₀ k) (hy' : y' ∈ lastWindow q₀ k) :
      |ψ y - ψ y'| ≤ d/8 := by
    simp only [ψ]
    rw [← inner_sub_right,sub_sub_sub_cancel_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he,one_mul]
    refine (h.spot_move hβ x'.slow x'.one big'.swift hy hy').trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (lastWindow_dist hy hy') hM'.le
    have h₂ : (h.G i).m*(512*(M₀ (i+1)*span q₀ k)) ≤ (h.G i).m*(64*d) := by
      linarith only [rest,d₁]
    have h₃ := le_of_mul_le_mul_left h₂ (zero_lt_one.trans_le hm)
    linarith only [h₁,h₃]
  refine (Wake.single_plane (ψ := ψ) (w := R (i+1)/2) pA
    (fun y hy => h.normal_deriv hβ e _ subset_rfl hy) (fun y hy => (speed y hy).1)
    (fun y hy => hy.1) (fun y hy y' hy' => ?_)).trans (ENNReal.ofReal_le_ofReal ?_)
  · obtain ⟨p,hp⟩ := close y hy
    obtain ⟨p',hp'⟩ := close y' hy'
    have s := slow y y' hy.1 hy'.1
    have same : p = p' := by
      by_contra ne
      have h₁ : (1:ℝ) ≤ |(p:ℝ)-p'| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
      have h₂ : |((p:ℝ)-p')*d| ≤ R (i+1)/4 + d/8 + R (i+1)/4 := by
        rw [show ((p:ℝ)-p')*d = -(ψ y-p*d) + (ψ y - ψ y') + (ψ y'-p'*d) by ring]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_neg]
        linarith only [hp,hp',s]
      rw [abs_mul,abs_of_pos hd] at h₂
      linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hd.le,d₃,hd]
    subst same
    rw [show ψ y - ψ y' = (ψ y-p*d) - (ψ y'-p*d) by ring]
    exact (abs_sub _ _).trans (by linarith only [hp,hp'])
  · rw [div_le_div_iff₀ pA (by positivity)]
    have h₁ : α₀*V₀ ≤ 4*M₀ i*A := by rwa [div_le_iff₀' (by positivity)] at hA
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ R (i+1)/2)]

end
end FractalPaper.Bands.Realization
