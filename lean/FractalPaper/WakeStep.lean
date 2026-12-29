import FractalPaper.WakeCluster
import FractalPaper.WakeOccupy

/-! One generation of slabs: the time spent near retained children is the
time spent near the parents, times the relative thickness of the planes. The
constant depends on the angle α₀ only. -/

open Set MeasureTheory TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped Real InnerProductSpace

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

/-- The length of the last window. -/
def span (q : ℝ) (k : ℕ) : ℝ := 1/(2*Ω q k)

theorem span_pos (q : ℝ) (k : ℕ) : 0 < span q k := by
  have := Ω_pos q k
  unfold span
  positivity

/-- Enough planes, both for the crossing time of a packet and for the window. -/
structure Many (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (m : ℕ) (δ : ℝ) (k i : ℕ) : Prop where
  planes : 8*M (Real.log (p₀*u)) i^2 ≤ δ*m
  time : ρ p₀ u W i*M (Real.log (p₀*u)) i ≤ 8*δ*m*span (Real.log (p₀*u)) k

namespace Realization

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "M₀" => M (Real.log (p₀*u))
local notation "R" => ρ p₀ u W

variable (h : Realization a Hv f t c) (clock : Clock p₀ u t)
variable {V₀ V₁ α₀ β V α : ℝ} {o : (h.seq 0).labels.Index} {v x ξ : Vec3} {k i : ℕ}

theorem kept_angle (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ) (hi : i ≤ k)
    {w : (h.seq i).labels.Index} (hw : w ∈ h.kept o i) {r : ℝ} (hr : r ∈ lastWindow q₀ k) :
    3/2*α ≤ |⟪ξ,normalize (h.covector k β i w r)⟫_ℝ| := by
  have := x'.normal i w (h.kept_root i w hw) _
    (lastWindow_sub h.log_large hi (slowed_mem x'.frame hr))
  refine le_trans ?_ this
  linarith only [x'.opening.trans_le x'.wide]

theorem normal_deriv (hβ : 1 ≤ β) (e b : Vec3) {r : ℝ} {J : Set ℝ} (sub : J ⊆ lastWindow q₀ k)
    (hr : r ∈ J) : HasDerivWithinAt (fun r => ⟪e,h.spot k v β x i r - b⟫_ℝ)
      ⟪e,h.spotRate k v β x i r⟫_ℝ J r := by
  have := (hasDerivWithinAt_const r J e).inner ℝ
    (((h.spot_deriv (x := x) (v := v) (i := i) hβ (sub hr)).mono sub).sub_const b)
  simpa only [inner_zero_left,add_zero] using this

include clock in
theorem occupation_step (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ)
    (big : Ready p₀ u W V₁ α₀ i) (hi : i ≤ k) (many : Many p₀ u W (h.G i).m (α₀*V₀) k i) :
    volume (h.visits k v β x o (i+1) (R (i+1)/4)) ≤
      ENNReal.ofReal (3072/α₀*((h.G i).m*R (i+1)/R i)) *
        volume (h.visits k v β x o i (R i/4)) := by
  have hβ := x'.frame
  have hα := x'.opening
  have hV := x'.positive
  have hρ := radius_pos p₀ u W i
  have hρ' := radius_pos p₀ u W (i+1)
  have hM : 0 < M₀ i := Real.exp_pos _
  have hm : (0:ℝ) < (h.G i).m := by exact_mod_cast (h.G i).hm
  have hL := span_pos q₀ k
  have len : s q₀ (k+1) - (s q₀ (k+1) - span q₀ k) = span q₀ k := by ring
  refine Wake.occupation_cover (a := s q₀ (k+1) - span q₀ k) (b := s q₀ (k+1))
    (ℓ := R i/(32*M₀ i)) (by linarith only [hL]) (by positivity) (fun r hr => hr.1) ?_
    (by positivity)
  rintro r r' hr hr' lt le ge ⟨r₀,hB,h₀⟩
  have sub : Icc r r' ⊆ lastWindow q₀ k := Icc_subset_Icc hr hr'
  have dist (y : ℝ) (hy : y ∈ Icc r r') : M₀ i*|y-r₀| ≤ R i/32 := by
    have h₁ : |y-r₀| ≤ r'-r := abs_sub_le_iff.mpr
      ⟨by linarith only [hy.2,h₀.1],by linarith only [hy.1,h₀.2]⟩
    refine (mul_le_mul_of_nonneg_left (h₁.trans le) hM.le).trans_eq ?_
    field_simp
  obtain ⟨w,hw,n,near,near',one⟩ := h.cluster hβ sub h₀ (fun y hy =>
    (h.spot_move hβ x'.slow x'.one big.swift (sub hy) (sub h₀)).trans (dist y hy)) hB
  obtain ⟨e,d,he,cov,d₁,d₂,d₃,plane⟩ := h.normal_frame i w
  obtain ⟨A,hA,speed⟩ := h.rate clock x' big (by omega) sub h₀ (fun y hy =>
    (dist y hy).trans (by linarith only [hρ,a.radius_small i])) hw cov
    (fun y hy => (near' y hy).trans (by linarith only [hρ]))
    (fun y hy => h.kept_angle x' hi hw (sub hy))
  have pA : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hd : 0 < d := by linarith only [d₃,hρ']
  refine ⟨fun y hy => ⟨sub hy,w,hw,n,near y hy⟩,?_⟩
  have d₂' : d ≤ R i/(32*(h.G i).m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [d₂]
  have long : d ≤ A*(r'-r) := by
    refine (d₂'.trans ?_).trans (mul_le_mul hA ge
      (le_min (by rw [len]; exact hL.le) (by positivity)) pA.le)
    rw [len]
    rcases min_cases (span q₀ k) (R i/(32*M₀ i)/2) with ⟨eq,-⟩ | ⟨eq,-⟩ <;> rw [eq]
    · rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [many.time]
    · rw [div_div,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left many.planes (by positivity : 0 ≤ 32*R i)]
  have slab := Wake.slab_time (ψ := fun r => ⟪e,h.spot k v β x (i+1) r -
      ((h.seq i).labels.z w + (2*π) • latticeVector n)⟫_ℝ) (w := R (i+1)/4) (S := 24/α₀*A) pA hd
    (by positivity) (by linarith only [d₃,hρ']) (fun y hy => h.normal_deriv hβ e _ sub hy)
    (fun y hy => (speed y hy).1) (fun y hy => (speed y hy).2) lt.le long
  refine (measure_mono ?_).trans (slab.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr lt.le))))
  · rintro y ⟨hv,hy⟩
    obtain ⟨l,hl⟩ := one y hy hv
    obtain ⟨p,hp⟩ := plane l
    refine ⟨hy,p,?_⟩
    rw [← hp,← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he,one_mul]
    exact hl
  · have e₁ : 24/α₀*A/A = 24/α₀ := mul_div_cancel_right₀ _ pA.ne'
    have e₂ : R (i+1)/4/d ≤ 16*((h.G i).m*R (i+1)/R i) := by
      rw [div_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) hρ]
      linarith only [mul_le_mul_of_nonneg_left d₁ (by positivity : 0 ≤ 64*R (i+1))]
    rw [e₁]
    calc
      8*(24/α₀)*(R (i+1)/4/d) ≤ 8*(24/α₀)*(16*((h.G i).m*R (i+1)/R i)) := by gcongr
      _ = _ := by ring

end Realization
end
end FractalPaper.Bands
