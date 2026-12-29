import FractalPaper.WakeDaughter
import FractalPaper.WakeSlow
import FractalPaper.WakeOccupy

/-! A visit to the inner core of a retained packet produces a large gradient
of the full tree velocity at one time of the window: the phase makes a full
turn while the observer is still in the plateau of the packet. -/

open Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped Real InnerProductSpace

namespace FractalPaper
noncomputable section

set_option maxHeartbeats 750000

/-- A function that changes by a full turn attains a multiple of 2π. -/
theorem Wake.full_turn {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (cont : ContinuousOn θ (Icc a b))
    (far : 2*π ≤ |θ b - θ a|) : ∃ r ∈ Icc a b, ∃ n : ℤ, θ r = 2*π*n := by
  have pos : 0 < 2*π := by positivity
  let lo := min (θ a) (θ b)
  let n := ⌈lo/(2*π)⌉
  have h₁ : lo ≤ 2*π*n := (div_le_iff₀' pos).mp (Int.le_ceil _)
  have h₂ : 2*π*n ≤ lo + 2*π := by
    have := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one (lo/(2*π))).le pos.le
    rwa [mul_add,mul_div_cancel₀ _ pos.ne',mul_one] at this
  have h₃ : lo + 2*π ≤ max (θ a) (θ b) := by
    have := max_sub_min_eq_abs (θ a) (θ b)
    simp only [lo]
    linarith only [this,far]
  rw [← uIcc_of_le hab] at cont
  obtain ⟨r,hr,e⟩ := intermediate_value_uIcc cont ⟨h₁,h₂.trans h₃⟩
  rw [uIcc_of_le hab] at hr
  exact ⟨r,hr,n,e⟩

/-- A short interval on the longer side of a point. -/
theorem Wake.one_side {a b r ℓ : ℝ} (hr : r ∈ Icc a b) (hℓ : 0 < ℓ) (short : 2*ℓ ≤ b-a) :
    ∃ a' b', b'-a' = ℓ ∧ r ∈ Icc a' b' ∧ Icc a' b' ⊆ Icc a b := by
  by_cases h : r+ℓ ≤ b
  · exact ⟨r,r+ℓ,by ring,⟨le_rfl,by linarith only [hℓ]⟩,Icc_subset_Icc hr.1 h⟩
  · exact ⟨r-ℓ,r,by ring,⟨by linarith only [hℓ],le_rfl⟩,
      Icc_subset_Icc (by linarith only [h,short]) hr.2⟩

namespace Bands.Realization
open Handover Parameters Control.Seed

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "M₀" => M (Real.log (p₀*u))
local notation "R" => ρ p₀ u W

variable (h : Realization a Hv f t c) (clock : Clock p₀ u t)
variable {V₀ V₁ α₀ β V α : ℝ} {o : (h.seq 0).labels.Index} {v x ξ : Vec3} {k : ℕ}

/-- Largeness of the generation at which the peak is observed. -/
structure Ripe (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (V₀ V₁ α₀ : ℝ) (k : ℕ) : Prop where
  ready : Ready p₀ u W V₁ α₀ (k+1)
  turn : 2*twist (Real.log (p₀*u)) k ≤ α₀
  strong : 160 ≤ M (Real.log (p₀*u)) (k+1)
  fine : 192*π*(scaleh p₀ u W (k+1)*M (Real.log (p₀*u)) (k+1)) ≤ α₀*V₀*ρ p₀ u W (k+1)
  brief : ρ p₀ u W (k+1) ≤ 12*M (Real.log (p₀*u)) (k+1)*span (Real.log (p₀*u)) k

include clock in
theorem crossing (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ) (ripe : Ripe p₀ u W V₀ V₁ α₀ k)
    {r₀ : ℝ} (hv : r₀ ∈ h.visits k v β x o (k+1) (R (k+1)/8)) :
    ∃ r ∈ lastWindow q₀ k, ∃ w, ∃ n : Fin 3 → ℤ,
      InPeak (Real.exp (scaleQ p₀ u W (k+1))) (M₀ (k+1)) (scaleh p₀ u W (k+1))
        ((h.seq (k+1)).labels.z w) ((h.seq (k+1)).stage.cov w)
        (h.spot k v β x (k+1+1) r - (2*π) • latticeVector n) := by
  obtain ⟨h₀,w,hw,n,near⟩ := hv
  have hβ := x'.frame
  have hq := h.log_large
  have big := ripe.ready
  have hρ := radius_pos p₀ u W (k+1)
  have hM : 0 < M₀ (k+1) := Real.exp_pos _
  have hh : 0 < scaleh p₀ u W (k+1) := by rw [scaleh_eq]; positivity
  have hδ : 0 < α₀*V₀ := mul_pos x'.opening x'.positive
  have hL := span_pos q₀ k
  let S := (h.seq (k+1)).stage
  let b := (h.seq (k+1)).labels.z w + (2*π) • latticeVector n
  obtain ⟨a',b',len,mem,sub⟩ := Wake.one_side (ℓ := R (k+1)/(24*M₀ (k+1))) h₀ (by positivity) (by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    change _ ≤ (s q₀ (k+1) - (s q₀ (k+1) - span q₀ k))*_
    linarith only [ripe.brief])
  have hab : a' ≤ b' := by
    have : 0 < R (k+1)/(24*M₀ (k+1)) := by positivity
    linarith only [len,this]
  have one (r : ℝ) (hr : r ∈ Icc a' b') : ‖h.spot k v β x (k+1+1) r - b‖ ≤ R (k+1)/3 := by
    have h₁ : M₀ (k+1)*|r-r₀| ≤ R (k+1)/24 := by
      have : |r-r₀| ≤ R (k+1)/(24*M₀ (k+1)) := by
        rw [← len]
        exact abs_sub_le_iff.mpr ⟨by linarith only [hr.2,mem.1],by linarith only [hr.1,mem.2]⟩
      refine (mul_le_mul_of_nonneg_left this hM.le).trans_eq ?_
      field_simp
    have h₂ := h.spot_move (x := x) hβ x'.slow x'.one big.swift (sub hr) h₀
    have h₃ := h.spot_next (x := x) (v := v) (i := k+1) hβ (sub hr)
    rw [norm_sub_rev] at h₃
    have t₁ := norm_sub_le_norm_sub_add_norm_sub (h.spot k v β x (k+1+1) r)
      (h.spot k v β x (k+1) r) b
    have t₂ := norm_sub_le_norm_sub_add_norm_sub (h.spot k v β x (k+1) r)
      (h.spot k v β x (k+1) r₀) b
    linarith only [t₁,t₂,h₁,h₂,h₃,near,hρ]
  let θ := fun r => ⟪S.cov w,h.spot k v β x (k+1+1) r - b⟫_ℝ/scaleh p₀ u W (k+1)
  have deriv (r : ℝ) (hr : r ∈ Icc a' b') : HasDerivWithinAt θ
      (⟪S.cov w,h.spotRate k v β x (k+1+1) r⟫_ℝ/scaleh p₀ u W (k+1)) (Icc a' b') r :=
    (h.normal_deriv hβ (S.cov w) b sub hr).div_const _
  have fast (r : ℝ) (hr : r ∈ Icc a' b') : α₀*V₀/(4*scaleh p₀ u W (k+1)) ≤
      |⟪S.cov w,h.spotRate k v β x (k+1+1) r⟫_ℝ/scaleh p₀ u W (k+1)| := by
    have sp := (h.phase_speed clock x' big (sub hr)
      (lastWindow_start hq (slowed_mem hβ (sub hr))) w (h.kept_root_near hw)
      (a.radius_anti (Nat.zero_le _)) n ((one r hr).trans (by linarith only [hρ]))
      (h.daughter_angle x' ripe.turn hw (sub hr))).1
    have half : 1/2 ≤ ‖h.covector k β (k+1) w r‖ :=
      (h.daughter w (slowed_mem hβ (sub hr))).1
    rw [abs_div,abs_of_pos hh,div_le_div_iff₀ (by positivity) hh]
    have h₁ : α₀*V₀ ≤ α*V := mul_le_mul x'.wide x'.lower x'.positive.le
      (x'.opening.le.trans x'.wide)
    have h₂ : 1/2*(α*V)*(1/2) ≤ 1/2*(α*V)*‖h.covector k β (k+1) w r‖ :=
      mul_le_mul_of_nonneg_left half (by linarith only [h₁,hδ])
    have h₃ : α₀*V₀/4 ≤ |⟪S.cov w,h.spotRate k v β x (k+1+1) r⟫_ℝ| := by
      refine le_trans ?_ sp
      linarith only [h₁,h₂]
    linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 4*scaleh p₀ u W (k+1))]
  have far := Wake.separated deriv fast (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
  obtain ⟨r,hr,m,e⟩ := Wake.full_turn hab (fun r hr => (deriv r hr).continuousWithinAt) (by
    refine le_trans ?_ far
    rw [abs_of_nonneg (sub_nonneg.mpr hab),len,div_mul_div_comm,le_div_iff₀ (by positivity)]
    linarith only [ripe.fine])
  have shift : h.spot k v β x (k+1+1) r - (2*π) • latticeVector n - (h.seq (k+1)).labels.z w =
      h.spot k v β x (k+1+1) r - b := by simp only [b]; abel
  refine ⟨r,sub hr,w,n,?_,m,?_⟩
  · rw [shift,← radius_eq]
    exact one r hr
  · rw [shift]
    change |θ r - _| ≤ _
    rw [e,sub_self,abs_zero]
    positivity

include clock in
/-- The gradient of the full tree velocity at one time of the window. -/
theorem peak (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ) (ripe : Ripe p₀ u W V₀ V₁ α₀ k)
    {r₀ : ℝ} (hv : r₀ ∈ h.visits k v β x o (k+1) (R (k+1)/8)) :
    ∃ r ∈ lastWindow q₀ k, M₀ (k+1)/40 ≤
      ‖fderiv ℝ (treeVelocity h.seq (slowed q₀ k β r)) (x - slowed q₀ k β r • v)‖ := by
  obtain ⟨r,hr,w,n,peak⟩ := h.crossing clock x' ripe hv
  have hβ := x'.frame
  have hq := h.log_large
  let S := (h.seq (k+1)).stage
  let τ := slowed q₀ k β r
  have hτ : τ ∈ lastWindow q₀ k := slowed_mem hβ hr
  have mem := lastWindow_time hq (k+1+1) hτ
  have strong := ripe.strong
  have full : Control.Seed.fullTime q₀ (k+1) ≤ τ := by
    obtain ⟨m,-,-⟩ := (h.play.2 k).ancestry w
    exact window_full ((h.seq k).stage.synced m) hτ
  have lock := S.lock.gradient w _ peak τ ⟨full,(lastWindow_time hq (k+1) hτ).2⟩
  have base := S.input.grad τ (lastWindow_time hq (k+1) hτ) (S.X 0 τ ((h.seq (k+1)).labels.z w))
  have unit : M₀ (k+1)^(-100:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith only [strong]) (by norm_num)
  have grad : ‖S.a w τ‖*‖S.k w τ‖ - M₀ (k+1)^(1/100:ℝ) - 1 ≤ ‖fderiv ℝ (S.Y τ)
      (S.Z 0 τ (h.spot k v β x (k+1+1) r - (2*π) • latticeVector n))‖ := by
    rw [← norm_rankOne (𝕜 := ℝ)]
    have t₁ := norm_le_norm_add_norm_sub (fderiv ℝ (S.Y τ)
      (S.Z 0 τ (h.spot k v β x (k+1+1) r - (2*π) • latticeVector n)) -
        fderiv ℝ (S.U τ) (S.X 0 τ ((h.seq (k+1)).labels.z w))) (rankOne ℝ (S.a w τ) (S.k w τ))
    linarith only [t₁,lock,base,unit,norm_sub_le (fderiv ℝ (S.Y τ)
      (S.Z 0 τ (h.spot k v β x (k+1+1) r - (2*π) • latticeVector n)))
        (fderiv ℝ (S.U τ) (S.X 0 τ ((h.seq (k+1)).labels.z w)))]
  have power := (h.daughter w hτ).2.1
  have back : S.Z 0 τ (h.spot k v β x (k+1+1) r - (2*π) • latticeVector n) +
      (2*π) • latticeVector n = x - τ • v := by
    rw [← S.nextInput.path_shift S.nextInput.zero_mem mem n,sub_add_cancel,← h.next_flow]
    exact h.spot_back hβ hr
  have per : fderiv ℝ (S.Y τ) (x - τ • v) = fderiv ℝ (S.Y τ)
      (S.Z 0 τ (h.spot k v β x (k+1+1) r - (2*π) • latticeVector n)) := by
    have e : (fun y => S.Y τ (y + (2*π) • latticeVector n)) = S.Y τ :=
      funext (fun y => S.nextInput.periodic τ mem n y)
    rw [← back,← fderiv_comp_add_right,e]
  have late := h.later_gradient clock (k+1) (r := τ) ⟨mem.1,hτ.2⟩ (x - τ • v)
  rw [per] at late
  refine ⟨r,hr,?_⟩
  have tri := norm_le_norm_add_norm_sub' (fderiv ℝ (S.Y τ)
      (S.Z 0 τ (h.spot k v β x (k+1+1) r - (2*π) • latticeVector n)))
    (fderiv ℝ (treeVelocity h.seq τ) (x - τ • v))
  rw [norm_sub_rev] at tri
  have small : M₀ (k+1)^(1/100:ℝ) ≤ M₀ (k+1)/80 := by
    let y := M₀ (k+1)^(1/100:ℝ)
    have hM : 0 < M₀ (k+1) := Real.exp_pos _
    have hy : 1 ≤ y := S.input.one
    have e : y^100 = M₀ (k+1) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hM.le]
      norm_num
    by_cases h : y ≤ 2
    · exact h.trans (by linarith only [strong])
    · have h₁ : (2:ℝ)^99 ≤ y^99 := pow_le_pow_left₀ (by norm_num) (not_le.mp h).le 99
      change y ≤ _
      rw [← e,le_div_iff₀ (by norm_num),show y^100 = y*y^99 by ring]
      exact mul_le_mul_of_nonneg_left ((by norm_num : (80:ℝ) ≤ 2^99).trans h₁) (by positivity)
  change _ ≤ ‖fderiv ℝ (treeVelocity h.seq τ) (x - τ • v)‖
  linarith only [tri,late,grad,power,small,strong]

end Bands.Realization
end
end FractalPaper
