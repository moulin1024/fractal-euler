import FractalPaper.WakePath

/-! The speed of the observer in the normal direction of a parent packet.
The bound is uniform over all frames, since the scaled velocity is close to a
vector of size V that is transverse to the current covector. -/

open Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped Real InnerProductSpace

namespace FractalPaper
noncomputable section

set_option maxHeartbeats 750000

theorem Control.Seed.InputStep.shift_deriv {L M H B T t : ℝ} {d : ℕ} {U : Velocity}
    {X : ℝ → Velocity} {P : Pressure} (a : Control.Seed.InputStep L M H B T d U X P)
    (ht : t ∈ Icc 0 T) (n : Fin 3 → ℤ) (x : Vec3) :
    fderiv ℝ (X t 0) (x + (2*π) • latticeVector n) = fderiv ℝ (X t 0) x := by
  have e : (fun y => X t 0 (y + (2*π) • latticeVector n)) =
      fun y => X t 0 y + (2*π) • latticeVector n := funext (a.path_shift ht a.zero_mem n)
  rw [← fderiv_comp_add_right,e,fderiv_add_const]

/-- A vector close to Vξ meets every covector at a definite angle. -/
theorem Wake.transverse_pairing {ξ k κ w : Vec3} {V α ε : ℝ} (hξ : ‖ξ‖ = 1) (hV : 0 < V)
    (hα : α ≤ 1/2) (angle : 3/2*α ≤ |⟪ξ,normalize k⟫_ℝ|) (hw : ‖w - V • ξ‖ ≤ α*V/2)
    (hκ : ‖κ - k‖ ≤ ε) (small : 4*ε ≤ α*‖k‖) :
    1/2*α*V*‖k‖ ≤ |⟪κ,w⟫_ℝ| ∧ |⟪κ,w⟫_ℝ| ≤ 3*V*‖k‖ := by
  have hα₀ : 0 ≤ α := by
    by_contra hn
    have := (norm_nonneg _).trans hw
    nlinarith only [this,hV,not_le.mp hn]
  have wV : ‖w‖ ≤ 5/4*V := by
    have h := norm_le_norm_add_norm_sub' w (V • ξ)
    rw [norm_smul,hξ,mul_one,Real.norm_of_nonneg hV.le] at h
    nlinarith only [h,hw,hα,hV]
  have e : ⟪κ,w⟫_ℝ = V*⟪k,ξ⟫_ℝ + ⟪k,w - V • ξ⟫_ℝ + ⟪κ-k,w⟫_ℝ := by
    rw [inner_sub_right,inner_sub_left,real_inner_smul_right]
    ring
  have main : V*(3/2*α*‖k‖) ≤ |V*⟪k,ξ⟫_ℝ| := by
    rw [abs_mul,abs_of_pos hV]
    refine mul_le_mul_of_nonneg_left ?_ hV.le
    have h := NormedSpace.norm_smul_normalize k
    have h' : ⟪k,ξ⟫_ℝ = ‖k‖*⟪ξ,normalize k⟫_ℝ := by
      conv_lhs => rw [← h]
      rw [real_inner_smul_left,real_inner_comm]
    rw [h',abs_mul,abs_of_nonneg (norm_nonneg k),mul_comm]
    exact mul_le_mul_of_nonneg_left angle (norm_nonneg k)
  have top : |V*⟪k,ξ⟫_ℝ| ≤ V*‖k‖ := by
    rw [abs_mul,abs_of_pos hV]
    refine mul_le_mul_of_nonneg_left ?_ hV.le
    simpa only [hξ,mul_one] using abs_real_inner_le_norm k ξ
  have e₁ : |⟪k,w - V • ξ⟫_ℝ| ≤ ‖k‖*(α*V/2) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have e₂ : |⟪κ-k,w⟫_ℝ| ≤ ε*(5/4*V) := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hκ wV (norm_nonneg _) ((norm_nonneg _).trans hκ))
  have e₃ : ε*(5/4*V) ≤ 5/16*(α*‖k‖*V) := by nlinarith only [small,hV]
  have p : 0 ≤ ‖k‖*V := by positivity
  have p₁ : α*‖k‖*V ≤ 1/2*(‖k‖*V) := by nlinarith only [hα,p]
  rw [e]
  constructor
  · have h := abs_sub_abs_le_abs_sub (V*⟪k,ξ⟫_ℝ) (-(⟪k,w - V • ξ⟫_ℝ + ⟪κ-k,w⟫_ℝ))
    rw [abs_neg,sub_neg_eq_add,← add_assoc] at h
    nlinarith only [h,main,e₁,e₂,e₃,abs_add_le ⟪k,w - V • ξ⟫_ℝ ⟪κ-k,w⟫_ℝ,mul_nonneg hα₀ p]
  · refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    nlinarith only [top,e₁,e₂,e₃,p₁,p]

namespace Bands.Realization
open Handover Parameters

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "M₀" => M (Real.log (p₀*u))

variable (h : Realization a Hv f t c) (clock : Clock p₀ u t)
variable {V₀ V₁ α₀ β V α r : ℝ} {o : (h.seq 0).labels.Index} {v x ξ : Vec3} {k i : ℕ}

/-- The current reference covector of the packet w. -/
def covector (k : ℕ) (β : ℝ) (i : ℕ) (w : (h.seq i).labels.Index) (r : ℝ) : Vec3 :=
  (h.seq i).stage.k w (slowed q₀ k β r)

include clock in
theorem phase_speed (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ)
    (big : Ready p₀ u W V₁ α₀ i) (hr : r ∈ lastWindow q₀ k)
    (late : s q₀ (i-1) ≤ slowed q₀ k β r) (w : (h.seq i).labels.Index)
    (root : ‖(h.seq i).labels.z w - (h.seq 0).labels.z o‖ ≤ ρ p₀ u W 0)
    (step : ρ p₀ u W i ≤ ρ p₀ u W 0) (n : Fin 3 → ℤ)
    (near : ‖h.spot k v β x (i+1) r - ((h.seq i).labels.z w + (2*π) • latticeVector n)‖ ≤
      ρ p₀ u W i)
    (angle : 3/2*α ≤ |⟪ξ,normalize (h.covector k β i w r)⟫_ℝ|) :
    1/2*α*V*‖h.covector k β i w r‖ ≤ |⟪(h.seq i).stage.cov w,h.spotRate k v β x (i+1) r⟫_ℝ| ∧
      |⟪(h.seq i).stage.cov w,h.spotRate k v β x (i+1) r⟫_ℝ| ≤ 3*V*‖h.covector k β i w r‖ := by
  have hβ := x'.frame
  have hV := x'.positive
  have b := big.big
  have thin := big.thin
  let S := (h.seq i).stage
  let τ := slowed q₀ k β r
  let y := h.spot k v β x (i+1) r - (2*π) • latticeVector n
  have hτ : τ ∈ Icc 0 (T q₀ (i+1)) :=
    lastWindow_time h.log_large (i+1) (slowed_mem hβ hr)
  have hτ' : τ ∈ Icc 0 t := ⟨hτ.1,(slowed_mem hβ hr).2.trans (clock.bracket (k+1)).1.le⟩
  have hτ'' : τ ∈ Icc (s q₀ (i-1)) (T q₀ i) := ⟨late,hτ.2.trans b.next⟩
  have hy : ‖y - (h.seq i).labels.z w‖ ≤ ρ p₀ u W i := by
    refine le_trans (le_of_eq ?_) near
    congr 1
    simp only [y]
    abel
  have back : S.Z 0 τ y + (2*π) • latticeVector n = site (p₀ := p₀) (u := u) k v β x r := by
    rw [← h.spot_back hβ hr,h.next_flow]
    rw [← S.nextInput.path_shift S.nextInput.zero_mem hτ n y]
    simp only [y,sub_add_cancel]
    rfl
  have cov := S.next_covector b (by rw [← radius_eq]; exact hy) hτ
  rw [S.drag_eq w hτ'',← S.nextInput.shift_deriv hτ n,back] at cov
  have dr := x'.drift (i+1) (i+1) τ hτ' y (by
    have := norm_sub_le_norm_sub_add_norm_sub y ((h.seq i).labels.z w) ((h.seq 0).labels.z o)
    linarith only [this,hy,root,step,radius_pos p₀ u W 0])
  have per : (h.seq (i+1)).stage.U τ ((h.seq (i+1)).stage.X 0 τ y) =
      (h.seq (i+1)).stage.U τ (site (p₀ := p₀) (u := u) k v β x r) := by
    rw [← back,h.next_flow]
    exact ((h.seq (i+1)).stage.input.periodic τ hτ n _).symm
  rw [per] at dr
  have h₁ := b.one
  have pos : 0 < M₀ i := by linarith only [h₁]
  have lowk : (M₀ i^10)⁻¹ ≤ ‖S.k w τ‖ := S.packets.waves.lower w τ hτ''
  have small : 4*(M₀ i^80)⁻¹ ≤ α*‖S.k w τ‖ := by
    have wide := x'.wide
    have hα : 0 < α := pos_of_mul_pos_left ((by linarith only [thin] : 0 < α₀*M₀ i).trans_le
      (mul_le_mul_of_nonneg_right wide pos.le)) pos.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lowk hα.le)
    rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    have t₁ : 4 ≤ α*M₀ i := thin.trans (mul_le_mul_of_nonneg_right wide pos.le)
    calc
      4*M₀ i^10 ≤ (α*M₀ i)*M₀ i^10 := mul_le_mul_of_nonneg_right t₁ (by positivity)
      _ = α*M₀ i^11 := by ring
      _ ≤ α*M₀ i^80 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by norm_num)) hα.le
  have key := Wake.transverse_pairing x'.unit (hV.trans_le x'.lower) x'.narrow angle dr cov small
  have e : ⟪S.cov w,h.spotRate k v β x (i+1) r⟫_ℝ =
      -⟪(fderiv ℝ (S.Z τ 0) (site (p₀ := p₀) (u := u) k v β x r)).adjoint (S.cov w),
        β⁻¹ • ((h.seq (i+1)).stage.U τ (site (p₀ := p₀) (u := u) k v β x r) + v)⟫_ℝ := by
    rw [spotRate,inner_neg_right,ContinuousLinearMap.adjoint_inner_left,h.next_flow]
  rw [e,abs_neg]
  exact key

end Bands.Realization
end
end FractalPaper
