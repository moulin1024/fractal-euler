import FractalPaper.WakeSpeed
import FractalPaper.WakeKept

/-! What happens on a short piece of the window that contains a visit to a
retained child: only one parent and one lattice translate are involved, and
the normal speed is constant up to a fixed factor. -/

open Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped Real InnerProductSpace

namespace FractalPaper
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

section
variable {p₀ : ℕ} {u H t : ℝ} {W : ℕ → ℝ} {I : Labels} {j : ℕ} (S : Stage p₀ u H W j I)
local notation "s₀" => Parameters.s (Real.log (p₀*u))
local notation "T₀" => Parameters.T (Real.log (p₀*u))
local notation "M₀" => M (Real.log (p₀*u))

/-- The relative change of a covector over a time interval. -/
theorem Handover.Stage.covector_change (i : I.Index) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (s₀ (j-1)) (T₀ j)) (hτ' : τ' ∈ Icc (s₀ (j-1)) (T₀ j)) :
    ‖S.k i τ - S.k i τ'‖ ≤ (M₀ j^(1/100:ℝ))^3 * |τ-τ'| * ‖S.k i τ'‖ := by
  have sub : Icc (s₀ (j-1)) (T₀ j) ⊆ Icc 0 (T₀ j) := Icc_subset_Icc_left S.packets.start
  let y := M₀ j^(1/100:ℝ)
  have hy : 1 ≤ y := S.input.one
  have bound (r : ℝ) (hr : r ∈ Icc (s₀ (j-1)) (T₀ j)) :
      ‖-(fderiv ℝ (S.U r) (S.X 0 r (I.z i))).adjoint (S.k i r)‖ ≤ y*(y*‖S.cov i‖) := by
    rw [norm_neg]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    refine mul_le_mul (S.input.grad _ (sub hr) _) ?_ (norm_nonneg _) (by positivity)
    rw [← S.drag_eq i hr]
    exact S.drag_le i (sub hr)
  have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => S.packets.waves.covector i r hr) bound hτ' hτ
  have c := S.cov_le_drag i (sub hτ')
  rw [S.drag_eq i hτ'] at c
  rw [← Real.norm_eq_abs]
  refine h.trans ?_
  calc
    y*(y*‖S.cov i‖)*‖τ-τ'‖ ≤ y*(y*(y*‖S.k i τ'‖))*‖τ-τ'‖ := by gcongr
    _ = y^3*‖τ-τ'‖*‖S.k i τ'‖ := by ring

/-- Over a short time the length of a covector changes by a factor two at most. -/
theorem Handover.Stage.covector_ratio (i : I.Index) {τ τ' : ℝ}
    (hτ : τ ∈ Icc (s₀ (j-1)) (T₀ j)) (hτ' : τ' ∈ Icc (s₀ (j-1)) (T₀ j))
    (short : M₀ j*|τ-τ'| ≤ 1) : ‖S.k i τ‖ ≤ 2*‖S.k i τ'‖ := by
  have hM : 0 < M₀ j := Real.exp_pos _
  have e : (M₀ j^(1/100:ℝ))^3 ≤ M₀ j := by
    refine (pow_le_pow_right₀ S.input.one (by norm_num : 3 ≤ 100)).trans_eq ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul hM.le]
    norm_num
  have h := (S.covector_change i hτ hτ').trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans short) (norm_nonneg _))
  linarith only [h,norm_le_norm_add_norm_sub' (S.k i τ) (S.k i τ')]

theorem Handover.Stage.covector_pos (i : I.Index) (ht : t ∈ Icc (s₀ (j-1)) (T₀ j)) :
    0 < ‖S.k i t‖ :=
  (inv_pos.mpr (pow_pos (Real.exp_pos _) 10)).trans_le (S.packets.waves.lower i t ht)
end

namespace Bands.Realization

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "M₀" => M (Real.log (p₀*u))

variable (h : Realization a Hv f t c) (clock : Clock p₀ u t)
variable {V₀ V₁ α₀ β V α r r₀ : ℝ} {o : (h.seq 0).labels.Index} {v x ξ : Vec3} {k i : ℕ}
variable {J : Set ℝ}

/-- Parameters at which the observer is near a retained centre of generation i. -/
def visits (k : ℕ) (v : Vec3) (β : ℝ) (x : Vec3) (o : (h.seq 0).labels.Index) (i : ℕ)
    (R : ℝ) : Set ℝ :=
  {r | r ∈ lastWindow q₀ k ∧ ∃ w ∈ h.kept o i, ∃ n : Fin 3 → ℤ,
    ‖h.spot k v β x i r - ((h.seq i).labels.z w + (2*π) • latticeVector n)‖ ≤ R}

theorem cluster (hβ : 1 ≤ β) (sub : J ⊆ lastWindow q₀ k) (h₀ : r₀ ∈ J)
    (still : ∀ r ∈ J, ‖h.spot k v β x i r - h.spot k v β x i r₀‖ ≤ ρ p₀ u W i/32)
    (hv : r₀ ∈ h.visits k v β x o (i+1) (ρ p₀ u W (i+1)/4)) :
    ∃ w ∈ h.kept o i, ∃ n : Fin 3 → ℤ,
      (∀ r ∈ J, ‖h.spot k v β x i r - ((h.seq i).labels.z w + (2*π) • latticeVector n)‖ ≤
        ρ p₀ u W i/4) ∧
      (∀ r ∈ J, ‖h.spot k v β x (i+1) r - ((h.seq i).labels.z w + (2*π) • latticeVector n)‖ ≤
        ρ p₀ u W i/3) ∧
      ∀ r ∈ J, r ∈ h.visits k v β x o (i+1) (ρ p₀ u W (i+1)/4) → ∃ l,
        ‖h.spot k v β x (i+1) r - ((h.seq i).labels.z w + (2*π) • latticeVector n) -
          ((h.seq (i+1)).labels.z (h.child i (w,l)) - (h.seq i).labels.z w)‖ ≤
            ρ p₀ u W (i+1)/4 := by
  obtain ⟨-,w',hw',n,near⟩ := hv
  obtain ⟨w,hw,l,rfl⟩ := h.mem_kept hw'
  have hρ := radius_pos p₀ u W i
  have hρ' := radius_pos p₀ u W (i+1)
  have small := a.step i
  let b := (h.seq i).labels.z w + (2*π) • latticeVector n
  have one (r : ℝ) (hr : r ∈ J) : ‖h.spot k v β x i r - b‖ ≤ ρ p₀ u W i/4 := by
    have h₁ := h.spot_next (x := x) (v := v) (i := i) hβ (sub h₀)
    have h₂ := h.child_near w l
    have e : h.spot k v β x i r - b = (h.spot k v β x i r - h.spot k v β x i r₀) +
        (h.spot k v β x i r₀ - h.spot k v β x (i+1) r₀) +
        (h.spot k v β x (i+1) r₀ - ((h.seq (i+1)).labels.z (h.child i (w,l)) +
          (2*π) • latticeVector n)) +
        ((h.seq (i+1)).labels.z (h.child i (w,l)) - (h.seq i).labels.z w) := by
      simp only [b]; abel
    rw [e]
    refine norm_add₄_le.trans ?_
    linarith only [h₁,h₂,near,still r hr,small,hρ]
  have two (r : ℝ) (hr : r ∈ J) : ‖h.spot k v β x (i+1) r - b‖ ≤ ρ p₀ u W i/3 := by
    have h₁ := h.spot_next (x := x) (v := v) (i := i) hβ (sub hr)
    rw [norm_sub_rev] at h₁
    linarith only [norm_sub_le_norm_sub_add_norm_sub (h.spot k v β x (i+1) r)
      (h.spot k v β x i r) b,h₁,one r hr]
  refine ⟨w,hw,n,one,two,fun r hr hv => ?_⟩
  obtain ⟨-,w',hw',n',near'⟩ := hv
  obtain ⟨w₁,hw₁,l',rfl⟩ := h.mem_kept hw'
  have same : w = w₁ ∧ n = n' := by
    refine h.nearest ?_
    have h₂ := h.child_near w₁ l'
    have h₃ := two r hr
    rw [norm_sub_rev] at h₃
    have e : b - ((h.seq i).labels.z w₁ + (2*π) • latticeVector n') =
        (b - h.spot k v β x (i+1) r) +
        (h.spot k v β x (i+1) r - ((h.seq (i+1)).labels.z (h.child i (w₁,l')) +
          (2*π) • latticeVector n')) +
        ((h.seq (i+1)).labels.z (h.child i (w₁,l')) - (h.seq i).labels.z w₁) := by
      abel
    change ‖b - _‖ ≤ _
    rw [e]
    refine norm_add₃_le.trans ?_
    linarith only [h₂,h₃,near',small,hρ]
  obtain ⟨rfl,rfl⟩ := same
  refine ⟨l',le_trans (le_of_eq ?_) near'⟩
  congr 1
  abel

include clock in
/-- The normal speed on a short piece, relative to one reference value A. -/
theorem rate (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ) (big : Ready p₀ u W V₁ α₀ i)
    (hi : i ≤ k+1) (sub : J ⊆ lastWindow q₀ k) (h₀ : r₀ ∈ J)
    (short : ∀ r ∈ J, M₀ i*|r-r₀| ≤ 1) {w : (h.seq i).labels.Index} (hw : w ∈ h.kept o i)
    {n : Fin 3 → ℤ} {e : Vec3} (he : (h.seq i).stage.cov w = ‖(h.seq i).stage.cov w‖ • e)
    (near : ∀ r ∈ J, ‖h.spot k v β x (i+1) r -
      ((h.seq i).labels.z w + (2*π) • latticeVector n)‖ ≤ ρ p₀ u W i)
    (angle : ∀ r ∈ J, 3/2*α ≤ |⟪ξ,normalize (h.covector k β i w r)⟫_ℝ|) :
    ∃ A, α₀*V₀/(4*M₀ i) ≤ A ∧ ∀ r ∈ J, A ≤ |⟪e,h.spotRate k v β x (i+1) r⟫_ℝ| ∧
      |⟪e,h.spotRate k v β x (i+1) r⟫_ℝ| ≤ 24/α₀*A := by
  have hβ := x'.frame
  have hq := h.log_large
  let S := (h.seq i).stage
  have late (r : ℝ) (hr : r ∈ J) : s q₀ (i-1) ≤ slowed q₀ k β r :=
    (clock_mono hq (by omega)).trans (lastWindow_start hq (slowed_mem hβ (sub hr)))
  have mem (r : ℝ) (hr : r ∈ J) : slowed q₀ k β r ∈ Icc (s q₀ (i-1)) (T q₀ i) :=
    ⟨late r hr,(lastWindow_time hq i (slowed_mem hβ (sub hr))).2⟩
  have main (r : ℝ) (hr : r ∈ J) := h.phase_speed clock x' big (sub hr) (late r hr) w
    (h.kept_root_near hw) (a.radius_anti (Nat.zero_le i)) n (near r hr) (angle r hr)
  have close (r : ℝ) (hr : r ∈ J) : M₀ i*|slowed q₀ k β r - slowed q₀ k β r₀| ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (short r hr)
    rw [show slowed q₀ k β r - slowed q₀ k β r₀ = (r-r₀)/β by unfold slowed; ring,abs_div,
      abs_of_pos (zero_lt_one.trans_le hβ)]
    exact div_le_self (abs_nonneg _) hβ
  let N := ‖S.cov w‖
  let K := ‖S.k w (slowed q₀ k β r₀)‖
  have hK : 0 < K := S.covector_pos w (mem r₀ h₀)
  have hM : 0 < M₀ i := Real.exp_pos _
  have ratio : N ≤ M₀ i*K := by
    have h := S.cov_le_drag w ⟨S.packets.start.trans (mem r₀ h₀).1,(mem r₀ h₀).2⟩
    rw [S.drag_eq w (mem r₀ h₀)] at h
    exact h.trans (mul_le_mul_of_nonneg_right big.big.root hK.le)
  have hN : 0 < N := by
    by_contra hn
    have z : S.cov w = 0 := norm_le_zero_iff.mp (not_lt.mp hn)
    have h := S.drag_le w ⟨S.packets.start.trans (mem r₀ h₀).1,(mem r₀ h₀).2⟩
    rw [S.drag_eq w (mem r₀ h₀),z,norm_zero,mul_zero] at h
    exact h.not_gt hK
  have hV := x'.positive.trans_le x'.lower
  have hα := x'.opening.trans_le x'.wide
  have hα₀ := x'.opening
  refine ⟨α*V*K/(4*N),?_,fun r hr => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ : α₀*V₀ ≤ α*V := mul_le_mul x'.wide x'.lower x'.positive.le hα.le
    calc
      α₀*V₀*(4*N) ≤ α*V*(4*(M₀ i*K)) := by gcongr
      _ = _ := by ring
  have m := main r hr
  rw [he,real_inner_smul_left,abs_mul,abs_of_pos hN] at m
  have k₁ : K ≤ 2*‖h.covector k β i w r‖ := S.covector_ratio w (mem r₀ h₀) (mem r hr) (by
    rw [abs_sub_comm]; exact close r hr)
  have k₂ : ‖h.covector k β i w r‖ ≤ 2*K := S.covector_ratio w (mem r hr) (mem r₀ h₀) (close r hr)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : α*V*K ≤ α*V*(2*‖h.covector k β i w r‖) := by gcongr
    linarith only [this,m.1]
  · have t₁ : N*|⟪e,h.spotRate k v β x (i+1) r⟫_ℝ| ≤ 6*V*K := by
      have : 3*V*‖h.covector k β i w r‖ ≤ 3*V*(2*K) := by gcongr
      linarith only [this,m.2]
    have t₂ : 24/α₀*(α*V*K/(4*N)) = 6*V*K/N*(α/α₀) := by field_simp; ring
    rw [t₂]
    refine ((le_div_iff₀' hN).mpr t₁).trans (le_mul_of_one_le_right (by positivity) ?_)
    exact (one_le_div hα₀).mpr x'.wide

end Bands.Realization
end
end FractalPaper
