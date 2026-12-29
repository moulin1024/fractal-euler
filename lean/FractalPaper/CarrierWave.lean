import FractalPaper.BranchSeed
import FractalPaper.PowerCost
import TorusEuler.WaveProfile
import TorusEuler.PhaseJetBounds

/-! The ABC profile and its pressure primitive in the unit phase chart.
The pulse width is independent of the carrier frequency. -/

open TorusEuler Set
open scoped ContDiff

namespace FractalPaper.Carrier
noncomputable section
open Endpoint Branch.Polarization
variable {M K : ℝ} {j m : ℕ}

def width (M : ℝ) := M ^ (-4 : ℝ)

theorem width_pos (hm : 1 ≤ M) : 0 < width M :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le hm) _

theorem width_le (hm : 1 ≤ M) : width M ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hm (by norm_num)

theorem width_inv (hm : 1 ≤ M) : (width M)⁻¹ = M^4 := by
  rw [width,Real.rpow_neg (zero_le_one.trans hm),inv_inv]
  simp

def wave (hm : 1 ≤ M) : Wave where
  f := waveProfile (width M)
  F := wavePressurePrimitive (width M)
  smooth := contDiff_waveProfile (width_pos hm) (width_le hm)
  primitive := contDiff_wavePressurePrimitive (width_pos hm) (width_le hm)
  derivative := hasDerivAt_wavePressurePrimitive (width_pos hm) (width_le hm)
  period := periodic_waveProfile (width_pos hm) (width_le hm)
  periodF := periodic_wavePressurePrimitive (width_pos hm) (width_le hm)
  zero := phaseMean_waveProfile (width_pos hm) (width_le hm)
  zeroF := phaseMean_wavePressurePrimitive (width_pos hm) (width_le hm)

@[simp] theorem crest (hm : 1 ≤ M) : deriv (wave hm).f 0 = 1 :=
  (hasDerivAt_waveProfile_zero (width_pos hm) (width_le hm)).deriv

theorem slope (hm : 1 ≤ M) (θ : ℝ) : |deriv (wave hm).f θ| ≤ 1 := by
  obtain ⟨hl,hu⟩ := deriv_waveProfile_bounds (width_pos hm) (width_le hm) θ
  rw [abs_le]
  exact ⟨(show -1 ≤ -(width M/2) by linarith [width_le hm]).trans hl,hu⟩

theorem lower (hm : 1 ≤ M) (θ : ℝ) :
    -(1/2 : ℝ) * M ^ (-4 : ℝ) ≤ deriv (wave hm).f θ := by
  rw [show -(1/2 : ℝ) * M ^ (-4 : ℝ) = -(width M / 2) by unfold width; ring]
  exact (deriv_waveProfile_bounds (width_pos hm) (width_le hm) θ).1

theorem amplitude (hm : 1 ≤ M) (θ : ℝ) : ‖(wave hm).f θ‖ ≤ width M / 2 :=
  norm_waveProfile_le (width_pos hm) (width_le hm) θ

theorem pressure (hm : 1 ≤ M) (θ : ℝ) : ‖(wave hm).F θ‖ ≤ width M := by
  let hw := wave hm
  have he := norm_phasePrimitive_le hw.smooth.continuous hw.period hw.zero
    (fun s _ => amplitude hm s) θ
  change ‖phasePrimitive hw.f θ‖ ≤ _
  linarith only [he]

/-- The order-j constant for derivatives of order j+2. -/
def D (j : ℕ) := (exists_iteratedDeriv_waveProfile_bound (j+2) (by omega)).choose

theorem D_pos (j : ℕ) : 0 < D j :=
  (exists_iteratedDeriv_waveProfile_bound (j+2) (by omega)).choose_spec.1

theorem high (hm : 1 ≤ M) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv (j+2) (wave hm).f θ‖ ≤ D j * (width M)⁻¹ ^ (j+1) := by
  have he := (exists_iteratedDeriv_waveProfile_bound (j+2) (by omega)).choose_spec.2
    (width M) (width_pos hm) (width_le hm) θ
  change ‖iteratedDeriv (j+2) (wave hm).f θ‖ ≤ D j * width M ^ (1 - ((j+2:ℕ) : ℤ)) at he
  rw [show (1 - ((j+2:ℕ) : ℤ)) = -((j+1:ℕ) : ℤ) by omega,
    zpow_neg,zpow_natCast,← inv_pow] at he
  exact he

theorem crest_int (hm : 1 ≤ M) (n : ℤ) : deriv (wave hm).f n = 1 := by
  have h := (wave hm).period.int_mul n
  rw [mul_one] at h
  have ee : (fun x => (wave hm).f (x+n)) = (wave hm).f := funext h
  have he := deriv_comp_add_const (wave hm).f (n:ℝ) 0
  rw [ee,zero_add,crest] at he
  exact he.symm

theorem near_crest (hm : 1 ≤ M) (θ : ℝ) (n : ℤ) :
    |deriv (wave hm).f θ - 1| ≤ D 0 * (width M)⁻¹ * |θ - n| := by
  have h (x : ℝ) : ‖deriv (deriv (wave hm).f) x‖ ≤ D 0 * (width M)⁻¹ := by
    simpa only [zero_add,pow_one,show (2:ℕ) = 1+1 from rfl,
      iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using high hm 0 x
  have hd := (contDiff_infty_iff_deriv.mp (wave hm).smooth).2.differentiable (by simp)
  have he := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) (fun x _ => h x) (mem_univ (n:ℝ)) (mem_univ θ)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs,crest_int] at he

def coefficient (m : ℕ) := 1 + ∑ j ∈ Finset.range m, D j

def price (m : ℕ) (K : ℝ) := coefficient m * (K^4)^m

theorem growth (m : ℕ) : PolyGrowth (price m) :=
  (PolyGrowth.const (coefficient m)).mul ((PolyGrowth.id.pow 4).pow m)

theorem one_le_price (m : ℕ) (hk : 1 ≤ K) : 1 ≤ price m K := by
  apply one_le_mul_of_one_le_of_one_le
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (D_pos j).le)
  · exact one_le_pow₀ (one_le_pow₀ hk)

theorem velocity_jet (hm : 1 ≤ M) (hk : M ≤ K) (hj : j ≤ m) (θ : ℝ) :
    ‖iteratedDeriv j (wave hm).f θ‖ ≤ price m K := by
  have hK := hm.trans hk
  have hp := one_le_price m hK
  match j with
  | 0 =>
    rw [iteratedDeriv_zero]
    exact (amplitude hm θ).trans (by linarith [width_le hm])
  | 1 =>
    rw [iteratedDeriv_one,Real.norm_eq_abs]
    exact (slope hm θ).trans hp
  | j+2 =>
    refine (high hm j θ).trans ?_
    have he : D j ≤ coefficient m := by
      refine (Finset.single_le_sum (f := D) (s := Finset.range m)
        (fun i _ => (D_pos i).le) (Finset.mem_range.mpr (by omega : j < m))).trans
        (le_add_of_nonneg_left zero_le_one)
    rw [width_inv hm]
    exact mul_le_mul he
      ((pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hm) 4)
        (pow_le_pow_left₀ (zero_le_one.trans hm) hk 4) _).trans
          (pow_le_pow_right₀ (one_le_pow₀ hK) (by omega)))
      (by positivity) ((D_pos j).le.trans he)

theorem pressure_jet (hm : 1 ≤ M) (hk : M ≤ K) (hj : j ≤ m) (θ : ℝ) :
    ‖iteratedDeriv j (wave hm).F θ‖ ≤ price m K := by
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (pressure hm θ).trans ((width_le hm).trans (one_le_price m (hm.trans hk)))
  | succ j =>
    have he : deriv (wave hm).F = (wave hm).f := funext fun x => ((wave hm).derivative x).deriv
    rw [iteratedDeriv_succ',he]
    exact velocity_jet hm hk (by omega) _

end
end FractalPaper.Carrier
