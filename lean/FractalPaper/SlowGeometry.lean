import FractalPaper.ControlDistance
import TorusEuler.LocalizedAmplitudeComparison

/-! Pointwise transfer of the leading packet geometry. The reference
amplitude and covector are a and k. The transported pair before application
of the envelope is b and l. -/

open Set TorusEuler InnerProductSpace
open scoped InnerProductSpace

namespace FractalPaper.Control.Slow
noncomputable section

set_option maxHeartbeats 650000

variable {a b k l : Vec3} {M M₀ : Vec3 →L[ℝ] Vec3} {ε K : ℝ}

theorem rank_change (he : 0 ≤ ε) (he' : ε ≤ 1 / 2)
    (hb : ‖b-a‖ ≤ ε*‖a‖) (hl : ‖l-k‖ ≤ ε*‖k‖) :
    ‖rankOne ℝ b l - rankOne ℝ a k‖ ≤ 3*ε*(‖a‖*‖k‖) := by
  have eq : rankOne ℝ b l - rankOne ℝ a k =
      rankOne ℝ (b-a) l + rankOne ℝ a (l-k) := by
    simp only [map_sub,_root_.sub_apply,sub_add_sub_cancel]
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_rankOne,norm_rankOne]
  refine (add_le_add (mul_le_mul hb (localized_norm_bounds he' hl).2
    (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hl (norm_nonneg a))).trans_eq ?_
  ring

private theorem norm_upper {v w : Vec3} (he : ε ≤ 1/5) (hv : ‖v-w‖ ≤ ε * ‖w‖) :
    ‖v‖ ≤ (6/5)*‖w‖ := by
  have hh : ‖v‖ ≤ ‖v-w‖ + ‖w‖ := by simpa using norm_add_le (v-w) w
  linarith only [hh,hv,mul_le_mul_of_nonneg_right he (norm_nonneg w)]

structure Geometry (K ε : ℝ) (M : Vec3 →L[ℝ] Vec3) (a b k l : Vec3) : Prop where
  positive : 0 < ‖b‖
  nonzero : 0 < ‖l‖
  amplitude : ‖b‖ ≤ 2*‖a‖
  peak : ‖b‖*‖l‖ ≤ 3*(‖a‖*‖k‖)
  coupling : (2*K)⁻¹ ≤ ⟪NormedSpace.normalize l, M (NormedSpace.normalize b)⟫_ℝ
  rank : ‖rankOne ℝ b l - rankOne ℝ a k‖ ≤ 3*ε*(‖a‖*‖k‖)

/-- The ABC estimate preserves the sign. To retain half the normalized
coupling we keep a quarter of the central contraction in reserve and
use a sharper upper bound for the product of the two norms. -/
theorem geometry (hK : 1 ≤ K) (he : 0 ≤ ε) (he' : ε ≤ (16*K^2)⁻¹)
    (hM : ‖M‖ ≤ K) (ha : 0 < ‖a‖) (hk : 0 < ‖k‖)
    (hb : ‖b-a‖ ≤ ε*‖a‖) (hl : ‖l-k‖ ≤ ε*‖k‖) (hMM : ‖M-M₀‖ ≤ ε)
    (hc : K⁻¹ ≤ ⟪NormedSpace.normalize k, M₀ (NormedSpace.normalize a)⟫_ℝ) :
    Geometry K ε M a b k l := by
  have hp := zero_lt_one.trans_le hK
  rw [localized_normalized_coupling_eq_div,le_div_iff₀ (mul_pos hk ha)] at hc
  have hh : ε ≤ (8*K^2)⁻¹ :=
    he'.trans (inv_anti₀ (by positivity) (by linarith [sq_nonneg K]))
  obtain ⟨hb',hl',_⟩ := localized_coupling_positive hK he hh hM hk ha hl hb hMM hc
  have h₅ : ε ≤ 1/5 := he'.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith [one_le_pow₀ (n := 2) hK]))
  have hprod : ‖l‖ * ‖b‖ ≤ (3/2)*(‖k‖ * ‖a‖) := by
    refine (mul_le_mul (norm_upper h₅ hl) (norm_upper h₅ hb)
      (norm_nonneg _) (by positivity)).trans ?_
    linarith only [mul_pos hk ha]
  have hbl := (half_pos ha).trans_le hb'.1
  have hll := (half_pos hk).trans_le hl'.1
  refine ⟨hbl,hll,hb'.2,?_,?_,rank_change he (by linarith) hb hl⟩
  · linarith only [hprod,mul_pos hk ha]
  · rw [localized_normalized_coupling_eq_div,le_div_iff₀ (mul_pos hll hbl)]
    have hbnd : 4*K*ε ≤ (4*K)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 4*K)).trans_eq ?_
      field_simp
      ring
    have err := (localized_couplingDifference_le hK he (by linarith) hM hl hb hMM).trans
      (mul_le_mul_of_nonneg_right hbnd (mul_pos hk ha).le)
    have hraw := (abs_le.mp err).1
    refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (2*K)⁻¹)).trans ?_
    have heq : (2*K)⁻¹ * (3/2) + (4*K)⁻¹ = K⁻¹ := by field_simp; ring
    linarith only [hc,hraw,congrArg (· * (‖k‖ * ‖a‖)) heq]

variable {A κ : Vec3} {h g m : ℝ}

/-- The envelope g can include the startup switch. Its value may vanish.
The frequency factor in κ cancels exactly against the amplitude factor h. -/
theorem Geometry.activate (z : Geometry K ε M a b k (h • κ))
    (hh : 0 < h) (hg : g ∈ Icc (0:ℝ) 1) (eA : A = g • h • b) :
    ‖A‖ ≤ 2*h*‖a‖ ∧ ‖A‖*‖κ‖ ≤ 3*(‖a‖*‖k‖) ∧
    (2*K)⁻¹ * (‖κ‖*‖A‖) ≤ ⟪κ,M A⟫_ℝ := by
  subst A
  have hall : ‖g • h • b‖ = g * (h * ‖b‖) := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hg.1,Real.norm_of_nonneg hh.le]
  have hb' : ‖g • h • b‖ ≤ h * ‖b‖ := by
    rw [hall]
    exact mul_le_of_le_one_left (by positivity) hg.2
  have he : ‖h • κ‖ = h * ‖κ‖ := by rw [norm_smul,Real.norm_of_nonneg hh.le]
  refine ⟨hb'.trans ((mul_le_mul_of_nonneg_left z.amplitude hh.le).trans_eq (by ring)),?_,?_⟩
  · have hp := z.peak
    rw [he] at hp
    exact (mul_le_mul_of_nonneg_right hb' (norm_nonneg κ)).trans (by linarith only [hp])
  · have hc := z.coupling
    rw [localized_normalized_coupling_eq_div,le_div_iff₀ (mul_pos z.nonzero z.positive),
      he,real_inner_smul_left] at hc
    rw [hall,map_smul,map_smul,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hc hg.1]

/-- The two pointwise obligations of Branch.Geometry for the actual
activated amplitude and the frequency-scaled covector. -/
theorem Geometry.branch (z : Geometry K ε M a b k (h • κ))
    (hK : 1 ≤ K) (hh : 0 < h) (hg : g ∈ Icc (0:ℝ) 1)
    (eA : A = g • h • b) (hm : ‖a‖*‖k‖ ≤ 2*m) :
    0 ≤ ⟪κ,M A⟫_ℝ ∧ ‖A‖*‖κ‖ ≤ 6*m := by
  have := zero_lt_one.trans_le hK
  obtain ⟨_,hp,hc⟩ := z.activate hh hg eA
  exact ⟨le_trans (by positivity) hc,by linarith only [hm,hp]⟩

/-- Both estimates in slow-close with one common absolute prefactor. -/
theorem slow_close {C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C)
    (he : C / K^17 ≤ (16*K^2)⁻¹) (ha : 0 < ‖a‖) (hk : 0 < ‖k‖)
    (hb : ‖b-a‖ ≤ C / K^17 * ‖a‖) (hl : ‖l-k‖ ≤ C / K^17 * ‖k‖)
    (hMM : ‖M-M₀‖ ≤ C / K^17) (hG : ‖a‖*‖k‖ ≤ 2*K) :
    ‖b-a‖/‖a‖ + ‖l-k‖/‖k‖ ≤ 7*C / K^17 ∧
    ‖M-M₀‖ + ‖rankOne ℝ b l - rankOne ℝ a k‖ ≤ 7*C / K^16 := by
  have hp := zero_lt_one.trans_le hK
  have hn : 0 ≤ C / K^17 := by positivity
  have hs : C / K^17 ≤ 1/2 := he.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith [one_le_pow₀ (n := 2) hK]))
  constructor
  · have hb' := (div_le_iff₀ ha).mpr hb
    have hl' := (div_le_iff₀ hk).mpr hl
    rw [mul_div_assoc]
    linarith only [hn,hb',hl']
  · refine (add_le_add hMM ((rank_change hn hs hb hl).trans
      (mul_le_mul_of_nonneg_left hG (by positivity)))).trans ?_
    calc
      _ ≤ C / K^17 * K + 3 * (C / K^17) * (2*K) :=
        add_le_add (le_mul_of_one_le_right hn hK) le_rfl
      _ = _ := by field_simp; ring

end
end FractalPaper.Control.Slow
