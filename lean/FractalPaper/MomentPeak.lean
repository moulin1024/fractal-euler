import FractalPaper.MomentSlab
import FractalPaper.MomentSeries
import FractalPaper.StrainStage
import FractalPaper.BandPull
import FractalPaper.BandPlace

/-! The peak set of one packet. On it the curl of the finer velocity is
comparable with the amplitude of the generation, while the curl of the
older velocity is much smaller. Its volume is the cube of the packet radius
up to a power of the amplitude. -/

open MeasureTheory TorusEuler Set InnerProductSpace
open scoped ENNReal Real InnerProductSpace

namespace FractalPaper.Moment

noncomputable section
set_option maxHeartbeats 750000

open Endpoint Bands Handover Control.Seed

theorem cross_norm {a k : Vec3} (h : ⟪k, a⟫_ℝ = 0) : ‖cross3 k a‖ = ‖a‖ * ‖k‖ := by
  have e : ⟪cross3 k a, cross3 k a⟫_ℝ = ⟪k, k⟫_ℝ * ⟪a, a⟫_ℝ - ⟪a, k⟫_ℝ * ⟪k, a⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, cross3, cross_dot_cross]
  rw [h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  linarith

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

/-- The curl on the peak set at every time after the launch. -/
theorem curl_peak (S : Stage p₀ u Hv W j I) (i : I.Index) {x : Vec3}
    (ht : t ∈ Icc (Parameters.s (Real.log (p₀*u)) j) (Parameters.T (Real.log (p₀*u)) j))
    (hx : S.peakAt i t x) :
    3/4 * Parameters.M (Real.log (p₀*u)) j ≤ ‖curlOfDerivativeCLM (fderiv ℝ (S.Y t) x)‖ ∧
    ‖curlOfDerivativeCLM (fderiv ℝ (S.U t) x)‖ ≤ Parameters.M (Real.log (p₀*u)) j / 250 := by
  have hq := (S.synced i).large
  obtain ⟨hl, hm, _⟩ := times hq j
  have ht₀ : t ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) j) := ⟨(hl.trans hm).trans ht.1, ht.2⟩
  have hM := Parameters.M_two (by linarith only [hq]) j
  have big := (Strain.noise_bounds hq j).2.2.2
  set M := Parameters.M (Real.log (p₀*u)) j
  have g := S.gradient_of_peak i ht₀ ht.1 hx
  have tiny : M^(-100:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have mat := S.peak_matrix i ht
  obtain ⟨drift, small⟩ := S.peak_product_drift i ht
  have orth : ⟪S.k i t, S.a i t⟫_ℝ = 0 := (S.node i).pair.ortho t ⟨hm.trans ht.1, ht.2⟩
  constructor
  · set D := fderiv ℝ (S.Y t) x
    set E := D - S.matrix i t - rankOne ℝ (S.a i t) (S.k i t)
    have e : curlOfDerivativeCLM (rankOne ℝ (S.a i t) (S.k i t)) =
        curlOfDerivativeCLM D - curlOfDerivativeCLM (S.matrix i t) - curlOfDerivativeCLM E := by
      rw [← map_sub, ← map_sub]
      congr 1
      simp only [E]
      abel
    have n := congrArg norm e
    rw [Strain.curl_rankOne, cross_norm orth] at n
    have b1 := Strain.curl_norm (S.matrix i t)
    have b2 := Strain.curl_norm E
    have t1 := norm_sub_le (curlOfDerivativeCLM D - curlOfDerivativeCLM (S.matrix i t))
      (curlOfDerivativeCLM E)
    have t2 := norm_sub_le (curlOfDerivativeCLM D) (curlOfDerivativeCLM (S.matrix i t))
    have sm : 4 * M^(1/100:ℝ) * (Parameters.T (Real.log (p₀*u)) j -
        Parameters.s (Real.log (p₀*u)) j) * M ≤ 1/50 * M :=
      mul_le_mul_of_nonneg_right small (by linarith)
    have lo := (abs_le.mp drift).1
    linarith
  · have b := Strain.curl_norm (fderiv ℝ (S.U t) x)
    have c := S.input.grad t ht₀ x
    linarith

end
end FractalPaper.Moment
