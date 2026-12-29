import FractalPaper.ConeSum
import FractalPaper.Dini
import FractalPaper.Limits

/-! A change of normal detected by the mother's third axis separates
both fields. The amplitudes and the two positive weights can differ.
The gradient estimate follows directly by testing on that same axis. -/
open TorusEuler InnerProductSpace
open NormedSpace (normalize normalize_eq_self_of_norm_eq_one)
open scoped InnerProductSpace

namespace FractalPaper.Bands
open Handover

variable {e f : Vec3 × Vec3} {D F : Op} {B L ε d : ℝ}

private theorem axis_info (he : orthogonalPair e) :
    ‖cross3 e.1 e.2‖ = 1 ∧ ⟪e.2,cross3 e.1 e.2⟫_ℝ = 0 := by
  have ortho := orthonormal_movingFrame
    (norm_pos_iff.mp (one_pos.trans_eq he.1.symm))
    (norm_pos_iff.mp (one_pos.trans_eq he.2.1.symm))
    ((real_inner_comm _ _).trans he.2.2)
  rw [normalize_eq_self_of_norm_eq_one he.1,
    normalize_eq_self_of_norm_eq_one he.2.1] at ortho
  exact ⟨ortho.1 2,ortho.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)⟩

private theorem curl_projector (e : Vec3 × Vec3) :
    curlOfDerivativeCLM (projector e) = -cross3 e.1 e.2 := by
  rw [show curlOfDerivativeCLM (projector e) = cross3 e.2 e.1 from
    coordinateCurl_rankOne e.1 e.2]
  symm
  apply WithLp.ofLp_injective
  simp only [cross3,WithLp.ofLp_toLp,WithLp.ofLp_neg]
  exact cross_anticomm _ _

/-- Testing the ideal curl difference against the daughter normal
eliminates the daughter curl. Testing the ideal gradient difference
on the mother's third axis eliminates the mother gradient. -/
theorem turn_ideal (he : orthogonalPair e) (hf : orthogonalPair f)
    (tilt : d ≤ |⟪cross3 e.1 e.2,f.2⟫_ℝ|) :
    d ≤ dist (curlOfDerivativeCLM (projector e)) (curlOfDerivativeCLM (projector f)) ∧
    d ≤ dist (projector e) (projector f) := by
  rw [real_inner_comm f.2 (cross3 e.1 e.2)] at tilt
  constructor
  · rw [curl_projector,curl_projector,dist_neg_neg,dist_eq_norm]
    have h := abs_real_inner_le_norm f.2 (cross3 e.1 e.2 - cross3 f.1 f.2)
    rw [inner_sub_right,(axis_info hf).2,sub_zero,hf.2.1,one_mul] at h
    exact tilt.trans h
  · rw [dist_eq_norm]
    have h := (projector e - projector f).le_opNorm (cross3 e.1 e.2)
    rw [_root_.sub_apply,projector,projector,rankOne_apply,rankOne_apply,
      (axis_info he).2,zero_smul,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
      hf.1,(axis_info he).1,mul_one,mul_one] at h
    exact tilt.trans h

private theorem turn_normalize_error {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (sep : d ≤ dist u v)
    (hb : 0 < B) (hl : 0 < L)
    (hx : ‖x - B • u‖ ≤ ε*B) (hy : ‖y - L • v‖ ≤ ε*L) :
    d - 4*ε ≤ dist (normalize x) (normalize y) := by
  rcases le_or_gt ε (1/2) with small | big
  · have left := (Limits.cone_normalize hu hb small hx).2.2
    have right := (Limits.cone_normalize hv hl small hy).2.2
    rw [← dist_eq_norm,dist_comm] at left
    rw [← dist_eq_norm] at right
    linarith only [left,right,sep,dist_triangle u (normalize x) v,
      dist_triangle (normalize x) (normalize y) v]
  · have bound := dist_triangle u 0 v
    rw [dist_zero_right,dist_zero_left,hu,hv] at bound
    exact le_trans (by linarith only [sep,bound,big]) dist_nonneg

private theorem curl_error (err : ‖D - B • projector e‖ ≤ ε*B) :
    ‖curlOfDerivative D - B • curlOfDerivativeCLM (projector e)‖ ≤
      (‖curlOfDerivativeCLM‖ * ε) * B := by
  have h := curlOfDerivativeCLM.le_opNorm (D - B • projector e)
  rw [map_sub,map_smul] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left err (norm_nonneg _))

/-- Both estimates hold for arbitrary errors. The two positive weights
need no mutual comparison. -/
theorem turn_dist (he : orthogonalPair e) (hf : orthogonalPair f)
    (tilt : d ≤ |⟪cross3 e.1 e.2,f.2⟫_ℝ|) (hb : 0 < B) (hl : 0 < L)
    (errD : ‖D - B • projector e‖ ≤ ε*B) (errF : ‖F - L • projector f‖ ≤ ε*L) :
    d - 4*‖curlOfDerivativeCLM‖*ε ≤
      dist (normalize (curlOfDerivative D)) (normalize (curlOfDerivative F)) ∧
    d - 4*ε ≤ dist (normalize D) (normalize F) := by
  obtain ⟨curlSep,gradSep⟩ := turn_ideal he hf tilt
  constructor
  · rw [mul_assoc]
    exact turn_normalize_error (by rw [curl_projector,norm_neg,(axis_info he).1])
      (by rw [curl_projector,norm_neg,(axis_info hf).1]) curlSep hb hl
      (curl_error errD) (curl_error errF)
  · exact turn_normalize_error (by rw [projector,norm_rankOne,he.1,he.2.1,one_mul])
      (by rw [projector,norm_rankOne,hf.1,hf.2.1,one_mul]) gradSep hb hl errD errF

theorem turn_dist_half (he : orthogonalPair e) (hf : orthogonalPair f)
    (tilt : d ≤ |⟪cross3 e.1 e.2,f.2⟫_ℝ|) (hb : 0 < B) (hl : 0 < L)
    (errD : ‖D - B • projector e‖ ≤ ε*B) (errF : ‖F - L • projector f‖ ≤ ε*L)
    (small : 8*(1 + ‖curlOfDerivativeCLM‖)*ε ≤ d) :
    d/2 ≤ dist (normalize (curlOfDerivative D)) (normalize (curlOfDerivative F)) ∧
    d/2 ≤ dist (normalize D) (normalize F) := by
  have pos := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans errD) hb
  obtain ⟨h₁,h₂⟩ := turn_dist he hf tilt hb hl errD errF
  constructor <;> linarith only [h₁,h₂,small,pos,mul_nonneg (norm_nonneg curlOfDerivativeCLM) pos]

end FractalPaper.Bands
