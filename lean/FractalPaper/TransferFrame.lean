import FractalPaper.TransferData
import TorusEuler.MovingFrame

/-! The mother frame, in amplitude-first order. ABC differentiates the
covector-first frame for trace-free strain. At a fixed time we can remove
the trace along the third axis, which leaves both wave equations unchanged.
Exchanging the first two axes also reverses the third. -/

open Set Filter TorusEuler InnerProductSpace
open NormedSpace (normalize norm_smul_normalize)
open scoped InnerProductSpace Topology

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {I : Set ℝ} {A : ℝ → Op} {a k : ℝ → Vec3} {t : ℝ}

theorem spin_skew (D : Mat) (i j : Fin 3) : spin D i j = -spin D j i := by
  fin_cases i <;> fin_cases j <;> simp [spin]

theorem trace_entries {o : Axes} (ho : Orthonormal ℝ o) (B : Op) :
    LinearMap.trace ℝ Vec3 B.toLinearMap =
      entries o B 0 0 + entries o B 1 1 + entries o B 2 2 := by
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ Vec3 := by simp
  let b := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank hc).ge
  rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_three]
  simp only [b, OrthonormalBasis.coe_mk, ContinuousLinearMap.coe_coe, entries]

private theorem remove_trace {o : Axes} (ho : Orthonormal ℝ o) (B : Op) :
    ∃ C : Op, LinearMap.trace ℝ Vec3 C.toLinearMap = 0 ∧
      C (o 0) = B (o 0) ∧ C.adjoint (o 1) = B.adjoint (o 1) := by
  let d := LinearMap.trace ℝ Vec3 B.toLinearMap
  refine ⟨B - d • rankOne ℝ (o 2) (o 2), ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
      map_sub, map_smul, trace_rankOne, real_inner_self_eq_norm_sq, ho.norm_eq_one 2,
      one_pow, smul_eq_mul, mul_one, sub_self]
  · simp only [_root_.sub_apply, _root_.smul_apply, rankOne_apply,
      ho.inner_eq_zero (show (2 : Fin 3) ≠ 0 by decide), zero_smul, smul_zero, sub_zero]
  · simp [map_sub, rankOne_apply,
      ho.inner_eq_zero (show (2 : Fin 3) ≠ 1 by decide)]

private theorem cross_reverse (u v : Vec3) : -cross3 u v = cross3 v u := by
  apply WithLp.ofLp_injective
  simp only [cross3, WithLp.ofLp_toLp, WithLp.ofLp_neg]
  exact cross_anticomm _ _

theorem Pair.orthonormal (h : Pair I A a k) (ht : t ∈ I) :
    Orthonormal ℝ (axes (a t) (k t)) :=
  orthonormal_movingFrame (norm_pos_iff.mp (h.apos t ht)) (norm_pos_iff.mp (h.kpos t ht))
    ((real_inner_comm _ _).trans (h.ortho t ht))

private theorem frame_data (h : Pair I A a k) (ht : t ∈ I) :
    let e := fun u => axes (a u) (k u)
    let D := entries (e t) (A t)
    HasDerivWithinAt (fun u => e u 0) (D 1 0 • e t 1 - D 2 0 • e t 2) I t ∧
    HasDerivWithinAt (fun u => e u 1) ((-D 1 0) • e t 0 - D 1 2 • e t 2) I t ∧
    HasDerivWithinAt (fun u => e u 2) (D 2 0 • e t 0 + D 1 2 • e t 1) I t ∧
    HasDerivWithinAt (fun u => Real.log (‖k u‖*‖a u‖)) (-(D 0 0 + D 1 1)) I t := by
  intro e D
  have ho : Orthonormal ℝ (e t) := h.orthonormal ht
  obtain ⟨C,trC,h₀,h₁⟩ := remove_trace ho (A t)
  have ha : C (a t) = A t (a t) := by
    have eq := congrArg (fun v : Vec3 => ‖a t‖ • v) h₀
    change ‖a t‖ • C (normalize (a t)) = ‖a t‖ • A t (normalize (a t)) at eq
    simpa only [← map_smul, norm_smul_normalize] using eq
  have hk : C.adjoint (k t) = (A t).adjoint (k t) := by
    have eq := congrArg (fun v : Vec3 => ‖k t‖ • v) h₁
    change ‖k t‖ • C.adjoint (normalize (k t)) =
      ‖k t‖ • (A t).adjoint (normalize (k t)) at eq
    simpa only [← map_smul, norm_smul_normalize] using eq
  have hrow (v : Vec3) : ⟪e t 1,C v⟫_ℝ = ⟪e t 1,A t v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, h₁, ContinuousLinearMap.adjoint_inner_left]
  have h₂ : ⟪e t 2,C (e t 2)⟫_ℝ = -(D 0 0 + D 1 1) := by
    rw [trace_entries ho C] at trC
    unfold entries at trC
    rw [h₀,hrow] at trC
    exact eq_neg_of_add_eq_zero_right trC
  have dw := h.wave t ht
  rw [affineWaveAmplitudeOperator_apply, ← ha] at dw
  have dk := h.covector t ht
  rw [← hk] at dk
  obtain ⟨d₁,d₀,d₂,dl⟩ := hasDerivWithinAt_movingFrame ht C trC
    (norm_pos_iff.mp (h.kpos t ht)) (norm_pos_iff.mp (h.apos t ht)) (h.ortho t ht) dk dw
  have swap : cross3 (normalize (k t)) (normalize (a t)) = -e t 2 :=
    (cross_reverse _ _).symm
  dsimp only at d₁ d₀ d₂ dl
  change C (normalize (a t)) = A t (normalize (a t)) at h₀
  change ∀ v, ⟪normalize (k t),C v⟫_ℝ = _ at hrow
  rw [swap, h₀, inner_neg_left, neg_smul, smul_neg, neg_neg] at d₀
  rw [swap, h₀, hrow, map_neg, inner_neg_right, neg_smul_neg] at d₁
  rw [swap, h₀, hrow, map_neg, inner_neg_right, inner_neg_left] at d₂
  rw [swap, map_neg, inner_neg_left, inner_neg_right, neg_neg,h₂] at dl
  refine ⟨d₀,d₁,?_,dl⟩
  have d₂' := d₂.neg
  have ez : -(fun u => cross3 (normalize (k u)) (normalize (a u))) =
      (fun u => e u 2) := funext fun _ => cross_reverse _ _
  simp only [ez, neg_smul, neg_add, neg_neg] at d₂'
  rw [add_comm]
  exact d₂'

theorem Pair.rotating (h : Pair I A a k) :
    Rotating I (fun t => axes (a t) (k t))
      (fun t => spin (entries (axes (a t) (k t)) (A t))) := by
  refine ⟨fun _ ht => h.orthonormal ht, fun _ _ => spin_skew _, ?_⟩
  intro t ht i
  obtain ⟨da,dk,dz,_⟩ := frame_data h ht
  rw [Fin.sum_univ_three]
  fin_cases i
  · simpa [spin, sub_eq_add_neg] using da
  · simpa [spin, sub_eq_add_neg] using dk
  · simpa [spin] using dz

theorem Pair.strength_deriv (h : Pair I A a k) (ht : t ∈ I) :
    HasDerivWithinAt (fun u => ‖a u‖*‖k u‖)
      (-(‖a t‖*‖k t‖) * (entries (axes (a t) (k t)) (A t) 0 0 +
        entries (axes (a t) (k t)) (A t) 1 1)) I t := by
  have hd := (frame_data h ht).2.2.2.exp
  have eq : (fun u => ‖a u‖*‖k u‖) =ᶠ[𝓝[I] t]
      fun u => Real.exp (Real.log (‖k u‖*‖a u‖)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [Real.exp_log (mul_pos (h.kpos u hu) (h.apos u hu)),mul_comm]
  refine (hd.congr_of_eventuallyEq_of_mem eq ht).congr_deriv ?_
  rw [Real.exp_log (mul_pos (h.kpos t ht) (h.apos t ht)),mul_comm ‖k t‖,mul_neg,neg_mul]

end
end FractalPaper.Handover
