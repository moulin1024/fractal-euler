import FractalPaper.TransverseSolve

open TorusEuler TorusEuler.HierarchyTwistedProfile Set
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Transverse
noncomputable section

set_option maxHeartbeats 1000000

variable {T : ℝ} {k : Vec3}
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "SP" => HierarchyTwistedProfile T k ℝ
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)

/-! Locality in the label variable. The ODE fixes the velocity at each
label and angle. The normalized primitive then fixes the pressure at
that label once equality is known for the whole phase circle. -/

variable {hT : 0 < T} {G M : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)}
  {κ F : HierarchyTwistedProfile T k Vec3}
variable {F' : HierarchyTwistedProfile T k Vec3}

/-- Only the past force at this label and this angle affects the velocity. -/
theorem velocity_local (d : TransverseCoefficients M κ)
    (o : TransverseResult hT G M κ F) (o' : TransverseResult hT G M κ F')
    (a : Vec3) (θ : ℝ) {t : ℝ} (ht : t ∈ I(T))
    (he : ∀ r ∈ I(t), val F r a θ = val F' r a θ) :
    val o.output.V t a θ = val o'.output.V t a θ := by
  let A (r : ℝ) := affineWaveAmplitudeOperator (base M r a) (base κ r a)
  let w (r : ℝ) := val o.output.V r a θ - val o'.output.V r a θ
  have hs : I(t) ⊆ I(T) := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn A I(t) :=
    (continuousOn_affineWaveAmplitudeOperator (timeContinuous M a 0)
      (timeContinuous κ a 0) (fun r hr => nonzero hT d r hr a)).mono hs
  have hd (r : ℝ) (hr : r ∈ I(t)) : HasDerivWithinAt w (A r (w r)) I(t) r := by
    refine (((projected_ode o (hs hr) a θ).sub
      (projected_ode o' (hs hr) a θ)).mono hs).congr_deriv ?_
    unfold w A
    rw [he r hr, map_sub, add_sub_add_right_eq_sub]
  have hz (r : ℝ) (_ : r ∈ I(t)) :
      HasDerivWithinAt (fun _ => (0 : Vec3)) (A r 0) I(t) r := by
    rw [map_zero]
    exact hasDerivWithinAt_const _ _ _
  have h₀ : w 0 = 0 := sub_eq_zero.mpr
    ((o.velocity_initial a θ).trans (o'.velocity_initial a θ).symm)
  exact sub_eq_zero.mp (linearODE_unique_of_mem ordConnected_Icc
    (left_mem_Icc.mpr ht.1) hc hd hz h₀ (right_mem_Icc.mpr ht.1))

theorem solve_local (d : TransverseCoefficients M κ)
    (o : TransverseResult hT G M κ F) (o' : TransverseResult hT G M κ F')
    (a : Vec3) (he : ∀ t ∈ I(T), ∀ θ, F.val.val.val (t,a,θ) = F'.val.val.val (t,a,θ)) :
    ∀ t ∈ I(T), ∀ θ, o.output.V.val.val.val (t,a,θ) = o'.output.V.val.val.val (t,a,θ) ∧
      o.output.p.val.val.val (t,a,θ) = o'.output.p.val.val.val (t,a,θ) := by
  intro t ht θ
  have hv (r : ℝ) : o.output.V.val.val.val (t,a,r) = o'.output.V.val.val.val (t,a,r) :=
    velocity_local d o o' a r ht (fun u hu => he u (Icc_subset_Icc_right ht.2 hu) r)
  refine ⟨hv θ,?_⟩
  rw [o.pressure_value t ht a θ, o'.pressure_value t ht a θ]
  simp only [he t ht, hv]

end

end FractalPaper.Transverse
