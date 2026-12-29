import FractalPaper.TransverseSolve

open TorusEuler TorusEuler.HierarchyTwistedProfile Set
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Transverse
noncomputable section

set_option maxHeartbeats 1000000

variable {T : ℝ} {k : Vec3}
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "I(" T ")" => Icc (0 : ℝ) T

variable {hT : 0 < T} {G M : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)}
  {κ F : HierarchyTwistedProfile T k Vec3}

/-! The covector of an oscillation at fixed phase, and its equation in time. -/

/-- The normal coefficient at fixed phase. -/
def longitudinal (κ C : VP) (t : ℝ) (a : Vec3) (θ : ℝ) : ℝ :=
  ⟪base κ t a, val C t a θ⟫_ℝ

theorem base_derivative (d : TransverseCoefficients M κ) {t : ℝ} (ht : t ∈ I(T)) (a : Vec3) :
    HasDerivWithinAt (fun r => base κ r a) (-(base M t a).adjoint (base κ t a)) I(T) t := by
  have hk (r : ℝ) (hr : r ∈ I(T)) : base κ r a = d.covector r a :=
    d.covector_value (r,a,0) ⟨hr,mem_univ _⟩
  have hm : base M t a = d.strain t a := d.strain_value (t,a,0) ⟨ht,mem_univ _⟩
  rw [hm, hk t ht]
  exact (d.covector_equation a t ht).congr_of_mem hk ht

end
end FractalPaper.Transverse
