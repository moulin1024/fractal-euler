import TorusEuler.Statement
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Trace

/-! A nonzero trace-free gradient admits a transverse direction at a seed. -/
open TorusEuler
open scoped InnerProductSpace
open NormedSpace (normalize norm_smul_normalize norm_normalize)

namespace FractalPaper.Seed

/-- If every line is invariant, the sum of the three basis vectors
forces the three eigenvalues to be equal. The trace then vanishes only
for the zero map. -/
theorem direction {A : Vec3 →L[ℝ] Vec3} (ha : A ≠ 0)
    (ht : LinearMap.trace ℝ Vec3 A.toLinearMap = 0) :
    ∃ e : Vec3, ‖e‖ = 1 ∧ A e - ⟪e,A e⟫_ℝ • e ≠ 0 := by
  by_contra! h
  have invariant (x : Vec3) : ∃ c : ℝ, A x = c • x := by
    by_cases hx : x = 0
    · exact ⟨0,by simp [hx]⟩
    refine ⟨⟪normalize x,A (normalize x)⟫_ℝ,?_⟩
    calc
      A x = ‖x‖ • A (normalize x) := by rw [← map_smul,norm_smul_normalize]
      _ = _ := by
        conv_lhs => rw [sub_eq_zero.mp (h _ (norm_normalize hx)),smul_comm,norm_smul_normalize]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  choose μ hμ using fun i => invariant (b i)
  obtain ⟨c,hc⟩ := invariant (∑ i, b i)
  simp only [map_sum,hμ,Finset.smul_sum] at hc
  have he := Fintype.linearIndependent_iffₛ.mp b.linearIndependent μ (fun _ => c) hc
  have eq : A.toLinearMap = c • LinearMap.id := by
    refine b.ext fun i => ?_
    change A (b i) = c • b i
    rw [hμ,he i]
  rw [eq,map_smul,LinearMap.trace_id,finrank_euclideanSpace_fin] at ht
  have hc₀ : c = 0 := by simpa using ht
  apply ha
  ext x : 1
  change A.toLinearMap x = 0
  rw [eq,hc₀,zero_smul,LinearMap.zero_apply]

end FractalPaper.Seed
