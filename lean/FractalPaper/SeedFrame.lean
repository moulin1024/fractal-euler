import FractalPaper.SeedNear
import FractalPaper.SyncPhysical

/-! Initial frames with one common positive transverse length. A single
root is obtained with no nondegeneracy assumption on the target. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Seed
noncomputable section

set_option maxHeartbeats 800000

open Handover Endpoint Endpoint.Period
open NormedSpace (normalize norm_smul_normalize norm_normalize)

structure Frame (I : Labels) (v : Vec3 → Vec3) where
  d : ℝ
  e : I.Index → Vec3
  ν : I.Index → Vec3
  c : I.Index → ℝ
  distinct : ∀ i j, i ≠ j → ∀ n, I.z i-I.z j+(2*π) • latticeVector n ≠ 0
  pos : 0 < d
  axis : ∀ i, ‖e i‖ = 1
  normal : ∀ i, ‖ν i‖ = 1
  ortho : ∀ i, ⟪e i,ν i⟫_ℝ = 0
  derivative : ∀ i, fderiv ℝ (physical v) (I.z i) (e i) = c i • e i + d • ν i

def single (z : Vec3) : Labels := ⟨Unit,inferInstance,inferInstance,fun _ => z⟩

variable {v w : Vec3 → Vec3} {D ε : ℝ} {z : Vec3}

theorem one_frame (h : Field D v) (ne : fderiv ℝ (physical v) z ≠ 0) :
    Nonempty (Frame (single z) v) := by
  let A := fderiv ℝ (physical v) z
  have ht : LinearMap.trace ℝ Vec3 A.toLinearMap = 0 := by
    unfold A
    rw [physical_deriv,← divergence_eq_trace_fderiv,h.solenoidal]
  obtain ⟨e,he,hn⟩ := direction ne ht
  let y := A e - ⟪e,A e⟫_ℝ • e
  have ho : ⟪e,y⟫_ℝ = 0 := by
    unfold y
    rw [inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he]
    ring
  have hy : y ≠ 0 := hn
  refine ⟨⟨‖y‖,fun _ => e,fun _ => normalize y,fun _ => ⟪e,A e⟫_ℝ,
    fun i j hij => (hij (Subsingleton.elim (α := Unit) i j)).elim,
    norm_pos_iff.mpr hy,fun _ => he,fun _ => norm_normalize hy,?_,?_⟩⟩
  · intro i
    rw [NormedSpace.normalize,real_inner_smul_right,ho,mul_zero]
  · intro i
    change A e = ⟪e,A e⟫_ℝ • e + ‖y‖ • normalize y
    rw [norm_smul_normalize]
    unfold y
    abel

theorem single_seed (hw : ContDiff ℝ ∞ w) (hp : periodic (2*π) w) (hd : ∀ x, divergence w x = 0)
    (z : Vec3) (he : 0 < ε) :
    ∃ D v, Field D v ∧ Near v w ε ∧ Nonempty (Frame (single z) v) := by
  obtain ⟨D,v,f,b,ne⟩ := prepare hw hp hd z he
  exact ⟨D,v,f,b,one_frame f ne⟩

end
end FractalPaper.Seed
