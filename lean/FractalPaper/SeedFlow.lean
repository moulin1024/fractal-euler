import FractalPaper.StageFlow
import TorusEuler.LabelVariational

/-! A single Lipschitz bound on the velocity controls both directions
of the physical seed flow via the label estimate on the whole slab. -/
open Set TorusEuler
open scoped Real NNReal

namespace FractalPaper.Seed

theorem flow_bound {T C : ℝ} {U : Velocity} (hT : 0 < T) (hle : T ≤ 1) (hC : 1 ≤ C)
    (hU : Endpoint.Regular T U)
    (hp : ∀ t ∈ Icc 0 T, Endpoint.Period.periodic (2*π) (U t))
    (hg : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (U t) x‖ ≤ C) :
    ∃ X, IsLabelFlowOn U X (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ Real.exp C) ∧
      (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X t 0) x‖ ≤ Real.exp C) := by
  obtain ⟨X,_,hX,_⟩ := Endpoint.Period.exists_chartFlow (by positivity) hT hU hp
  have hc := zero_le_one.trans hC
  let K : ℝ≥0 := ⟨C,hc⟩
  have lip (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzWith K (U t) :=
    lipschitzWith_of_nnnorm_fderiv_le ((Endpoint.atTime hU ht).differentiable (by simp))
      (fun x => NNReal.coe_le_coe.mp (hg t ht x))
  have bound {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : Vec3) :
      ‖fderiv ℝ (X s t) x‖ ≤ Real.exp C := by
    have e := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (hX.lipschitzWith_labels lip hs ht)
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le,sub_zero] at e
    exact e.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hc hle))
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  exact ⟨X,hX,fun _ ht => bound h₀ ht,fun _ ht => bound ht h₀⟩

end FractalPaper.Seed
