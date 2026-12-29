import FractalPaper.ControlFrameTransport
import TorusEuler.HierarchyPhysicalGraph

/-! The exact relative flow and its linearization on the unit torus.
Differentiation of the label equation uses the closed-slab mixed
derivative identity, so both endpoints are included. -/

open Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L B H : ℝ} {U Y : Velocity} {X Z : ℝ → Velocity}

def rel (X Z : ℝ → Velocity) (t : ℝ) (x : Vec3) := X t 0 (Z 0 t x)

def drift (U Y : Velocity) (X : ℝ → Velocity) (t : ℝ) (x : Vec3) :=
  G X t x ((Y t - U t) (X 0 t x))

variable (bg : Background T L B H U X) (hy : IsLabelFlowOn Y Z I(T))
variable (cy : Regular T Y) (py : ∀ t ∈ I(T), SpatiallyPeriodic (Y t))

include bg hy in
theorem rel_initial : rel X Z 0 = id := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr bg.pos.le
  funext x
  rw [rel, hy.initial 0 h₀, bg.flow.initial 0 h₀]
  rfl

include bg hy in
theorem rel_deriv (x : Vec3) (t : ℝ) (ht : t ∈ I(T)) :
    HasDerivWithinAt (fun s => rel X Z s x) (drift U Y X t (rel X Z t x)) I(T) t := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr bg.pos.le
  obtain ⟨_,hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic bg.pos
    (bg.smooth.of_le (by simp)) bg.periodic
  have inv := bg.flow.contDiffOn_inverseLabelFlow bg.pos bg.smooth bg.periodic
  have hd := bg.flow.hasFDerivWithinAt_inverseLabel_time_label bg.pos bg.smooth
    bg.periodic inv ht (Z 0 t x)
  have hz := hy.trajectory 0 h₀ x t ht
  have h := hd.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I(T)).prodMk hz)
    (fun s hs => show (s,Z 0 s x) ∈ I(T) ×ˢ univ from ⟨hs,mem_univ _⟩)
  refine h.congr_deriv ?_
  rw [drift, G, rel, (bg.flow.inverse hl h₀ ht).2 (Z 0 t x)]
  simp only [ContinuousLinearMap.coprod_apply,ContinuousLinearMap.toSpanSingleton_apply,
    one_smul,Pi.sub_apply,sub_eq_neg_add,map_neg,map_add]

include bg cy in
theorem drift_regular : Regular T (drift U Y X) := by
  have cf := bg.flow.contDiffOn_forwardLabelFlow bg.pos bg.smooth bg.periodic
  have cg := bg.flow.contDiffOn_inverseLabelDerivative bg.pos bg.smooth bg.periodic
  exact cg.clm_apply ((cy.sub bg.smooth).comp (contDiffOn_fst.prodMk cf)
    (fun _ hz => ⟨hz.1,mem_univ _⟩))

include bg hy cy py

theorem rel_regular : Regular T (rel X Z) :=
  (bg.flow.contDiffOn_inverseLabelFlow bg.pos bg.smooth bg.periodic).comp
    (contDiffOn_fst.prodMk (hy.contDiffOn_forwardLabelFlow bg.pos cy py))
    (fun _ hz => ⟨hz.1,mem_univ _⟩)

theorem relative_linear_op (x : Vec3) (t : ℝ) (ht : t ∈ I(T)) :
    HasDerivWithinAt (fun r => fderiv ℝ (rel X Z r) x)
      ((fderiv ℝ (drift U Y X t) (rel X Z t x)).comp (fderiv ℝ (rel X Z t) x)) I(T) t := by
  have cr := rel_regular bg hy cy py
  have d := JetIdentities.derivative_space (v := fun r => drift U Y X r ∘ rel X Z r)
    bg.pos cr (fun r hr y => rel_deriv bg hy y r hr) t ht x
  rw [fderiv_comp x ((atTime (drift_regular bg cy) ht).differentiable (by simp) _)
    ((atTime cr ht).differentiable (by simp) x)] at d
  exact d

theorem relative_linear (x w : Vec3) (t : ℝ) (ht : t ∈ I(T)) :
    HasDerivWithinAt (fun r => fderiv ℝ (rel X Z r) x w)
      (fderiv ℝ (drift U Y X t) (rel X Z t x) (fderiv ℝ (rel X Z t) x w)) I(T) t :=
  (ContinuousLinearMap.apply ℝ Vec3 w).hasFDerivAt.comp_hasDerivWithinAt t
    (relative_linear_op bg hy cy py x t ht)

end
end FractalPaper.Control.Seed
