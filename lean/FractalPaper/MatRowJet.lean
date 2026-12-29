import FractalPaper.MatJet
import FractalPaper.MatStructure
import FractalPaper.MatPressureRow
import FractalPaper.Definitions

/-! The local limits of a row of the Hodge source use only lower material
orders. -/
open Filter Set TorusEuler
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 850000

open MeasureTheory Endpoint.JetIdentities
open scoped ENNReal

variable {T : ℝ} {Ω : Set Vec3} {u : Velocity} {p : Pressure} {n : ℕ}

theorem Jets.replace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : ℝ → Vec3 → E} {g : Vec3 → E} (hf : Jets T Ω f g)
    (ht : 0 < T) (eq : EqOn h f (Ico 0 T)) : Jets T Ω h g := by
  refine ⟨hf.1,fun t hm => by rw [eq hm]; exact hf.2.1 t hm,?_⟩
  intro K hK sub d
  refine (hf.2.2 K hK sub d).congr ?_
  rw [← nhdsWithin_Ico_eq_nhdsLT ht]
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [eq hs]
  exact fun _ _ => rfl

theorem Expr.jets (P : Expr) (le : P.Below n)
    (ho : IsOpen Ω) (pos : 0 < T)
    (ih : ∀ i < n, ∃ g, Jets T Ω (field T u i) g) :
    ∃ G, Jets T Ω (fun s x => P.eval (matrices T u s x)) G := by
  induction P with
  | zero => exact ⟨_,Jets.zero⟩
  | coord j =>
    obtain ⟨g,hg⟩ := ih j le
    exact ⟨_,hg.deriv ho⟩
  | sub a b ha hb =>
    simp only [Below] at le
    obtain ⟨_,f⟩ := ha le.1
    obtain ⟨_,g⟩ := hb le.2
    exact ⟨_,f.sub g ho pos⟩
  | mul a b ha hb =>
    simp only [Below] at le
    obtain ⟨_,f⟩ := ha le.1
    obtain ⟨_,g⟩ := hb le.2
    exact ⟨_,f.bilinear g (ContinuousLinearMap.compL ℝ Vec3 Vec3 Vec3) ho pos⟩

def rowMap (c : Vec3) : End3 →L[ℝ] Vec3 :=
  traceMap.smulRight c -
    (ContinuousLinearMap.apply ℝ Vec3 c).comp (ContinuousLinearMap.id ℝ End3 - adjMap)

theorem rowMap_eq (c : Vec3) (v : Vec3 → Vec3) :
    rowSource v c = rowMap c ∘ fderiv ℝ v := by
  funext y
  rw [rowSource,divergence_trace]
  rfl

theorem row_jets (e : IsEulerSolution T u p) (ho : IsOpen Ω)
    (ih : ∀ i < n+1, ∃ g, Jets T Ω (field T u i) g) (c : Vec3) :
    ∃ G, Jets T Ω (fun s => rowSource (field T u (n+1) s) c) G := by
  obtain ⟨_,d⟩ := (divExpr n).jets (lower_orders n).1 ho e.time_pos ih
  obtain ⟨_,k⟩ := (skewExpr n).jets (lower_orders n).2 ho e.time_pos ih
  let L : End3 →L[ℝ] Vec3 :=
    (ContinuousLinearMap.apply ℝ Vec3 c).comp (ContinuousLinearMap.id ℝ End3 - adjMap)
  have D := d.linear (traceMap.smulRight c) ho e.time_pos
  have K := k.linear L ho e.time_pos
  refine ⟨_,(D.sub K ho e.time_pos).replace e.time_pos ?_⟩
  intro t ht
  change rowSource (field T u (n+1) t) c = fun y => rowPoly n (matrices T u t y) c
  funext y
  obtain ⟨tr,sk⟩ := divergence_skew e ht n y
  rw [rowSource,divergence_trace,Function.comp_apply,rowPoly,← tr,← sk]
  rfl

end
end FractalPaper.Material
