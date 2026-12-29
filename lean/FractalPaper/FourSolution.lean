import FractalPaper.FourActual
import FractalPaper.TreeSolution

/-! The Euler limit, the transported region and every observer are linked to
a single play. The chosen frequency never depends on a frame. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Four
noncomputable section

set_option maxHeartbeats 850000

open Handover Parameters

variable {w : Field} {z : Vec3} {b : Roots.Frame} {M₀ r : ℝ}
    {p₀ : ℕ} {W : ℕ → ℝ} {u H tEnd : ℝ}

def Drift (a : Forest p₀ W w z b M₀ r) (seq : ∀ j, Position p₀ u H W j)
    (tEnd : ℝ) (c : Vec3) (o : Fin 4) :=
  let l := Seed.amplitude p₀ u a.frame.d
  let ξ := Roots.axis (a.values o) c
  let V := Roots.speed l (a.values o) c
  let α := Roots.aperture (a.values o) c (a.frame.ν o)
  ∀ t ∈ Icc 0 tEnd, ∀ x, ‖x - a.data.Z o‖ ≤ 3*rootRadius p₀ u →
    ‖(1+‖c‖)⁻¹ • (treeVelocity seq t (treeFlow seq t x) + l • c) - V • ξ‖ ≤ α*V/2

theorem Transverse.drift {a : Forest p₀ W w z b M₀ r}
    {S : Stage p₀ u H W 0 a.data.labels} {rule : Strategy p₀ u H W}
    {seq : ∀ j, Position p₀ u H W j} {c : Vec3} {o : Fin 4}
    (tr : Transverse a S seq tEnd c o) (h : Plays S rule seq)
    (hp : 2 ≤ p₀) (hu : 10 ≤ u) (hT : ∀ j, tEnd ≤ T (Real.log (p₀*u)) j) :
    Drift a seq tEnd c o := by
  intro t ht x hx
  let l := Seed.amplitude p₀ u a.frame.d
  let ξ := Roots.axis (a.values o) c
  let V := Roots.speed l (a.values o) c
  let f (v : Vec3) := ‖(1+‖c‖)⁻¹ • (v + l • c) - V • ξ‖
  have cf : Continuous f := by unfold f; fun_prop
  have cv : Continuous (treeVelocity seq t) := continuousOn_univ.mp
    ((h.velocity_continuous hp hu hT).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ _ => ⟨ht,mem_univ _⟩))
  apply le_of_tendsto ((cf.comp cv).continuousAt.tendsto.comp (h.flow_tendsto hp hu hT t ht x))
  refine Eventually.of_forall fun k => ?_
  have vt := h.velocity_tendsto hp hu hT t ht ((seq k).stage.Z 0 t x)
  apply le_of_tendsto (cf.continuousAt.tendsto.comp vt)
  refine Eventually.of_forall fun j => ?_
  have a₀ := tr.2.2.2.2.2 j (k+1) t ht x hx
  rw [(h.2 k).coherence.2.1] at a₀
  exact a₀

theorem Forest.solutions (a : Forest p₀ W w z b M₀ r) (hp : 2 ≤ p₀) :
    ∃ H, 1 ≤ H ∧ ∀ᶠ u in atTop,
      let q := Real.log (p₀*u)
      Nonempty (Strategy p₀ u H W) ∧
      ∃ tEnd : ℝ, 0 < tEnd ∧ Tendsto (s q) atTop (𝓝 tEnd) ∧ Tendsto (T q) atTop (𝓝 tEnd) ∧
        (∀ j, s q j < tEnd ∧ tEnd < T q j) ∧
        ∃ S : Stage p₀ u H W 0 a.data.labels, Seed.Initialized a.frame S ∧
          ∀ rule : Strategy p₀ u H W, ∃ seq, Plays S rule seq ∧
            ∃ P, Evolution (Endpoint.Period.unit (2*π) (treeVelocity seq)) P tEnd
              (Endpoint.Period.unit (2*π) (treeFlow seq)) ∧
            ∀ c : Vec3, ∃ o : Fin 4, Transverse a S seq tEnd c o ∧ Drift a seq tEnd c o := by
  obtain ⟨H,hH,run⟩ := a.all_frames hp
  refine ⟨H,hH,?_⟩
  filter_upwards [run,eventually_ge_atTop (10:ℝ)] with u h hu
  obtain ⟨pop,tEnd,pos,ts,tT,br,S,init,gen,obs⟩ := h
  refine ⟨pop,tEnd,pos,ts,tT,br,S,init,fun rule => ?_⟩
  obtain ⟨seq,play⟩ := gen rule
  obtain ⟨P,sol⟩ := play.solution hp hu (fun j => (br j).2.le) ts pos
  refine ⟨seq,play,P,sol,fun c => ?_⟩
  obtain ⟨o,good⟩ := obs c
  have tr := good rule seq play
  exact ⟨o,tr,tr.drift play hp hu (fun j => (br j).2.le)⟩

end
end FractalPaper.Four
