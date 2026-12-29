import TorusEuler.TerminalMaterialDerivative
import TorusEuler.EulerJointRegularity

/-! The half-open material hierarchy restricts to the ABC iteration on
each closed prefix. No terminal derivative is used to define a trace. -/
open Filter Set TorusEuler
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 850000

variable {S T t : ℝ} {u : Velocity} {p : Pressure}

/-- Iterates of ∂ₜ + u·∇ before the terminal time. -/
def field (T : ℝ) (u : Velocity) : ℕ → Velocity
  | 0 => u
  | n+1 => fun r x =>
    timeDerivative T (field T u n) r x + fderiv ℝ (field T u n r) x (u r x)

def matrices (T : ℝ) (u : Velocity) (t : ℝ) (x : Vec3) (i : ℕ) :=
  fderiv ℝ (field T u i t) x

theorem prefix_sub (lt : S < T) : Icc 0 S ⊆ Ico 0 T :=
  fun _ hr => ⟨hr.1, hr.2.trans_lt lt⟩

theorem prefix_smooth (e : IsEulerSolution T u p) (lt : S < T) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 S ×ˢ univ) :=
  e.smooth_velocity.mono (prod_mono_left (prefix_sub lt))

theorem prefix_data (e : IsEulerSolution T u p) (n : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (field T u n)) (Ico 0 T ×ˢ univ) ∧
    ∀ S : ℝ, 0 < S → S < T → EqOn (field T u n) (terminalMaterialIterate 0 S u n u)
      (Icc 0 S) := by
  induction n with
  | zero => exact ⟨e.smooth_velocity,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    suffices h : ∀ S : ℝ, 0 < S → S < T →
        EqOn (field T u (n+1)) (terminalMaterialIterate 0 S u (n+1) u) (Icc 0 S) by
      refine ⟨contDiffOn_halfOpen_of_closedPrefixes (fun S hs lt => ?_),h⟩
      have sm := prefix_smooth e lt
      exact (terminal_contDiffOn_materialIterate hs sm sm (n+1)).congr
        (fun z hz => congrFun (h S hs lt hz.1) z.2)
    intro S hs lt t ht
    have coincide := ih.2 S hs lt
    funext x
    have step : ContDiffOn ℝ ∞ (fun r => field T u n r x) (Ico 0 T) :=
      ih.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hr => ⟨hr,mem_univ x⟩)
    have dt := (step.differentiableOn (by simp) _ (prefix_sub lt ht)).hasDerivWithinAt
    rw [field,terminalMaterialIterate_succ]
    change derivWithin (fun r => field T u n r x) (Ico 0 T) t +
      fderiv ℝ (field T u n t) x (u t x) =
      derivWithin (fun r => terminalMaterialIterate 0 S u n u r x) (Icc 0 S) t +
      fderiv ℝ (terminalMaterialIterate 0 S u n u t) x (u t x)
    rw [coincide ht]
    apply congrArg (· + _)
    exact (((dt.mono (prefix_sub lt)).derivWithin (uniqueDiffOn_Icc hs _ ht)).symm.trans
      (derivWithin_congr (fun _ hr => congrFun (coincide hr) x) (congrFun (coincide ht) x)))

theorem field_smooth (e : IsEulerSolution T u p) (n : ℕ) (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (field T u n t) := by
  rw [← contDiffOn_univ]
  exact (prefix_data e n).1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨ht,mem_univ x⟩)

end
end FractalPaper.Material
