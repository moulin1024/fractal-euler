import FractalPaper.MeanInverse
import TorusEuler.HierarchyPhysicalSolvers

/-! A mean solver for ABC's finite hierarchy. Use the fixed-displacement
solver on the physical force, then transport its selected witnesses to
the profile space. This retains the weighted estimate for the actual
selected field at every order, including for non-odd parent flows. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

abbrev VP (T : ℝ) (k : Vec3) := HierarchyTwistedProfile T k Vec3
abbrev MP (T : ℝ) (k : Vec3) := HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)
abbrev SP (T : ℝ) (k : Vec3) := HierarchyTwistedProfile T k ℝ

def field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℝ → Velocity) (f : HierarchyTwistedProfile T k E) (t : ℝ) (x : Vec3) : E :=
  f.val.val.val (t, X t 0 x, 0)

/-- Only the coframe and strain are tied to the background everywhere.
The chosen covector can differ from the physical gradient off the packets. -/
structure Frame (T L K H : ℝ) (U : Velocity) (X : ℝ → Velocity) (k : Vec3) where
  bg : Background T L K H U X
  G : MP T k
  M : MP T k
  κ : VP T k
  coframe : ∀ t ∈ I(T), ∀ a s, G.val.val.val (t,a,s) = fderiv ℝ (X t 0) (X 0 t a)
  strain : ∀ t ∈ I(T), ∀ a s, M.val.val.val (t,a,s) = fderiv ℝ (U t) (X 0 t a)
  osc : TransverseCoefficients M κ

namespace Frame
variable (d : Frame T L K H U X k)

abbrev op := twistedHierarchyOperators d.bg.pos d.G d.M d.κ

theorem independent : HierarchyPeriodicProfile.PhaseIndependent d.G.val.val :=
  fun x hx s => (d.coframe _ hx.1 _ s).trans (d.coframe _ hx.1 _ x.2.2).symm

structure Result (F : VP T k) where
  out : HierarchyMeanOutput d.op
  eq : d.op.material out.B + d.op.labelGrad out.q = F
  b : Velocity
  ξ : Velocity
  q : Pressure
  hb : Regular T b
  hξ : Regular T ξ
  hq : Regular T q
  per : ∀ t ∈ I(T), SpatiallyPeriodic (b t) ∧ SpatiallyPeriodic (ξ t) ∧ SpatiallyPeriodic (q t)
  zero : ∀ t ∈ I(T), (∫ x in centeredCell, q t x) = 0
  initial : ξ 0 = 0
  terminal : ξ T = 0
  values : ∀ t ∈ I(T), ∀ a s, out.B.val.val.val (t,a,s) = b t (X 0 t a) ∧
    out.q.val.val.val (t,a,s) = q t (X 0 t a)
  physical : ∀ t ∈ I(T), ∀ x, divergence (b t) x = 0 ∧ divergence (ξ t) x = 0 ∧
    terminalMaterialStep 0 T U b t x + fderiv ℝ (U t) x (b t x) + gradient (q t) x =
      field X F t x ∧ terminalMaterialStep 0 T U ξ t x = fderiv ℝ (U t) x (ξ t x) + b t x
  bound : ∀ m : ℕ, outputNorm T L m U b q ≤
    paperConstant m * K ^ paperConstant m * L^(3/2:ℝ) * uniform T L (m+2) (field X F)

theorem exists_result (F : VP T k) (hF : d.op.average F = F) : Nonempty (d.Result F) := by
  let h := d.bg
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr h.pos.le
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic h.pos
    (h.smooth.of_le (by simp)) h.periodic
  obtain ⟨hc, hp, he⟩ := meanSource_properties h.pos d.G d.M d.κ F hF
  have cf : Regular T (field X F) := smooth_inSpace h.pos h.flow h.smooth h.periodic hc
  have pf (t) (ht : t ∈ I(T)) : SpatiallyPeriodic (field X F t) :=
    periodic_inSpace h.pos h.flow hLip h.periodic ht (g := fun r a => F.val.val.val (r,a,0)) (hp t ht)
  obtain ⟨b,ξ,q,hb,hξ,hq,hper,hz,hi,htm,eq,hbnd⟩ := mean_inverse h cf pf
  let B : Velocity := fun t => b t ∘ X 0 t
  let Q : Pressure := fun t => q t ∘ X 0 t
  have cX := h.flow.contDiffOn_forwardLabelFlow h.pos h.smooth h.periodic
  have cB : Regular T B := hb.comp (contDiffOn_fst.prodMk cX) (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have cQ : Regular T Q := hq.comp (contDiffOn_fst.prodMk cX) (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have pB (t) (ht : t ∈ I(T)) : SpatiallyPeriodic (B t) := by
    intro n x
    simp only [B, Function.comp_apply, h.flow.add_latticeVector hLip h.periodic h₀ ht, (hper t ht).1 n]
  have pQ (t) (ht : t ∈ I(T)) : SpatiallyPeriodic (Q t) := by
    intro n x
    simp only [Q, Function.comp_apply, h.flow.add_latticeVector hLip h.periodic h₀ ht, (hper t ht).2.2 n]
  have em (t : ℝ) (a : Vec3) (s : ℝ) (ht : t ∈ I(T)) :
      derivWithin (fun r => B r a) I(T) t + d.M.val.val.val (t,a,s) (B t a) +
        (d.G.val.val.val (t,a,s)).adjoint (gradient (Q t) a) = F.val.val.val (t,a,s) := by
    have dt : derivWithin (fun r => B r a) I(T) t =
        terminalMaterialStep 0 T U b t (X 0 t a) :=
      (h.flow.terminal_hasDerivWithinAt_pullback h.pos hb h₀ ht a).derivWithin
        (uniqueDiffOn_Icc h.pos t ht)
    have hI := h.flow.inverse hLip h₀ ht
    have ds := (h.flow.differentiableAt_transition h.pos (h.smooth.of_le (by simp))
      h.periodic ht h₀ (X 0 t a)).hasFDerivAt
    have hP := pressure_inSpace (X := X) cQ ht (hI.1 a) ds
    have eQ : inSpace X Q t = q t := funext fun x => congrArg (q t) (hI.2 x)
    rw [eQ] at hP
    rw [dt, d.strain t ht, d.coframe t ht, ← hP, he t ht]
    exact (eq t ht (X 0 t a)).2.2.1.trans
      (congrArg (fun y => F.val.val.val (t,y,0)) (hI.1 a))
  obtain ⟨o,ho,hval⟩ := exists_meanOutput_of_solution h.pos d.G d.M d.κ F B Q cB cQ pB pQ em
  exact ⟨⟨o,ho,b,ξ,q,hb,hξ,hq,hper,hz,hi,htm,hval,eq,hbnd⟩⟩

def mean (F : VP T k) (hF : d.op.average F = F) : d.Result F :=
  Classical.choice (d.exists_result F hF)

/-- ABC constructs the series in its scaled convention. For an order i
coefficient the velocity already contains h^i, and the covector in the
phase derivative contains the reciprocal h. -/
def solvers : FiniteHierarchySolvers d.op where
  average_idempotent := average_idempotent d.bg.pos d.G d.M d.κ
  average_meanPhaseAdv := fun B hB Y =>
    average_meanPhaseAdv d.bg.pos d.G d.M d.κ B Y d.osc.covector_independent hB
  solveMean := fun F hF => ⟨(d.mean F hF).out, (d.mean F hF).eq⟩
  solveTransverse := fun F hF =>
    let o := solveTransverse d.bg.pos d.G d.M d.κ d.osc F hF
    ⟨o.output, o.momentum⟩
  complete := complete d.bg.pos d.G d.κ d.osc.covector_independent d.osc.covector_ne_zero
  average_complete := fun v _ => average_complete d.bg.pos d.G d.M d.κ
    d.independent d.osc.covector_independent d.osc.covector_ne_zero v

/-- Label representation and physical readout of the very same selected
solution. The pressure is normalized in physical coordinates. -/
theorem Result.read {d : Frame T L K H U X k} {F : VP T k} (r : d.Result F)
    {t : ℝ} (ht : t ∈ I(T)) : field X r.out.B t = r.b t ∧ field X r.out.q t = r.q t := by
  obtain ⟨_, hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic d.bg.pos
    (d.bg.smooth.of_le (by simp)) d.bg.periodic
  have inv := (d.bg.flow.inverse hl (left_mem_Icc.mpr d.bg.pos.le) ht).2
  exact ⟨funext fun x => (r.values t ht (X t 0 x) 0).1.trans (congrArg (r.b t) (inv x)),
    funext fun x => (r.values t ht (X t 0 x) 0).2.trans (congrArg (r.q t) (inv x))⟩

end Frame

end
end FractalPaper.Branch
