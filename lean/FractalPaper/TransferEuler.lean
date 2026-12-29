import FractalPaper.PeakSchedule
import FractalPaper.TransferDriver

/-! The physical transfer data on a closed peak interval. The mother
matrix always uses the mother center. Only the child gradient is sampled
on the trajectory of the selected child label. -/

open Set TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Handover
noncomputable section
open Endpoint Control Control.Seed

set_option maxHeartbeats 850000

variable {T L Λ M H B h b s : ℝ} {d r : ℕ} {U Y R : Velocity}
    {X Z : ℝ → Velocity} {P Q : Pressure} {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}

def particleMatrix (U : Velocity) (X : ℝ → Velocity) (z : Vec3) (t : ℝ) : Op :=
  fderiv ℝ (U t) (X 0 t z)

def eulerError (A D : ℝ → Op) (a k : ℝ → Vec3) (t : ℝ) : Op :=
  D t - A t - rankOne ℝ (a t) (k t)

theorem driver_eulerError (A D : ℝ → Op) (a k : ℝ → Vec3) (t : ℝ) :
    driver (A t) (a t) (k t) (eulerError A D a k t) = D t := by
  unfold driver eulerError
  abel

theorem particleMatrix_smooth (hT : 0 < T) (hu : Regular T U)
    (hp : ∀ t ∈ Icc 0 T, Period.periodic (2*π) (U t))
    (hf : IsLabelFlowOn U X (Icc 0 T)) (z : Vec3) :
    ContDiffOn ℝ ∞ (particleMatrix U X z) (Icc 0 T) := by
  have hc : 0 < 2*π := by positivity
  have cu := (Period.unit_flow hc hf).contDiffOn_forwardLabelFlow hT
    (Period.unit_regular _ hu) (fun t ht => Period.unit_periodic (hp t ht))
  have cx : Regular T (Period.scale (2*π) (Period.unit (2*π) (X 0))) :=
    Period.scale_regular hc cu
  rw [Period.scale_unit hc] at cx
  have cz : ContDiffOn ℝ ∞ (fun t => X 0 t z) (Icc 0 T) :=
    cx.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht,mem_univ _⟩)
  exact (terminal_contDiffOn_spaceDerivative hT hu).comp (contDiffOn_id.prodMk cz)
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem packet_pair (w : Packets L M T s U X z κ a) (hs : s ≤ b) (j : ι) :
    Pair (Icc b T) (particleMatrix U X (z j)) (a j) (κ j) := by
  have ha := w.waves.pos j s (left_mem_Icc.mpr w.stop.le)
  have hm : 0 < M := by linarith only [ha,w.peak j s (left_mem_Icc.mpr w.stop.le)]
  have sub : Icc b T ⊆ Icc s T := Icc_subset_Icc_left hs
  exact ⟨fun t ht => (w.waves.covector j t (sub ht)).mono sub,
    fun t ht => (w.waves.wave j t (sub ht)).mono sub,
    fun t ht => w.waves.orthogonal j t (sub ht), fun t ht => w.waves.pos j t (sub ht),
    fun t ht => lt_of_lt_of_le (by positivity) (w.waves.lower j t (sub ht))⟩

structure EulerTransfer (b T M : ℝ) (A D : ℝ → Op) (a k : ℝ → Vec3) : Prop where
  smoothA : ContDiffOn ℝ ∞ A (Icc b T)
  smoothD : ContDiffOn ℝ ∞ D (Icc b T)
  traceA : ∀ t ∈ Icc b T, LinearMap.trace ℝ Vec3 (A t).toLinearMap = 0
  traceD : ∀ t ∈ Icc b T, LinearMap.trace ℝ Vec3 (D t).toLinearMap = 0
  pair : Pair (Icc b T) A a k
  bound : ∀ t ∈ Icc b T, ‖eulerError A D a k t‖ ≤ M^(-100:ℝ)

namespace EulerTransfer

variable {A D : ℝ → Op} {a k : ℝ → Vec3} (e : EulerTransfer b T M A D a k)

include e

theorem continuousA : ContinuousOn A (Icc b T) := e.smoothA.continuousOn

theorem continuousD : ContinuousOn D (Icc b T) := e.smoothD.continuousOn

theorem continuousE : ContinuousOn (eulerError A D a k) (Icc b T) := by
  have ca : ContinuousOn a (Icc b T) := fun t ht => (e.pair.wave t ht).continuousWithinAt
  have ck : ContinuousOn k (Icc b T) := fun t ht => (e.pair.covector t ht).continuousWithinAt
  have ci : ContinuousOn (fun t => innerSL ℝ (k t)) (Icc b T) :=
    (innerSL ℝ).continuous.comp_continuousOn ck
  exact (e.continuousD.sub e.continuousA).sub
    ((isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Vec3) (F := Vec3)).continuous.comp_continuousOn (ci.prodMk ca))

end EulerTransfer

variable (input : InputStep L M H B T d U X P) (child : Result L Λ M T r U Y X Z P Q R)
    (w : Packets L M T s U X z κ a) (lock : Locks L Λ M h s b T U Y X Z z κ a)
    (hs : s ≤ b)
include input child w lock hs

theorem transfer_in_peak (j : ι) (x : Vec3)
    (hx : InPeak L M h (z j) (pull X z s κ j) x) :
    EulerTransfer b T M (particleMatrix U X (z j)) (particleMatrix Y Z x) (a j) (κ j) := by
  have sub : Icc b T ⊆ Icc 0 T := Icc_subset_Icc_left (w.start.trans hs)
  exact ⟨(particleMatrix_smooth input.pos input.smooth input.periodic input.flow (z j)).mono sub,
    (particleMatrix_smooth input.pos child.stage.smooth_velocity
      child.stage.periodic_velocity child.flow x).mono sub,
    fun t ht => (divergence_eq_trace_fderiv (U t) _).symm.trans (input.div t (sub ht) _),
    fun t ht => (divergence_eq_trace_fderiv (Y t) _).symm.trans
      (child.stage.divergence_free t (sub ht) _),
    packet_pair w hs j, lock.gradient j x hx⟩

theorem transfer_on_ball (j : ι) (y : Vec3) (hy : ‖y-z j‖ ≤ (L*(M^10)^32)⁻¹/4)
    (hp : ∃ n : ℤ, |⟪pull X z s κ j,y-z j⟫_ℝ/h - 2*π*n| ≤ (M⁻¹)^110/2)
    {M' : ℝ} (hm : M' = M^400) :
    ∀ x ∈ Metric.closedBall y (5*(Λ*(M'^10)^32)⁻¹),
      EulerTransfer b T M (particleMatrix U X (z j)) (particleMatrix Y Z x) (a j) (κ j) :=
  fun x hx => transfer_in_peak input child w lock hs j x (lock.ball j y hy hp M' hm hx)

end
end FractalPaper.Handover
