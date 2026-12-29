import FractalPaper.TransverseFrame
import FractalPaper.TransverseMomentum
import FractalPaper.BranchSeries
import TorusEuler.HierarchyTwistedRelayBounds

/-! The linear relay in the paper's scale convention. The phase derivative
has unit cost, the label scale is L⁻¹, and ABC's frequency is h⁻¹. -/

open TorusEuler TorusEuler.HierarchyTwistedProfile Set
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Transverse
open Branch

noncomputable section

set_option maxHeartbeats 1500000

variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
local notation "I(" T ")" => Icc (0 : ℝ) T

/-- The inverse differential in the actual frame satisfies the required
coframe equation on the full closed slab. -/
theorem coframe_derivative (d : Frame T L K H U X k)
    (t : ℝ) (ht : t ∈ I(T)) (a : Vec3) :
    HasDerivWithinAt (fun r => d.G.val.val.val (r,a,0))
      (-((d.G.val.val.val (t,a,0)).comp (d.M.val.val.val (t,a,0)))) I(T) t := by
  rw [d.coframe t ht, d.strain t ht]
  exact (d.bg.flow.terminal_hasDerivWithinAt_inverseDeformation d.bg.pos d.bg.smooth
    d.bg.periodic ht a).congr_of_mem (fun r hr => d.coframe r hr a 0) ht

/-- A single transverse equation suffices, without assumptions on how
the other packets were chosen. -/
theorem linear_relay (d : Frame T L K H U X k) (V F : VP T k) (p : SP T k)
    (hv : d.op.average V = 0) (hf : d.op.average F = 0)
    (htrans : ∀ t ∈ I(T), ∀ a θ, ⟪d.κ.val.val.val (t,a,0), V.val.val.val (t,a,θ)⟫_ℝ = 0)
    (hp : ∀ t ∈ I(T), ∀ a, phaseMean (fun θ => p.val.val.val (t,a,θ)) = 0)
    (hmom : d.op.material V + d.op.phaseGrad p = F)
    {h : ℝ} (hh : 0 < h) (n : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < β t)
    {B : ℝ} (hCoeff : WaveRelayCoefficientBudget L⁻¹ 1 n B
      (fun (t : Icc t₀ T) a => d.G.val.val.val (t,a,0))
      (fun (t : Icc t₀ T) a => d.M.val.val.val (t,a,0))
      (fun (t : Icc t₀ T) a => h • d.κ.val.val.val (t,a,0))) :
    let W := fun j => amplitudeSeminorm (k := k) (E := Vec3) False L⁻¹ 1 j
      d.bg.pos ht₀ htT β hβ hpos
    W n (d.op.material (d.solvers.complete V) + d.op.labelGrad p) ≤
      waveRelayOrderConstant n * B^2 * h * (W (n+1) V + W (n+1) F) := by
  intro W
  let R := d.op.material (d.solvers.complete V) + d.op.labelGrad p
  have he (t : ℝ) (ht : t ∈ Icc t₀ T) (x : Vec3 × ℝ) :
      R.val.val.val (t,x) = waveRelayAt d.G d.M d.κ V F t x :=
    material_complete_add_labelGrad_apply_relay_of_momentum d.bg.pos d.G d.M d.κ V F p
      d.independent (strain_independent d.osc) d.osc.covector_independent
      d.osc.covector_ne_zero hv (coframe_derivative d)
      (fun _ hr a => base_derivative d.osc hr a) htrans hp hmom (Icc_subset_Icc_left ht₀ ht) x
  have hL := zero_lt_one.trans_le d.bg.freq
  have hcoeff' : WaveRelayCoefficientBudget L⁻¹ 1 n B
      (fun (t : Icc t₀ T) a => d.G.val.val.val (t,a,0))
      (fun (t : Icc t₀ T) a => d.M.val.val.val (t,a,0))
      (fun (t : Icc t₀ T) a => (h⁻¹)⁻¹ • d.κ.val.val.val (t,a,0)) := by
    simpa only [inv_inv] using hCoeff
  have hb := boundedWeightSeminorm_waveRelay_le_of_eval d.bg.pos d.G d.M d.κ V F R
    L⁻¹ 1 (inv_ne_zero hL.ne') n (inv_pos.mpr hh) (Icc_subset_Icc_left ht₀)
    (fun t => (β t)⁻¹)
    (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hβ hpos).choose_spec
    hv hf he hcoeff'
  rw [inv_inv] at hb
  exact hb

/-- The same coefficient data control the completion alone, with one
label derivative and a factor h. -/
theorem completion_bound (d : Frame T L K H U X k) (V : VP T k)
    (hv : d.op.average V = 0)
    {h : ℝ} (hh : 0 < h) (n : ℕ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < β t)
    {B : ℝ} (hCoeff : WaveRelayCoefficientBudget L⁻¹ 1 n B
      (fun (t : Icc t₀ T) a => d.G.val.val.val (t,a,0))
      (fun (t : Icc t₀ T) a => d.M.val.val.val (t,a,0))
      (fun (t : Icc t₀ T) a => h • d.κ.val.val.val (t,a,0))) :
    let W := fun j => amplitudeSeminorm (k := k) (E := Vec3) False L⁻¹ 1 j
      d.bg.pos ht₀ htT β hβ hpos
    W n (d.solvers.complete V) ≤
      (waveRelayOrderConstant n / 3) * B^2 * h * W (n+1) V := by
  intro W
  have hL := zero_lt_one.trans_le d.bg.freq
  have hp : HierarchyRelayCoefficientJets L⁻¹ 1 (n+1) B
      (fun (t : Icc t₀ T) a => hierarchyRelayPotentialCoefficient
        ((h⁻¹)⁻¹ • d.κ.val.val.val (t,a,0))) := by simpa only [inv_inv] using hCoeff.potential
  have hb := boundedWeightSeminorm_complete_le d.bg.pos d.G d.κ V d.independent
    d.osc.covector_independent d.osc.covector_ne_zero hv (Icc_subset_Icc_left ht₀)
    (fun t => (β t)⁻¹)
    (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hβ hpos).choose_spec
    L⁻¹ 1 (inv_ne_zero hL.ne') n (inv_pos.mpr hh) hCoeff.curl hp
  rw [inv_inv] at hb
  refine hb.trans_eq ?_
  unfold waveRelayOrderConstant
  congr 3
  ring

end
end FractalPaper.Transverse
