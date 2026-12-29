import FractalPaper.StrainBudget
import FractalPaper.StrainLedger
import FractalPaper.SliceClock

/-! The size of the maximal vorticity at both ends of a generation, and the
change of variables to physical time. -/

open Set MeasureTheory Filter TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

namespace Slab
variable {q : ℝ} {j : ℕ} {V : Type} {b κ : V → ℝ} {z w : V → ℝ → ℝ} {W S : ℝ → ℝ} {x : ℝ}
  (h : Slab q j b κ z w W S)
include h

theorem amplitude_mem (v : V) (hx : x ∈ Icc 0 (lag q j)) :
    transferSpeed (M q j) (b v)*x ∈ Icc 0 (effective q j (b v) (κ v)/κ v+1) :=
  ⟨mul_nonneg (h.speed_pos v).le hx.1,
    (mul_le_mul_of_nonneg_left hx.2 (h.speed_pos v).le).trans (h.long v)⟩

/-- At its start the vorticity is of the size of the parent generation. -/
theorem launch : W 0 ≤ 5*M q j := by
  have hM : 0 < M q j := Real.exp_pos _
  have hl := lag_pos h.large j
  have h₀ : (0:ℝ) ∈ Icc 0 (lag q j) := ⟨le_rfl,hl.le⟩
  rcases h.lower 0 h₀ with e | ⟨v,g,_,h₁,h₂,_⟩
  · linarith only [e,hM]
  have hs := start_pos q j
  have mono := frozen_monotone (h.frozen v) (h.amplitude_mem v h₀)
    (h.amplitude_mem v ⟨hs.le,start_lag h.large j⟩)
    (mul_le_mul_of_nonneg_left hs.le (h.speed_pos v).le)
  have hz := (h.frozen v).pos _ (h.amplitude_mem v ⟨hl.le,le_rfl⟩)
  have h₃ := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right mono hz.le)
    (Real.exp_pos (sigma q (j+1))).le).trans (h.start_strength v)
  have small : Real.exp (-(1/(10*root q j))) ≤ 1/2 := by
    have hr := root_pos q j
    have h₄ : 1 ≤ 1/(10*root q j) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [root_small h.large j]
    rw [Real.exp_neg]
    have h₅ := Real.add_one_le_exp (1/(10*root q j))
    exact (inv_anti₀ zero_lt_two (by linarith only [h₅,h₄])).trans_eq (one_div _).symm
  have h₅ : g ≤ 2*M q j := by
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₃ (by have := loss_pos q j; positivity)).trans ?_)
    have h₆ : 1+4*loss q j ≤ 2 := by linarith only [loss_small h.large j]
    have h₇ := mul_le_mul h₆ (mul_le_mul_of_nonneg_left small hM.le) (by positivity) zero_le_two
    linarith only [h₇]
  linarith only [(abs_le.mp h₂).2,h₅,hM]

theorem next_large : M q j ≤ M q (j+1) := by
  have := gain_large h.large j
  unfold gain at this
  exact Real.exp_le_exp.mpr (by linarith only [this])

/-- During a generation the vorticity is at most of its final size. -/
theorem ceiling (hx : x ∈ Icc 0 (lag q j)) : W x ≤ 4*M q (j+1) := by
  have hM : 0 < M q j := Real.exp_pos _
  have hM' : 0 < M q (j+1) := Real.exp_pos _
  have hl := lag_pos h.large j
  have hn := h.next_large
  rcases h.lower x hx with e | ⟨v,g,_,h₁,h₂,_⟩
  · linarith only [e,hn,hM]
  have mono := frozen_monotone (h.frozen v) (h.amplitude_mem v hx)
    (h.amplitude_mem v ⟨hl.le,le_rfl⟩) (mul_le_mul_of_nonneg_left hx.2 (h.speed_pos v).le)
  have hz := (h.frozen v).pos _ (h.amplitude_mem v ⟨hl.le,le_rfl⟩)
  have h₃ := (mul_le_mul_of_nonneg_left ((div_le_one hz).mpr mono) hM'.le)
  have h₄ : g ≤ 2*M q (j+1) := by
    have := loss_pos q j
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_)
    have h₆ : 1+4*loss q j ≤ 2 := by linarith only [loss_small h.large j]
    linarith only [mul_le_mul_of_nonneg_right h₆ hM'.le]
  linarith only [(abs_le.mp h₂).2,h₄,hn]

end Slab

section Scaling
variable {T l : ℝ} {u : Velocity} {P : Pressure}

theorem top_smul {g : Vec3 → Vec3} (hg : Continuous g) (hp : SpatiallyPeriodic g) (hl : 0 ≤ l) :
    Persist.top (fun x => l • g x) = l*Persist.top g := by
  have at' {f : Vec3 → Vec3} (hf : Continuous f) : ∃ y, Persist.top f = ‖f y‖ := by
    obtain ⟨z,_,e⟩ := (isCompact_centeredCell.image hf.norm).sSup_mem
      ⟨_,mem_image_of_mem _ (show (0 : Vec3) ∈ centeredCell by intro i; simp)⟩
    exact ⟨z,e.symm⟩
  have hc : Continuous fun x => l • g x := hg.const_smul l
  have hp' : SpatiallyPeriodic fun x => l • g x := fun n x => congrArg (l • ·) (hp n x)
  have norm (y : Vec3) : ‖l • g y‖ = l*‖g y‖ := by rw [norm_smul,Real.norm_of_nonneg hl]
  apply le_antisymm
  · obtain ⟨y,hy⟩ := at' hc
    rw [hy,norm]
    exact mul_le_mul_of_nonneg_left (Persist.norm_le_top hg hp y) hl
  · obtain ⟨y,hy⟩ := at' hg
    rw [hy,← norm]
    exact Persist.norm_le_top hc hp' y

theorem physical_curl (l : ℝ) (v : Velocity) (r : ℝ) (hv : ContDiff ℝ ∞ (v (r/l))) :
    curl (physicalVelocity l v r) = fun x => l⁻¹ • curl (v (r/l)) x := by
  funext x
  change curlOfDerivative (fderiv ℝ (l⁻¹ • v (r/l)) x) = _
  rw [fderiv_const_smul (hv.differentiable (by simp) x),curlOfDerivative_smul]
  rfl

theorem physical_time (hl : 0 < l) {s : ℝ} (hs : s ∈ Ico 0 T) : l*s ∈ Ico 0 (l*T) ∧ l*s/l = s :=
  ⟨⟨mul_nonneg hl.le hs.1,mul_lt_mul_of_pos_left hs.2 hl⟩,mul_div_cancel_left₀ _ hl.ne'⟩

/-- The two maxima in physical units. -/
theorem physical_scale (h : IsEulerSolution T u P) (hl : 0 < l) {s : ℝ} (hs : s ∈ Ico 0 T)
    (h' : IsEulerSolution (l*T) (physicalVelocity l u) (physicalPressure l P)) :
    vorticityScale (physicalVelocity l u) (l*s) =
      Real.exp 1 + l⁻¹*Persist.top (curl (u s)) := by
  obtain ⟨ht,e⟩ := physical_time hl hs
  have hv := h.contDiff_velocity_slice hs
  rw [scale_top h' ht,physical_curl l u (l*s) (by rwa [e]),e,
    top_smul (Persist.curl_smooth hv).continuous
      (spatiallyPeriodic_curl (h.periodic_velocity s hs)) (inv_pos.mpr hl).le]

theorem physical_stretching (h : IsEulerSolution T u P) (hl : 0 < l) {s : ℝ} (hs : s ∈ Ico 0 T)
    (h' : IsEulerSolution (l*T) (physicalVelocity l u) (physicalPressure l P)) :
    stretching (physicalVelocity l u) (l*s) =
      l⁻¹*l⁻¹*Persist.top (Persist.stretch (u s)) := by
  obtain ⟨ht,e⟩ := physical_time hl hs
  have hv := h.contDiff_velocity_slice hs
  have eq : Persist.stretch (physicalVelocity l u (l*s)) =
      fun x => (l⁻¹*l⁻¹) • Persist.stretch (u s) x := by
    funext x
    unfold Persist.stretch
    rw [physical_curl l u (l*s) (by rwa [e]),e]
    change fderiv ℝ (l⁻¹ • u (l*s/l)) x _ = _
    rw [e,fderiv_const_smul (hv.differentiable (by simp) x),smul_apply,
      map_smul,smul_smul]
  rw [stretching_top h' ht,eq,top_smul (Persist.stretch_continuous hv)
    (Persist.stretch_periodic hv (h.periodic_velocity s hs))
    (mul_pos (inv_pos.mpr hl) (inv_pos.mpr hl)).le]

/-- The normalized stretching in both units. -/
theorem physical_rate (h : IsEulerSolution T u P) (hl : 0 < l) {s : ℝ} (hs : s ∈ Ico 0 T)
    (h' : IsEulerSolution (l*T) (physicalVelocity l u) (physicalPressure l P)) :
    l*rate (physicalVelocity l u) (l*s) = Persist.top (Persist.stretch (u s))/
      (Persist.top (curl (u s)) + Real.exp 1*l) := by
  unfold rate
  rw [physical_scale h hl hs h',physical_stretching h hl hs h']
  have : Real.exp 1 + l⁻¹*Persist.top (curl (u s)) =
      l⁻¹*(Persist.top (curl (u s)) + Real.exp 1*l) := by field_simp; ring
  rw [this,mul_assoc l⁻¹,mul_div_mul_left _ _ (inv_pos.mpr hl).ne',← mul_div_assoc,
    ← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]

end Scaling

end
end FractalPaper.Strain
