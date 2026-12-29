import FractalPaper.BranchCarrier
import FractalPaper.CarrierWave
import FractalPaper.ControlArc

/-! Slow spatial terms in the first velocity and pressure profiles.
The phase is already in physical coordinates. The mixed pressure
derivative uses its first two derivatives, each costing only one
inverse power of h. -/

open Set TorusEuler
open scoped ContDiff

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 850000

variable {T L K H t M h D E : ℝ} {U : Velocity} {X : ℝ → Velocity}
variable {A : Vec3 → Vec3} {q φ : Vec3 → ℝ}

def readoutPrice (K D E : ℝ) := changeCost 2 K * E * (1 + 3*D)

theorem readoutPrice_nonneg (hk : 1 ≤ K) (hd : 0 ≤ D) (he : 0 ≤ E) :
    0 ≤ readoutPrice K D E := by
  have hc := changeCost_pos 2 hk
  unfold readoutPrice
  positivity

theorem readoutPrice_growth {d e : ℝ → ℝ} (hd : PolyGrowth d) (he : PolyGrowth e) :
    PolyGrowth (fun K => readoutPrice K (d K) (e K)) := by
  have hr : PolyGrowth (rate 2) :=
    (PolyGrowth.const (Bernstein.C (2+1))).mul PolyGrowth.id
  have hf : PolyGrowth (flowCost 2) :=
    (PolyGrowth.const (FlowJets.C (2+1))).mul (hr.pow (9*(2+1)))
  have hc : PolyGrowth (changeCost 2) := (PolyGrowth.const (FlowBounds.C 2)).mul (hf.pow 2)
  exact (hc.mul he).mul ((PolyGrowth.const 1).add ((PolyGrowth.const 3).mul hd))

private theorem pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec3 → F} {B : ℝ} (bg : Background T L K H U X) (ht : t ∈ Icc 0 T)
    (cf : ContDiff ℝ ∞ f) (hf : Weighted 2 L B f) :
    Weighted 2 L (changeCost 2 K * B) (f ∘ X t 0) :=
  hf.coord_comp (zero_le_one.trans bg.freq) (flowCost_one 2 bg.size) cf
    (Stress.inverse_smooth bg ht)
    (fun j hj hjm => bg.transition 2 ht (left_mem_Icc.mpr bg.pos.le) j hj (by omega))

private theorem unit_amplitude (hm : 1 ≤ M) (θ : ℝ) : |(Carrier.wave hm).f θ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (Carrier.amplitude hm θ).trans (by linarith [Carrier.width_le hm])

theorem slowV (bg : Background T L K H U X) (ht : t ∈ Icc 0 T)
    (hm : 1 ≤ M) (hh : 0 < h) (hd : 0 ≤ D) (he : 0 ≤ E)
    (cA : ContDiff ℝ ∞ A) (hA : Weighted 2 L (E*h) A) (φ : Vec3 → ℝ) (x : Vec3) :
    |(Carrier.wave hm).f (φ x)| * ‖fderiv ℝ (A ∘ X t 0) x‖ ≤
      readoutPrice K D E * (h*L^4) := by
  have hc := changeCost_pos 2 bg.size
  have w := pullback bg ht cA hA 1 (by decide) x
  rw [norm_iteratedFDeriv_one,pow_one] at w
  refine ((mul_le_of_le_one_left (norm_nonneg _) (unit_amplitude hm _)).trans w).trans ?_
  rw [← mul_assoc, mul_assoc (changeCost 2 K * E)]
  exact mul_le_mul (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity : 0 ≤ 3 * D)))
    (mul_le_mul_of_nonneg_left (le_self_pow₀ bg.freq (by decide : 4 ≠ 0)) hh.le)
    (mul_nonneg hh.le (zero_le_one.trans bg.freq)) (readoutPrice_nonneg bg.size hd he)

private theorem mixed_bound {B : ℝ} {b : Vec3 → ℝ}
    (hm : 1 ≤ M) (hl : 0 ≤ L) (cb : ContDiff ℝ ∞ b) (hb : Weighted 2 L B b)
    (cφ : ContDiff ℝ ∞ φ) (hφ : Weighted 1 L D (fderiv ℝ φ)) (x : Vec3) :
    Polarization.mixed (Carrier.wave hm) φ b x ≤ B * L^2 + 3*B*D*L := by
  have cf : |(Carrier.wave hm).F (φ x)| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (Carrier.pressure hm _).trans (Carrier.width_le hm)
  have wf := unit_amplitude hm (φ x)
  have wg : Weighted 1 L D (gradient φ) := by
    intro n hn y
    change ‖iteratedFDeriv ℝ n ((InnerProductSpace.toDual ℝ Vec3).symm ∘ fderiv ℝ φ) y‖ ≤ _
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
    exact hφ n hn y
  have cg : ContDiff ℝ ∞ (gradient φ) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (cφ.fderiv_right (by simp))
  have wp := wsmul (hb.lower_order (by decide : 1 ≤ 2)) wg hl cb cg
  have hp : ‖gradient φ x‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using wg 0 (by decide) x
  have h₁ : ‖gradient b x‖ ≤ B * L := by
    simpa only [gradient,LinearIsometryEquiv.norm_map,norm_iteratedFDeriv_one,pow_one]
      using hb 1 (by decide) x
  have h₂ : ‖fderiv ℝ (gradient b) x‖ ≤ B * L^2 := by
    change ‖fderiv ℝ ((InnerProductSpace.toDual ℝ Vec3).symm ∘ fderiv ℝ b) x‖ ≤ _
    rw [← norm_iteratedFDeriv_one,LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_fderiv]
    exact hb 2 le_rfl x
  have h₃ : ‖fderiv ℝ (b • gradient φ) x‖ ≤ 2^1 * B * D * L := by
    have w := wp 1 le_rfl x
    rw [norm_iteratedFDeriv_one,pow_one,pow_one] at w
    rw [pow_one]
    exact w
  unfold Polarization.mixed
  exact (add_le_add (add_le_add
    ((mul_le_of_le_one_left (norm_nonneg _) cf).trans h₂)
    ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) wf).trans
      (mul_le_mul h₁ hp (norm_nonneg _) ((norm_nonneg _).trans h₁))))
    ((mul_le_of_le_one_left (norm_nonneg _) wf).trans h₃)).trans_eq (by ring)

theorem slowP (bg : Background T L K H U X) (ht : t ∈ Icc 0 T)
    (hm : 1 ≤ M) (hh : 0 < h) (hd : 0 ≤ D) (he : 0 ≤ E)
    (cq : ContDiff ℝ ∞ q) (hq : Weighted 2 L (E*h^2) q)
    (cφ : ContDiff ℝ ∞ φ) (hφ : Weighted 1 L (D*h⁻¹) (fderiv ℝ φ)) (x : Vec3) :
    Polarization.mixed (Carrier.wave hm) φ (q ∘ X t 0) x ≤
      readoutPrice K D E * (h*L + h^2*L^2) := by
  have hl := zero_le_one.trans bg.freq
  have hc := changeCost_pos 2 bg.size
  refine (mixed_bound hm hl (cq.comp (Stress.inverse_smooth bg ht))
    (pullback bg ht cq hq) cφ hφ x).trans ?_
  unfold readoutPrice
  calc
    _ = changeCost 2 K * E * (h^2*L^2 + 3*D*(h*L)) := by field_simp
    _ ≤ _ := by
      rw [mul_assoc (changeCost 2 K * E)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_nonneg hh.le hl,
        show 0 ≤ 3*D*(h^2*L^2) by positivity]

end
end FractalPaper.Control.Seed
