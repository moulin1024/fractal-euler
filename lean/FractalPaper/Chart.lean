import FractalPaper.Period
import FractalPaper.Background

/-! Physical fields on a torus of side c. Frequency k is the integer
Fourier index. The normalized integral in x is computed in the chart x = c y.
The derivative bounds in Input are in physical coordinates. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

namespace Period

open UnitAddTorus

variable {c K : ℝ} {U f : Velocity} {X : ℝ → Velocity}

structure Input (c T Λ K H : ℝ) (U : Velocity) (X : ℝ → Velocity) : Prop where
  pos : 0 < T
  short : T ≤ 1
  freq : 1 ≤ Λ
  size : 1 ≤ K
  small : H * T^2 ≤ 1
  flow : IsLabelFlowOn U X I(T)
  smooth : Regular T U
  per : ∀ t ∈ I(T), periodic c (U t)
  div : ∀ t ∈ I(T), ∀ x, divergence (U t) x = 0
  band : ∀ t ∈ I(T), ∀ k, Λ < ‖latticeVector k‖ →
    (∫ y in centeredCell, fourierMode (-k) y • periodicComplexifyVector (U t (c • y))) = 0
  grad : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (U t) x‖ ≤ K
  forward : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ K
  backward : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X t 0) x‖ ≤ K
  upper : ∀ t ∈ I(T), ∀ a w,
    ⟪endpointHessian (fderiv ℝ (U t) (X 0 t a))
      (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t) w, w⟫_ℝ ≤ H * ‖w‖ ^ 2

def unit (c : ℝ) (u : Velocity) : Velocity := fun t x => c⁻¹ • u t (c • x)

theorem scale_unit (hc : 0 < c) (u : Velocity) : scale c (unit c u) = u := by
  funext t x
  simp only [scale, unit, smul_inv_smul₀ hc.ne']

theorem unit_regular (c : ℝ) (hu : Regular T U) : Regular T (unit c U) :=
  (hu.comp (contDiffOn_fst.prodMk (contDiffOn_snd.const_smul c))
    (fun _ hz => ⟨hz.1, mem_univ _⟩)).const_smul c⁻¹

theorem unit_periodic {t : ℝ} (hp : periodic c (U t)) :
    SpatiallyPeriodic (unit c U t) := by
  intro n x
  simp only [unit, smul_add, hp n]

theorem unit_deriv (hc : 0 < c) (u : Velocity) (t : ℝ) (x : Vec3) :
    fderiv ℝ (unit c u t) x = fderiv ℝ (u t) (c • x) := by
  change fderiv ℝ (c⁻¹ • (fun y => u t (c • y))) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, inv_smul_smul₀ hc.ne']

theorem unit_flow (hc : 0 < c) (h : IsLabelFlowOn U X I(T)) :
    IsLabelFlowOn (unit c U) (fun s => unit c (X s)) I(T) where
  initial s hs a := by rw [unit, h.initial s hs, inv_smul_smul₀ hc.ne']
  trajectory s hs a t ht := by
    change HasDerivWithinAt (fun r => c⁻¹ • X s r (c • a))
      (c⁻¹ • U t (c • c⁻¹ • X s t (c • a))) I(T) t
    rw [smul_inv_smul₀ hc.ne']
    exact (h.trajectory s hs (c • a) t ht).const_smul c⁻¹

theorem Input.to_unit (h : Input c T Λ K H U X) (hc : 1 ≤ c) :
    Background T (c*Λ) K H (unit c U) (fun s => unit c (X s)) where
  pos := h.pos
  short := h.short
  freq := one_le_mul_of_one_le_of_one_le hc h.freq
  size := h.size
  small := h.small
  flow := unit_flow (one_pos.trans_le hc) h.flow
  smooth := unit_regular c h.smooth
  periodic t ht := unit_periodic (h.per t ht)
  div t ht x := by
    rw [divergence, unit_deriv (one_pos.trans_le hc)]
    exact h.div t ht _
  band t ht k hk := by
    have e := h.band t ht k ((le_mul_of_one_le_left (zero_le_one.trans h.freq) hc).trans_lt hk)
    simp only [unit, map_smul, smul_comm (fourierMode (-k) _ : ℂ) c⁻¹]
    rw [integral_smul, e, smul_zero]
  grad t ht x := by rw [unit_deriv (one_pos.trans_le hc)]; exact h.grad t ht _
  forward t ht x := by rw [unit_deriv (one_pos.trans_le hc)]; exact h.forward t ht _
  backward t ht x := by rw [unit_deriv (one_pos.trans_le hc)]; exact h.backward t ht _
  upper t ht a w := by
    have hc' := one_pos.trans_le hc
    have e (r : ℝ) : fderiv ℝ (unit c U r) (unit c (X 0) r a) =
        fderiv ℝ (U r) (X 0 r (c • a)) := by
      rw [unit_deriv hc', unit, smul_inv_smul₀ hc'.ne']
    simp only [e]
    exact h.upper t ht _ w

end Period

end
end FractalPaper.Endpoint
