import FractalPaper.BranchWave
import FractalPaper.StressPackets

/-! Quantitative solve on one packet. The label scale is 1/L and the
angle derivative is unweighted. The estimate uses β of this packet
alone, including at the edges of its support. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h : ℝ} {n : ℕ}

namespace Series
variable (s : Series T L K H U X k) (c : Cover ι)

structure Active (τ : ℝ) : Prop where
  start : 0 ≤ τ
  stop : τ < T
  seedV : EqOn s.seed.V.val.val.val 0 (hierarchyInactiveRegion T τ (⋃ i, c.S i))
  seedP : EqOn s.seed.p.val.val.val 0 (hierarchyInactiveRegion T τ (⋃ i, c.S i))

variable (a : s.Active c τ) (hn : n ∈ Finset.Icc 2 s.N)

include a hn in
theorem inactive : EqOn (s.transverse n).val.val.val 0
    (hierarchyInactiveRegion T τ (⋃ i, c.S i)) :=
  (s.support_and_tail (isClosed_iUnion_of_finite c.closed) a.seedV a.seedP).2.1 n hn

include a hn in
theorem supported : c.Supported (s.transverse n) :=
  fun t ht x θ hx => s.inactive c a hn (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inr hx⟩

/-- Fixed-plane data for ABC's word estimate. The stability and
positive-order generator bounds are needed only on S. -/
structure Control (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set Vec3) (τ h : ℝ) (r : ℕ) where
  β : ℝ → ℝ
  δ : ℝ → ℝ
  cont : ContinuousOn β (Icc τ T)
  pos : ∀ t ∈ Icc τ T, 0 < β t
  deriv : ∀ t ∈ Icc τ T, HasDerivWithinAt β (δ t) (Icc τ T) t
  contδ : ContinuousOn δ (Icc τ T)
  J : ℝ → Vec3 → E →L[ℝ] Vec3
  R : ℝ → Vec3 → Vec3 →L[ℝ] E
  smoothJ : ContDiffOn ℝ ∞ (Function.uncurry J) (Icc τ T ×ˢ univ)
  smoothR : ContDiffOn ℝ ∞ (Function.uncurry R) (Icc τ T ×ˢ univ)
  evolution : ∀ x t, t ∈ Icc τ T →
    HasDerivWithinAt (fun u => J u x) ((s.d.osc.strain t x).comp (J t x)) (Icc τ T) t
  left : ∀ x t, t ∈ Icc τ T → (R t x).comp (J t x) = .id ℝ E
  right : ∀ x t, t ∈ Icc τ T → (J t x).comp (R t x) =
    oscillatoryTransverseProjection (s.d.osc.covector t x)
  B : ℝ
  C : ℝ
  CJ : ℝ
  CR : ℝ
  CA : ℝ
  CB : ℝ
  stableSize : 0 ≤ B
  coefficientSize : 0 ≤ C
  frameJ : HierarchyRelayWordBound L⁻¹ 1 r CJ (fun (t : Icc τ T) p => J t p.1)
  frameR : HierarchyRelayWordBound L⁻¹ 1 r CR (fun (t : Icc τ T) p => R t p.1)
  pressureA : HierarchyRelayWordBound L⁻¹ 1 r CA (fun (t : Icc τ T) p =>
    hierarchyRelayPressureAmplitudeCoefficient (s.d.osc.strain t p.1)
      (h • s.d.osc.covector t p.1))
  pressureB : HierarchyRelayWordBound L⁻¹ 1 r CB (fun (t : Icc τ T) p =>
    hierarchyRelayPressureSourceCoefficient (h • s.d.osc.covector t p.1))
  stable : ∀ p : Vec3 × ℝ, p.1 ∈ S → ∀ y : ℝ → E,
    (∀ u ∈ Icc τ T, HasDerivWithinAt y
      (fixedTransverseGenerator (s.d.osc.strain u p.1) (J u p.1) (R u p.1) (y u)) (Icc τ T) u) →
    ∀ u ∈ Icc τ T, ∀ v ∈ Icc u T, ‖y v‖ / β v ≤ B * (‖y u‖ / β u)
  generator : ∀ w ∈ hierarchyAdmissibleWords (Fin 4) r, w ≠ [] →
    ∀ p : Vec3 × ℝ, p.1 ∈ S → ∀ t ∈ Icc τ T,
    ‖phaseOperatorWord (hierarchyMixedDirection L⁻¹ 1) w
      (fun z => fixedTransverseGenerator (s.d.osc.strain t z.1) (J t z.1) (R t z.1)) p‖ ≤ C

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Apply the inverse to the restriction of the selected transverse
source. By wave_eq and wave_sum, this controls precisely the corresponding
piece of the original velocity and pressure. -/
theorem oscillatory_step (hh : 0 < h) (i : ι) (d : s.Control E (c.S i) τ h (order s.N n)) :
    let r := order s.N n
    let V := amplitudeSeminorm (E := Vec3) (k := k) False L⁻¹ 1 r
      s.d.bg.pos a.start a.stop.le d.β d.cont d.pos
    let P := amplitudeSeminorm (E := ℝ) (k := k) False L⁻¹ 1 r
      s.d.bg.pos a.start a.stop.le d.β d.cont d.pos
    let f := s.piece c (s.supported c a hn) i
    let o := (s.wave c hn (s.supported c a hn) i).output
    V o.V + h⁻¹ * P o.p ≤ transverseSolveNormConstant r (T-τ) d.B (d.B*(T-τ)*d.C)
      d.CJ d.CR d.CA d.CB * V f := by
  have hf := s.supported c a hn
  refine (s.wave c hn hf i).norm_bound s.d.osc (c.split_centered i s.d _ hf
    (s.centered_transverse hn)) a.start a.stop (c.closed i) ?_ d.cont d.pos d.deriv d.contδ
    d.smoothJ d.smoothR d.evolution d.left d.right (inv_pos.mpr hh)
    d.stableSize d.coefficientSize le_rfl ?_ d.frameJ d.frameR
    (by simpa only [inv_inv] using d.pressureA) (by simpa only [inv_inv] using d.pressureB)
    d.stable d.generator
  · intro t ht x θ hx
    by_cases hz : x ∈ c.S i
    · exact (c.on_label i hz _ t θ).trans (s.inactive c a hn (x := (t,x,θ))
        ⟨⟨ht,mem_univ _⟩,.inl (hx.resolve_right (not_not.mpr hz))⟩)
    exact s.piece_zero c hf hz t θ
  · intro x t ht
    have hu : t ∈ I(T) := ⟨a.start.trans ht.1,ht.2⟩
    rw [← s.d.osc.covector_value (t,x,0) ⟨hu,mem_univ _⟩]
    exact s.d.osc.covector_ne_zero t hu x

end Series
end
end FractalPaper.Branch
