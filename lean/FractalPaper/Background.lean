import FractalPaper.LabelBounds
import FractalPaper.TransportBounds
import FractalPaper.FlowJets
import FractalPaper.Bernstein
import FractalPaper.ParentData
import FractalPaper.Uniform

/-! The background assumptions involve only first derivatives of the flow
and the velocity, a frequency cutoff, and an upper curvature bound. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

open UnitAddTorus

variable {K : ℝ} {U f : Velocity} {X : ℝ → Velocity}

/-- Physical background from the fixed endpoint lemma. Λ denotes the cutoff,
K simultaneously controls the three first-order norms. -/
structure Background (T Λ K H : ℝ) (U : Velocity) (X : ℝ → Velocity) : Prop where
  pos : 0 < T
  short : T ≤ 1
  freq : 1 ≤ Λ
  size : 1 ≤ K
  small : H * T^2 ≤ 1
  flow : IsLabelFlowOn U X I(T)
  smooth : Regular T U
  periodic : ∀ t ∈ I(T), SpatiallyPeriodic (U t)
  div : ∀ t ∈ I(T), ∀ x, divergence (U t) x = 0
  band : ∀ t ∈ I(T), ∀ k, Λ < ‖latticeVector k‖ →
    (∫ x in centeredCell, fourierMode (-k) x • periodicComplexifyVector (U t x)) = 0
  grad : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (U t) x‖ ≤ K
  forward : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ K
  backward : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X t 0) x‖ ≤ K
  upper : ∀ t ∈ I(T), ∀ a w,
    ⟪endpointHessian (fderiv ℝ (U t) (X 0 t a))
      (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) I(T) t) w, w⟫_ℝ ≤ H * ‖w‖ ^ 2

def rate (m : ℕ) (K : ℝ) := Bernstein.C (m+1) * K

def flowCost (m : ℕ) (K : ℝ) := FlowJets.C (m+1) * rate m K ^ (9*(m+1))

def changeCost (m : ℕ) (K : ℝ) := FlowBounds.C m * flowCost m K ^ m

def parentCost (m : ℕ) (K : ℝ) := flowCost m K + changeCost m K * rate m K

theorem le_rate (m : ℕ) (hK : 1 ≤ K) : K ≤ rate m K :=
  le_mul_of_one_le_left (zero_le_one.trans hK) (Bernstein.one_le_C _)

theorem flowCost_one (m : ℕ) (hK : 1 ≤ K) : 1 ≤ flowCost m K :=
  one_le_mul_of_one_le_of_one_le (FlowJets.C_ge_one _) (one_le_pow₀ (hK.trans (le_rate m hK)))

theorem changeCost_pos (m : ℕ) (hK : 1 ≤ K) : 0 < changeCost m K :=
  mul_pos (FlowBounds.C_pos _) (pow_pos (one_pos.trans_le (flowCost_one m hK)) _)

theorem flow_le_parent (m : ℕ) (hK : 1 ≤ K) : flowCost m K ≤ parentCost m K :=
  le_add_of_nonneg_right (mul_nonneg (changeCost_pos m hK).le
    (zero_le_one.trans (hK.trans (le_rate m hK))))

theorem parentCost_one (m : ℕ) (hK : 1 ≤ K) : 1 ≤ parentCost m K :=
  (flowCost_one m hK).trans (flow_le_parent m hK)

def carried (X : ℝ → Velocity) (f : Velocity) : Velocity := fun t => f t ∘ X 0 t

namespace Background
variable (h : Background T Λ K H U X)
include h

theorem gradient_bound (m : ℕ) {t : ℝ} (ht : t ∈ I(T)) :
    Weighted m Λ (rate m K) (fderiv ℝ (U t)) :=
  Bernstein.gradient_estimate_of_periodic h.freq (atTime h.smooth ht).continuous
    (h.periodic t ht) (h.band t ht) (h.grad t ht) m

theorem transition (m : ℕ) {s t : ℝ} (hs : s ∈ I(T)) (ht : t ∈ I(T))
    (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m+1) (x : Vec3) :
    ‖iteratedFDeriv ℝ j (X s t) x‖ ≤ flowCost m K * Λ^(j-1) := by
  have hr := le_rate m h.size
  exact FlowJets.bound h.pos h.short h.freq (h.size.trans hr) h.flow h.smooth h.periodic
    (fun u hu y => (h.forward u hu y).trans hr)
    (fun u hu y => (h.backward u hu y).trans hr)
    (fun i hi him u hu y => Bernstein.estimate_of_periodic h.freq
      (atTime h.smooth hu).continuous (h.periodic u hu) (h.band u hu) (h.grad u hu)
      (m+1) i (by omega) him y) hs ht j hj hjm x

theorem carry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Vec3 → E} {t : ℝ} (ht : t ∈ I(T)) (hu : ContDiff ℝ ∞ u)
    (hu' : Weighted m Λ B u) :
    Weighted m Λ (changeCost m K * B) (u ∘ X 0 t) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr h.pos.le
  exact hu'.coord_comp (zero_le_one.trans h.freq) (flowCost_one m h.size) hu
    (FlowJets.smooth_transition h.pos h.flow h.smooth h.periodic h₀ ht)
    (fun j hj hjm => h.transition m h₀ ht j hj (by omega))

theorem prepare {p : Data T K K H}
    (hF : ∀ t ∈ I(T), ∀ a, p.F (t,toUnitTorus a) = fderiv ℝ (X 0 t) a)
    (hM : ∀ t ∈ I(T), ∀ a, p.M (t,toUnitTorus a) = fderiv ℝ (U t) (X 0 t a))
    (m : ℕ) {t : ℝ} (ht : t ∈ I(T)) :
    Weighted m Λ (parentCost m K) (deform p t) ∧
    Weighted m Λ (parentCost m K) (strain p t) ∧
    ∀ j, 1 ≤ j → j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j (X t 0) x‖ ≤ parentCost m K * Λ^(j-1) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr h.pos.le
  have hl := zero_le_one.trans h.freq
  have hp := flow_le_parent m h.size
  refine ⟨?_, ?_, fun j hj hjm x => ?_⟩
  · rw [show deform p t = fderiv ℝ (X 0 t) from funext (hF t ht)]
    refine Weighted.mono ?_ hl hp
    intro i hi x
    rw [norm_iteratedFDeriv_fderiv]
    exact h.transition m h₀ ht (i+1) (by omega) (by omega) x
  · rw [show strain p t = fderiv ℝ (U t) ∘ X 0 t from funext (hM t ht)]
    exact (h.carry ht ((atTime h.smooth ht).fderiv_right (by simp))
      (h.gradient_bound m ht)).mono hl (le_add_of_nonneg_left (zero_le_one.trans
        (flowCost_one m h.size)))
  · exact (h.transition m ht h₀ j hj (by omega) x).trans
      (mul_le_mul_of_nonneg_right hp (pow_nonneg hl _))

end Background

end
end FractalPaper.Endpoint
