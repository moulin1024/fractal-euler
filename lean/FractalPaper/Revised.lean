import FractalPaper.Core
import FractalPaper.Gauge
import FractalPaper.Dini
import FractalPaper.Criteria

/-! Revised goals and reductions. A definition of a proposition is NOT a proof.
The witness order is sequence first, observer and exponents afterwards. -/

open Filter MeasureTheory Set TorusEuler
open NormedSpace (normalize)
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace

namespace FractalPaper

def NoSpatialHolder {E : Type*} [PseudoMetricSpace E] (f : ℝ → Vec3 → E)
    (T : ℝ) (Y : Set Vec3) : Prop :=
  ∀ y ∈ Y, ∀ β > (0 : ℝ), ∀ C > (0 : ℝ), ∀ r > (0 : ℝ),
    ∃ t ∈ Ico 0 T, T - r < t ∧ ∃ x ∈ Metric.ball y r, ∃ z ∈ Metric.ball y r,
      C * dist x z ^ β < dist (f t x) (f t z)

/-- The normalized gradient and inverse size determine the other extensions
by LogModulus.terminal_fields. The product metric uses max, equivalent to
the sum in the paper. -/
def BoundaryRegularity (u : Velocity) (T : ℝ) (Y : Set Vec3) (a k : Vec3 → Vec3) : Prop :=
  LogModulus a Y ∧ LogModulus k Y ∧
  NoSpatialHolder (fun t x => normalize (fderiv ℝ (u t) x)) T Y ∧
  NoSpatialHolder (fun t x => normalize (curl (u t) x)) T Y ∧
  ∃ (U : Set (ℝ × Vec3)) (P : ℝ × Vec3 → Vec3 →L[ℝ] Vec3) (J : ℝ × Vec3 → ℝ),
    IsOpen U ∧ ({T} ×ˢ Y) ⊆ U ∧
    (∀ y ∈ Y, P (T,y) = InnerProductSpace.rankOne ℝ (a y) (k y) ∧ J (T,y) = 0) ∧
    (∀ z ∈ U, z.1 ∈ Ico 0 T → 0 < ‖fderiv ℝ (u z.1) z.2‖ ∧
      P z = normalize (fderiv ℝ (u z.1) z.2) ∧ J z = ‖fderiv ℝ (u z.1) z.2‖⁻¹) ∧
    let V := U ∩ (Icc 0 T ×ˢ univ)
    LogModulus P V ∧ LogModulus J V ∧ (∀ z ∈ V, |J z| ≤ 1) ∧
      ∃ c > (0 : ℝ), ∀ z ∈ V, c ≤ ‖curlOfDerivative (P z)‖

/-- All terminal conclusions refer to the same lifted flow and labels. -/
structure Member (D : ℝ≥0) (u : Velocity) (p : Pressure) (T : ℝ) (X : Velocity)
    (S : Set Vec3) (a k : Vec3 → Vec3) : Prop extends TerminalData D u p T X S a k where
  regularity : BoundaryRegularity u T (X T '' S) a k
  common : Limits.CommonPair (u T) (X T '' S) a k

def Sequence (v : Vec3 → Vec3) (z : Vec3) (D : ℝ≥0) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  StrictAnti T ∧ Tendsto T atTop (𝓝 0) ∧
  (∀ b > (0 : ℝ), ∀ γ > (0 : ℝ), Tendsto (fun n => ⨆ t ∈ Icc 0 (T n),
    ∫⁻ x, ENNReal.ofReal (orliczPsi b γ (deviation (u n) v t x)) ∂torusMeasure) atTop (𝓝 0)) ∧
  ∃ (p : ℕ → Pressure) (X : ℕ → Velocity) (S : ℕ → Set Vec3) (a k : ℕ → Vec3 → Vec3),
    (∀ n, Member D (u n) (p n) (T n) (X n) (S n) (a n) (k n)) ∧
    ∀ r > (0 : ℝ), ∀ᶠ n in atTop, S n ⊆ Metric.ball z r

variable {v : Vec3 → Vec3} {z : Vec3} {D : ℝ≥0} {u : ℕ → Velocity} {T : ℕ → ℝ}

theorem Sequence.maximal (h : Sequence v z D u T) :
    ∃ p : ℕ → Pressure, ∀ n, IsMaximalEulerSolution (T n) (u n) (p n) := by
  obtain ⟨_,_,_,p,_,_,_,_,hm,_⟩ := h
  exact ⟨p,fun n => (hm n).toTerminalData.maximal⟩

/-- Theorem 2.1, in the sufficient terminal-cone formulation. -/
def PrescribedDimension : Prop :=
  ∀ v, IsSmoothDivFree v → ∀ z : Vec3, ∀ D : ℝ≥0, D ≤ 3 → ∃ u T, Sequence v z D u T

def Quiet (v : Vec3 → Vec3) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  ∀ R > (0 : ℝ),
    (∀ b > (0 : ℝ), ∀ γ > (0 : ℝ), Tendsto (fun n => ⨆ c : Vec3, ⨆ _ : ‖c‖ ≤ R,
      ∫⁻ x, orliczENN b γ (maxDeviation (u n) v (T n) c x) ∂torusMeasure) atTop (𝓝 0))

theorem Quiet.moments (h : Quiet v u T) (hv : IsSmoothDivFree v)
    (hs : Sequence v z D u T) {R p : ℝ} (hR : 0 < R) (hp : 0 < p) :
    Tendsto (fun n => onFrames (maxDeviation (u n) v (T n)) p R) atTop (𝓝 0) := by
  obtain ⟨P,hP⟩ := hs.maximal
  exact all_moments (fun n => ⟨P n,(hP n).1⟩) hv (fun b hb => h R hR b hb 1 one_pos) hp

def AllFrames (v : Vec3 → Vec3) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  ∀ n, CommonThresholds (maxDeviation (u n) v (T n)) 0

def Planar (v : Vec3 → Vec3) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  (∀ n, CommonThresholds (maxDeviation (u n) v (T n)) (1 / 800)) ∧
  ∀ p ∈ Ioo (0 : ℝ) (1 / 800), ∀ R > (0 : ℝ),
    (∀ n, onFrames (maxDeviation (u n) v (T n)) p R < ⊤) ∧
    Tendsto (fun n => onFrames (maxDeviation (u n) v (T n)) p R) atTop (𝓝 0)

theorem AllFrames.diverges (h : AllFrames v u T) (hv : IsSmoothDivFree v)
    (hs : Sequence v z D u T) (n : ℕ) (c : Vec3) (p : ℝ) (hp : 0 < p) :
    moment (maxDeviation (u n) v (T n) c) p = ⊤ := by
  obtain ⟨_,hm⟩ := hs.maximal
  exact (h n).infinite (hm n).1 hv hp hp.le c

theorem Planar.sharp (h : Planar v u T) (hv : IsSmoothDivFree v)
    (hs : Sequence v z 2 u T) (n : ℕ) (c : Vec3) (p : ℝ) (hp : 0 < p) :
    moment (maxDeviation (u n) v (T n) c) p < ⊤ ↔ p < 1 / 800 := by
  obtain ⟨_,hm⟩ := hs.maximal
  exact planar_iff (hm n).1 hv (h.1 n) (fun q hq R hR => (h.2 q hq R hR).1 n) c hp

/-- The extra predicate is used to impose the *same* auxiliary estimates on
each selected sequence. In particular at D=2 the witnesses may be different. -/
def Families (extra : (ℕ → Velocity) → (ℕ → ℝ) → Prop)
    (v : Vec3 → Vec3) (z : Vec3) (D : ℝ≥0) : Prop :=
  (D ≤ 2 → ∃ u T, Sequence v z D u T ∧ extra u T ∧ Quiet v u T) ∧
  (0 < D → ∃ u T, Sequence v z D u T ∧ extra u T ∧ AllFrames v u T) ∧
  (D = 2 → ∃ u T, Sequence v z D u T ∧ extra u T ∧ Planar v u T)

def Visibility : Prop :=
  ∀ v, IsSmoothDivFree v → ∀ z : Vec3, ∀ D : ℝ≥0, D ≤ 3 →
    Families (fun _ _ => True) v z D

theorem Families.forget {E : (ℕ → Velocity) → (ℕ → ℝ) → Prop}
    (h : Families E v z D) : Families (fun _ _ => True) v z D := by
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨u,T,hs,_,hq⟩ := h.1 hd
    exact ⟨u,T,hs,trivial,hq⟩
  · obtain ⟨u,T,hs,_,ha⟩ := h.2.1 hd
    exact ⟨u,T,hs,trivial,ha⟩
  · obtain ⟨u,T,hs,_,hp⟩ := h.2.2 hd
    exact ⟨u,T,hs,trivial,hp⟩

theorem Visibility.prescribed (h : Visibility) : PrescribedDimension := by
  intro v hv z D hd
  rcases le_or_gt D 2 with he | he
  · obtain ⟨u,T,hs,_⟩ := (h v hv z D hd).1 he
    exact ⟨u,T,hs⟩
  · obtain ⟨u,T,hs,_⟩ := (h v hv z D hd).2.1 (lt_trans (by norm_num) he)
    exact ⟨u,T,hs⟩

end FractalPaper
