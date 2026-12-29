import FractalPaper.BranchPrice
import FractalPaper.TransversePacket

/-! Initial and background hypotheses for the induction. Coefficient
estimates are prescribed before the corrections are solved. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open scoped Topology
variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}

namespace Series
variable (s : Series T L K H U X k) (c : Cover ι)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

structure Scheme (τ h D : ℝ) where
  active : s.Active c τ
  parent : s.Parent h
  centered : s.Centered
  nonneg : 0 ≤ D
  frame : ∀ t ∈ I(T), ∀ x, X t 0 x ∈ ⋃ i, c.S i → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
    field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ν
  β : ι → ℝ → ℝ
  cont : ∀ i, ContinuousOn (β i) (Icc τ T)
  pos : ∀ i t, t ∈ Icc τ T → 0 < β i t
  peak : ∀ i t, t ∈ Icc τ T → β i t ≤ K
  coframe : ∀ r ≤ order s.N 1, ∀ j, unweightedSeminorm False L⁻¹ 1 r s.d.bg.pos
    (scaledCoframeRowProfile L⁻¹ s.d.G j) ≤ D * L
  phase : ∀ r ≤ order s.N 1, unweightedSeminorm False L⁻¹ 1 r s.d.bg.pos
    (scaledPhaseCoefficientProfile 1 s.d.κ) ≤ D * h⁻¹
  coeff : ∀ r ≤ order s.N 1, WaveRelayCoefficientBudget L⁻¹ 1 r (D*L)
    (fun (t : Icc τ T) x => s.d.G.val.val.val (t,x,0))
    (fun (t : Icc τ T) x => s.d.M.val.val.val (t,x,0))
    (fun (t : Icc τ T) x => h • s.d.κ.val.val.val (t,x,0))
  control : ∀ i n, n ∈ Finset.Icc 2 s.N → s.Control Plane (c.S i) τ h (order s.N n)
  same : ∀ i n hn, (control i n hn).β = β i
  cost : ∀ i n hn, let d := control i n hn
    transverseSolveNormConstant (order s.N n) (T-τ) d.B (d.B*(T-τ)*d.C)
      d.CJ d.CR d.CA d.CB ≤ D

namespace Scheme
variable {s c} (p : s.Scheme c τ h D)

def win (i : ι) : Window (T := T) :=
  ⟨τ,p.active.start,p.active.stop.le,p.β i,p.cont i,p.pos i⟩

def P (i : ι) (m : ℕ) : Seminorm ℝ (SP T k) :=
  amplitudeSeminorm False L⁻¹ 1 m s.d.bg.pos p.active.start p.active.stop.le
    (p.β i) (p.cont i) (p.pos i)

def v (j : ℕ) (i : ι) := c.split i (s.u.V j) (fun t ht a θ ha =>
  ((s.support_and_tail (isClosed_iUnion_of_finite c.closed) p.active.seedV p.active.seedP).1 j).1
    (x := (t,a,θ)) ⟨⟨ht,mem_univ _⟩,.inr ha⟩)

def y (j : ℕ) (i : ι) := c.split i (s.u.Y j) (by
  intro t ht a θ ha
  have support := (s.support_and_tail (isClosed_iUnion_of_finite c.closed)
    p.active.seedV p.active.seedP).1
  have hv : (s.u.V j).val.val.val (t,a,θ) = 0 :=
    (support j).1 (x := (t,a,θ)) ⟨⟨ht,mem_univ _⟩,.inr ha⟩
  have hc : (s.u.C (j-1)).val.val.val (t,a,θ) = 0 :=
    (support _).2.1 (x := (t,a,θ)) ⟨⟨ht,mem_univ _⟩,.inr ha⟩
  exact (congrArg₂ (· + ·) hv hc).trans (zero_add _))

theorem vp (j : ℕ) (i : ι) : c.Piece i (s.u.V j) (p.v j i) := c.part_piece i _ _
theorem yp (j : ℕ) (i : ι) : c.Piece i (s.u.Y j) (p.y j i) := c.part_piece i _ _

theorem eq_wave (hn : n ∈ Finset.Icc 2 s.N) (i : ι) :
    p.v n i = (s.wave c hn (s.supported c p.active hn) i).output.V :=
  (p.vp n i).unique (s.wave_piece c p.active hn i)

structure Level (j : ℕ) (B : ℝ) : Prop where
  mean : ∀ t ∈ I(T), Weighted (order s.N j) L (B * amp L h j) (field X (s.u.B j) t)
  plainB : s.plain (order s.N j) (s.u.B j) ≤ B * amp L h j
  plainY : s.plain (order s.N j) (s.u.Y j) ≤ B * amp L h j
  plainC : s.plain (order s.N j) (s.u.C (j-1)) ≤ B * amp L h j
  phys : ∀ t ∈ I(T), ∀ θ, Weighted (order s.N j) L (B * amp L h j)
    (fun x => Stress.phys X (s.u.Y j) t x θ)
  osc : ∀ i, s.W (p.win i) (order s.N j) (p.v j i) ≤ B * amp L h j
  full : ∀ i, s.W (p.win i) (order s.N j) (p.y j i) ≤ B * amp L h j
  source : ∀ hj : j ∈ Finset.Icc 2 s.N, ∀ i, s.W (p.win i) (order s.N j)
    (s.piece c (s.supported c p.active hj) i) ≤ B * amp L h j
  pressure : ∀ hj : j ∈ Finset.Icc 2 s.N, ∀ i, h⁻¹ * p.P i (order s.N j)
    (s.wave c hj (s.supported c p.active hj) i).output.p ≤ B * amp L h j

theorem Level.mono {p : s.Scheme c τ h D} (l : p.Level n B) (hz : B ≤ Z) : p.Level n Z := by
  have he := mul_le_mul_of_nonneg_right hz (amp_nonneg s.d.bg.freq p.parent.pos n)
  have hl := zero_le_one.trans s.d.bg.freq
  exact ⟨fun t ht => (l.mean t ht).mono hl he, l.plainB.trans he, l.plainY.trans he,
    l.plainC.trans he, fun t ht θ => (l.phys t ht θ).mono hl he,
    fun i => (l.osc i).trans he, fun i => (l.full i).trans he,
    fun hj i => (l.source hj i).trans he, fun hj i => (l.pressure hj i).trans he⟩

end Scheme
end Series
end
end FractalPaper.Branch
