import FractalPaper.Revised
import FractalPaper.Parameters
import FractalPaper.Stretching

/-! The statements about one constructed sequence, proved in `AssembleMain`.
The approximants below come from the packet iteration. -/

open Filter MeasureTheory Set TorusEuler
open scoped ENNReal NNReal Topology InnerProductSpace

namespace FractalPaper

/-- Bookkeeping for the actual time widths. The jth input U is the velocity
before the jth step, in normalized time. The labels and frame refer to its
parent generation. The assertions below are observables of this data, not a
definition of an admissible WKB iteration. -/
structure Schedule where
  q : ℝ
  scale : ℝ
  large : 1000000 ≤ q
  scale_pos : 0 < scale
  count : ℕ → ℕ
  U : ℕ → Velocity
  X : ℕ → Velocity
  label : ∀ j, Fin (count j + 1) → Vec3
  e : ∀ j, Fin (count j + 1) → Vec3
  k : ∀ j, Fin (count j + 1) → Vec3
  orthogonal : ∀ j i, ‖e j i‖ = 1 ∧ ‖k j i‖ = 1 ∧ ⟪e j i,k j i⟫_ℝ = 0

namespace Schedule
noncomputable section
open Parameters

variable (g : Schedule)

def image (j : ℕ) (i : Fin (g.count j + 1)) :=
  fderiv ℝ (g.U j (s g.q j)) (g.X j (s g.q j) (g.label j i)) (g.e j i)

def coupling (j : ℕ) (i : Fin (g.count j + 1)) := ⟪g.k j i, g.image j i⟫_ℝ

def ratio (j : ℕ) (i : Fin (g.count j + 1)) :=
  ⟪cross3 (g.e j i) (g.k j i), g.image j i⟫_ℝ / g.coupling j i

def gap (j : ℕ) := sigma g.q (j+1) - sigma g.q j

def width (j : ℕ) := Stretching.minimumWidth (g.ratio j)
  (fun i => Real.sqrt (2 * g.coupling j i * M g.q j)) / g.gap j

def Compatible (u : Velocity) (t : ℝ) : Prop :=
  (∀ j i, g.coupling j i ∈ Icc (3/4) (5/4) ∧ 0 < g.ratio j i) ∧
  (∀ j, ∀ x, g.X j 0 x = x) ∧
  (∀ j, ∀ x, ∀ r ∈ Icc 0 (s g.q j),
    HasDerivWithinAt (fun r => g.X j r x) (g.U j r (g.X j r x)) (Icc 0 (s g.q j)) r) ∧
  Tendsto (fun j => g.scale * s g.q j) atTop (𝓝 t) ∧
  ∀ r ∈ Ico 0 t, TendstoUniformly (fun j x => g.scale⁻¹ • g.U j (r / g.scale) x) (u r) atTop

def rescaled (u : Velocity) (j : ℕ) (x : ℝ) :=
  if x ∈ Ioo 0 ((s g.q (j+1) - s g.q j) / g.width j) then
    let r := g.scale * (s g.q j + g.width j * x)
    g.scale * g.width j / g.gap j * (stretching u r / vorticityScale u r)
  else 0

def Profile (u : Velocity) : Prop :=
  (∀ x > (0 : ℝ), Tendsto (fun j => g.rescaled u j x) atTop (𝓝 (Stretching.pareto x))) ∧
  let err := fun j x => |g.rescaled u j x - Stretching.pareto x|
  let mass := fun j => ∫ x in Ioi (0 : ℝ), err j x
  (∀ j, IntegrableOn (err j) (Ioi 0)) ∧ Tendsto mass atTop (𝓝 0) ∧
    ∃ C > (0 : ℝ), ∀ᶠ j in atTop,
      |g.gap j * mass j - 2 * Real.log (g.gap j * FractalPaper.delayD j)| ≤ C

end
end Schedule

def ExactStretching (u : Velocity) (T : ℝ) : Prop :=
  ∃ A : ℝ, ∃ C > (0 : ℝ),
    let y := fun t => Real.log (vorticityScale u t)
    let err := fun t => Real.log (y t) + A - (stretchingIntegral id u t).toReal
    Tendsto err (𝓝[<] T) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[<] T, stretchingIntegral id u t < ⊤ ∧ err t ∈ Icc 0 (C / y t)

/-- The inside block sum evaluates at the moving point prior to taking
the time supremum. -/
noncomputable def inside (φ : DyadicSymbol) (α β b T : ℝ) (v : Vec3 → Vec3)
    (u : Velocity) (c : Vec3) : ℝ≥0∞ :=
  ∑' k : ℕ, dyadicWeight b β (k + 1) *
    (∫⁻ x, (⨆ t ∈ Ico 0 T, ‖dyadicBlock φ (k + 1) (gradientDeviation u v t) (x - t • c)‖ₑ) ^
      dyadicExponent α (k + 1) ∂torusMeasure) ^ (1 / dyadicExponent α (k + 1))

theorem inside_rest (φ : DyadicSymbol) (α β b T : ℝ) (v : Vec3 → Vec3) (u : Velocity) :
    inside φ α β b T v u 0 = dyadicSupInside φ α β b T v u := by
  simp only [inside, dyadicSupInside, smul_zero, sub_zero]

structure Measurements (d : ℕ → ℝ) (v : Vec3 → Vec3)
    (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop where
  vanish : StretchingVanishes u T
  exact_stretch : ∀ n, ExactStretching (u n) (T n)
  profile : ∀ n, ∃ g : Schedule, g.Compatible (u n) (T n) ∧ g.Profile (u n)
  dyadic : DyadicSumsVanish v u T
  quiet : Quiet v u T → DyadicMaximalSumsVanish v u T
  loud : AllFrames v u T ∨ Planar v u T →
    ∀ φ, IsDyadicPartition φ → ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, α + β < 1 →
      ∀ b > (0 : ℝ), ∀ n c, inside φ α β b (T n) v (u n) c = ⊤
  tuned : Tuned u T d
  post : ∀ φ, IsDyadicPartition φ → ∀ n,
    ∃ d', Admissible d' ∧ Tendsto d' atTop atTop ∧ PostLoss φ (u n) (T n) d'
  adaptive : AdaptiveMomentsVanish u T
  growth : MomentsGrow u T

/-- The construction, with loss chosen before every family and all
exponents and observers chosen after the witnesses. -/
def Construction : Prop :=
  ∀ d, Admissible d → Tendsto d atTop atTop →
  ∀ v, IsSmoothDivFree v → ∀ z : Vec3, ∀ D : ℝ≥0, D ≤ 3 →
    Families (Measurements d v) v z D

/-- The continuation criteria for arbitrary solutions and arbitrary dyadic
decompositions. They are proved in `PersistMain`. -/
structure ContinuationInputs : Prop where
  osgood : ∀ f, IsOsgoodWeight f → osgoodIntegral f = ⊤ →
    ∀ T u P, IsEulerSolution T u P → stretchingIntegral f u T < ⊤ → HasSmoothContinuation T u
  dyadic : DyadicContinuation
  global_moments : MomentContinuation
  adaptive : AdaptiveContinuation

theorem default_loss : ∃ d, Admissible d ∧ Tendsto d atTop atTop := by
  refine ⟨fun n : ℕ => (n : ℝ) + 1, ⟨fun i j h => add_le_add_left (Nat.cast_le.mpr h) _, fun _ => by simp⟩, ?_⟩
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

theorem Construction.visibility (h : Construction) : Visibility := by
  obtain ⟨d,hd,ht⟩ := default_loss
  exact fun v hv z D hD => (h d hd ht v hv z D hD).forget

theorem Construction.witness (h : Construction) (d : ℕ → ℝ) (hd : Admissible d)
    (ht : Tendsto d atTop atTop) :
    ∃ (u : ℕ → Velocity) (T : ℕ → ℝ) (P : ℕ → Pressure),
      (∀ n, IsMaximalEulerSolution (T n) (u n) (P n)) ∧ Measurements d (fun _ => 0) u T := by
  obtain ⟨u,T,hs,hm,_⟩ :=
    (h d hd ht _ (isSmoothDivFree_const 0) 0 0 (by norm_num)).1 (by norm_num)
  obtain ⟨P,hP⟩ := hs.maximal
  exact ⟨u,T,P,hP,hm⟩

/-- Actual logical dependencies of the two sharp criteria. In particular no
existence result is inferred from a continuation criterion. -/
theorem sharp_criteria (h : Construction) (b : ContinuationInputs) :
    OsgoodDichotomy ∧ ∀ φ, IsDyadicPartition φ → ∀ α ∈ Ico (0 : ℝ) 1,
      ∀ d, Admissible d → (LossTest φ α d ↔ BddAbove (range d)) := by
  constructor
  · obtain ⟨d,hd,ht⟩ := default_loss
    obtain ⟨_,_,_,hp,hm⟩ := h.witness d hd ht
    exact osgood_iff b.osgood hp hm.vanish
  · intro φ hφ α hα d hd
    refine loss_iff b.dyadic ?_ hφ hα hd
    intro D hD ht
    obtain ⟨u,T,P,hp,hm⟩ := h.witness D hD ht
    exact ⟨u,T,P,hp,hm.tuned⟩

end FractalPaper
