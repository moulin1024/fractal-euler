import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Perfect
import TorusEuler.Statement

/-!
# Definitions used in the statements of the theorems

**Conventions.** The definitions of the torus, of Euler solutions and of maximality are those of
`TorusEuler.Statement`. A function on `𝕋³` is a function on `Vec3 = EuclideanSpace ℝ (Fin 3)` with
period one in each coordinate, integrals run over `centeredCell`, which has measure one, and `|·|` is
the Euclidean norm on vectors and the operator norm on derivatives. The paper has period `2π` and
normalized measure. The substitution `u(t,x) ↦ (2π)⁻¹ u(t, 2π x)` passes from its solutions to ours.
It changes neither the lifetime nor `∇u` and `ω`, it multiplies `u` and lengths by constants, and
every statement is quantified in a way that absorbs such constants.

Subsets of `𝕋³` and flow maps are represented by lifts to `Vec3`. A solution has no prescribed value
at its lifetime `T`, and `u T` is used for the terminal velocity.

Theorems 2.1–2.3 are stated in `Statements`, and proved in `AssembleMain`. There are also two sets
of companion results, which are not part of the paper. The continuation criteria (a), (b), (c) on
stretching, dyadic blocks and moments are stated below and in `Program`. The packet estimates and
frozen models (i)–(iv) are stated in `CostTheorem`. The lemmas at the end only test the
definitions.
-/

open Filter MeasureTheory Set TorusEuler
open scoped ContDiff ENNReal NNReal Topology

namespace FractalPaper

/-! ### The torus -/

/-- Lebesgue measure on a fundamental domain. It has total mass one. -/
noncomputable def torusMeasure : Measure Vec3 := volume.restrict centeredCell

/-- All lattice translates of a set. -/
def periodize (S : Set Vec3) : Set Vec3 := ⋃ n : Fin 3 → ℤ, (· + latticeVector n) '' S

/-- A smooth divergence-free vector field on `𝕋³`. -/
structure IsSmoothDivFree (v : Vec3 → Vec3) : Prop where
  smooth : ContDiff ℝ ∞ v
  periodic : SpatiallyPeriodic v
  div_eq_zero : ∀ x, divergence v x = 0

/-! ### Continuation past the lifetime -/

/-- `u` extends to a smooth Euler solution on a longer time interval. -/
def HasSmoothContinuation (T : ℝ) (u : Velocity) : Prop :=
  ∃ S > T, ∃ (v : Velocity) (q : Pressure), IsEulerSolution S v q ∧ ∀ t ∈ Ico 0 T, v t = u t

/-- A smooth solution of the Euler equations on `[0, T) × U`, for a lattice invariant set `U`. -/
structure IsLocalEulerSolution (T : ℝ) (U : Set Vec3) (u : Velocity) (p : Pressure) : Prop where
  smooth_velocity : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ U)
  smooth_pressure : ContDiffOn ℝ ∞ (Function.uncurry p) (Ico 0 T ×ˢ U)
  periodic_velocity : ∀ t ∈ Ico 0 T, ∀ n, ∀ x ∈ U, u t (x + latticeVector n) = u t x
  periodic_pressure : ∀ t ∈ Ico 0 T, ∀ n, ∀ x ∈ U, p t (x + latticeVector n) = p t x
  momentum : ∀ t ∈ Ico 0 T, ∀ x ∈ U,
    timeDerivative T u t x + fderiv ℝ (u t) x (u t x) + gradient (p t) x = 0
  incompressible : ∀ t ∈ Ico 0 T, ∀ x ∈ U, divergence (u t) x = 0

/-! ### The deviation from the background and the Orlicz gauge -/

/-- `|u(t,x) - v(x)| + |∇u(t,x) - ∇v(x)|`. -/
noncomputable def deviation (u : Velocity) (v : Vec3 → Vec3) (t : ℝ) (x : Vec3) : ℝ :=
  ‖u t x - v x‖ + ‖fderiv ℝ (u t) x - fderiv ℝ v x‖

/-- The maximal deviation over `[0, T)` in the frame that moves with velocity `c₀`, with values in
`[0, ∞]`. The paper's `Z_n` is the case `c₀ = 0`. -/
noncomputable def maxDeviation (u : Velocity) (v : Vec3 → Vec3) (T : ℝ) (c₀ x : Vec3) : ℝ≥0∞ :=
  ⨆ t ∈ Ico 0 T, ENNReal.ofReal (deviation u v t (x - t • c₀))

/-- The Orlicz gauge `Ψ_{b,γ}(r) = exp(b (log(1+r))^γ) - 1`. -/
noncomputable def orliczPsi (b γ r : ℝ) : ℝ := Real.exp (b * Real.log (1 + r) ^ γ) - 1

/-- The Orlicz gauge on `[0, ∞]`, for `b, γ > 0`. -/
noncomputable def orliczENN (b γ : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then ⊤ else ENNReal.ofReal (orliczPsi b γ r.toReal)

/-! ### Continuation criterion (a) -/

/-- `W(t) = e + ‖ω(t)‖_∞`. -/
noncomputable def vorticityScale (u : Velocity) (t : ℝ) : ℝ :=
  Real.exp 1 + (torusLInf (curl (u t))).toReal

/-- `S(t) = ‖(ω·∇)u‖_∞`. -/
noncomputable def stretching (u : Velocity) (t : ℝ) : ℝ :=
  (torusLInf fun x => fderiv ℝ (u t) x (curl (u t) x)).toReal

/-- `I_f(t) = ∫₀ᵗ S / (W f(log W))`. -/
noncomputable def stretchingIntegral (f : ℝ → ℝ) (u : Velocity) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ico 0 t, ENNReal.ofReal
    (stretching u r / (vorticityScale u r * f (Real.log (vorticityScale u r))))

/-- A continuous non-decreasing function `[1, ∞) → (0, ∞)`. -/
structure IsOsgoodWeight (f : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn f (Ici 1)
  monotoneOn : MonotoneOn f (Ici 1)
  pos : ∀ s ∈ Ici (1 : ℝ), 0 < f s

/-- `∫₁^∞ ds / f(s)`. -/
noncomputable def osgoodIntegral (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ici (1 : ℝ), ENNReal.ofReal (1 / f s)

/-- **Continuation criterion (a)**, the Osgood dichotomy: finiteness of `I_f(T)` implies smooth continuation for
all smooth solutions if and only if `∫₁^∞ ds / f(s) = ∞`. -/
def OsgoodDichotomy : Prop :=
  ∀ f : ℝ → ℝ, IsOsgoodWeight f →
    ((∀ T u P, IsEulerSolution T u P → stretchingIntegral f u T < ⊤ → HasSmoothContinuation T u) ↔
      osgoodIntegral f = ⊤)

/-- `I_f(T_n) → 0` for every `f` with `∫₁^∞ ds / f(s) < ∞`. -/
def StretchingVanishes (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, IsOsgoodWeight f → osgoodIntegral f < ⊤ →
    Tendsto (fun n => stretchingIntegral f (u n) (T n)) atTop (𝓝 0)

/-! ### Continuation criterion (b) -/

/-- The symbols of a sequence of Fourier multipliers `P₀, P₁, P₂, …`. Here `P₀` is the lowest block
`P_{≤0}` of the paper. No radial symmetry is assumed. -/
abbrev DyadicSymbol := ℕ → (Fin 3 → ℤ) → ℂ

/-- The convolution kernel of `P_k`, the real part of `∑ₙ φ_k(n) exp (2πi n·y)`. The sum is real if
`φ_k(-n)` is the conjugate of `φ_k(n)`. -/
noncomputable def dyadicKernel (φ : DyadicSymbol) (k : ℕ) (y : Vec3) : ℝ :=
  ∑' n : Fin 3 → ℤ, ((φ k n).re * Real.cos (2 * Real.pi * inner ℝ (latticeVector n) y) -
    (φ k n).im * Real.sin (2 * Real.pi * inner ℝ (latticeVector n) y))

/-- The dyadic decompositions of the paper: the blocks map real functions to real functions, they sum
to the identity, `P₀` lives in a ball, `P_k` lives in an annulus `|n| ≍ 2^k` for `k ≥ 1`, and the
kernels are bounded in `L¹` uniformly in `k`. The paper also assumes that the symbols are smooth and
that the low-pass sums have bounded kernels. Neither is needed here. -/
structure IsDyadicPartition (φ : DyadicSymbol) : Prop where
  real : ∀ k n, φ k (-n) = starRingEnd ℂ (φ k n)
  sum_eq_one : ∀ n, HasSum (fun k => φ k n) 1
  low : ∃ A : ℝ, ∀ n, φ 0 n ≠ 0 → ‖latticeVector n‖ ≤ A
  annulus : ∃ a A : ℝ, 0 < a ∧ ∀ k ≥ 1, ∀ n, φ k n ≠ 0 →
    a * 2 ^ k ≤ ‖latticeVector n‖ ∧ ‖latticeVector n‖ ≤ A * 2 ^ k
  mass : ∃ B : ℝ, ∀ k, ∫⁻ y, ‖dyadicKernel φ k y‖ₑ ∂torusMeasure ≤ ENNReal.ofReal B

/-- The Littlewood–Paley block `P_k f` of a periodic function. -/
noncomputable def dyadicBlock {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : DyadicSymbol)
    (k : ℕ) (f : Vec3 → F) (x : Vec3) : F :=
  ∫ y, dyadicKernel φ k y • f (x - y) ∂torusMeasure

/-- `p_k = 3 (1 + k)^α`. -/
noncomputable def dyadicExponent (α : ℝ) (k : ℕ) : ℝ := 3 * (1 + (k : ℝ)) ^ α

/-- `2^{c (1 + k)^β}`. -/
noncomputable def dyadicWeight (c β : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 ^ (c * (1 + (k : ℝ)) ^ β))

/-- `B_k = 2^{(1+k)^β} ∫₀ᵀ ‖P_k ω(t)‖_{p_k} dt`. -/
noncomputable def dyadicVorticity (φ : DyadicSymbol) (α β T : ℝ) (u : Velocity) (k : ℕ) : ℝ≥0∞ :=
  dyadicWeight 1 β k * ∫⁻ t in Ico 0 T,
    eLpNorm (dyadicBlock φ k (curl (u t))) (ENNReal.ofReal (dyadicExponent α k)) torusMeasure

/-- **Continuation criterion (b)**, continuation side. On and above the line `α + β = 1`, smooth continuation is
equivalent to the vanishing of the lower limit of the averages of `B_k`, and to `∑ B_k < ∞`. -/
def DyadicContinuation : Prop :=
  ∀ φ, IsDyadicPartition φ → ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, 1 ≤ α + β →
    ∀ T u P, IsEulerSolution T u P →
      (HasSmoothContinuation T u ↔
        liminf (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, dyadicVorticity φ α β T u k) / N) atTop = 0) ∧
      (HasSmoothContinuation T u ↔ ∑' k : ℕ, dyadicVorticity φ α β T u (k + 1) < ⊤)

/-- `∇(u(t) - v)`. -/
noncomputable def gradientDeviation (u : Velocity) (v : Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    Vec3 →L[ℝ] Vec3 :=
  fderiv ℝ (u t) x - fderiv ℝ v x

/-- `∑_k 2^{c(1+k)^β} sup_{t ≤ T} ‖P_k ∇(u(t) - v)‖_{p_k}`. -/
noncomputable def dyadicSupOutside (φ : DyadicSymbol) (α β c T : ℝ) (v : Vec3 → Vec3) (u : Velocity) :
    ℝ≥0∞ :=
  ∑' k : ℕ, dyadicWeight c β (k + 1) * ⨆ t ∈ Icc 0 T,
    eLpNorm (dyadicBlock φ (k + 1) (gradientDeviation u v t))
      (ENNReal.ofReal (dyadicExponent α (k + 1))) torusMeasure

/-- `∑_k 2^{c(1+k)^β} ‖sup_{t < T} |P_k ∇(u(t) - v)|‖_{p_k}`. -/
noncomputable def dyadicSupInside (φ : DyadicSymbol) (α β c T : ℝ) (v : Vec3 → Vec3) (u : Velocity) :
    ℝ≥0∞ :=
  ∑' k : ℕ, dyadicWeight c β (k + 1) *
    (∫⁻ x, (⨆ t ∈ Ico 0 T, ‖dyadicBlock φ (k + 1) (gradientDeviation u v t) x‖ₑ) ^
      dyadicExponent α (k + 1) ∂torusMeasure) ^ (1 / dyadicExponent α (k + 1))

/-- Below the line `α + β = 1` both fixed-time dyadic sums tend to zero. -/
def DyadicSumsVanish (v : Vec3 → Vec3) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  ∀ φ, IsDyadicPartition φ → ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, α + β < 1 →
    Tendsto (fun n => ∑' k : ℕ, dyadicVorticity φ α β (T n) (u n) (k + 1)) atTop (𝓝 0) ∧
    ∀ c > (0 : ℝ), Tendsto (fun n => dyadicSupOutside φ α β c (T n) v (u n)) atTop (𝓝 0)

/-- Below the line `α + β = 1` the dyadic sum with the supremum inside the norm tends to zero. -/
def DyadicMaximalSumsVanish (v : Vec3 → Vec3) (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  ∀ φ, IsDyadicPartition φ → ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, α + β < 1 →
    ∀ c > (0 : ℝ), Tendsto (fun n => dyadicSupInside φ α β c (T n) v (u n)) atTop (𝓝 0)

/-! ### Continuation criterion (c) -/

/-- `‖A‖_{L^r(0,T; L^p)}` for a time-dependent field `A`. -/
noncomputable def mixedNorm {F : Type*} [NormedAddCommGroup F] (r : ℝ≥0∞) (T : ℝ)
    (A : ℝ → Vec3 → F) (p : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => (eLpNorm (A t) (ENNReal.ofReal p) torusMeasure).toReal) r
    (volume.restrict (Ico 0 T))

/-- `F_r(p) = ‖∇u‖_{L^r(0,T; L^p)}`. -/
noncomputable def gradientMoment (r : ℝ≥0∞) (T : ℝ) (u : Velocity) (p : ℝ) : ℝ≥0∞ :=
  mixedNorm r T (fun t => fderiv ℝ (u t)) p

/-- `G_r(p) = ‖ω‖_{L^r(0,T; L^p)}`. -/
noncomputable def vorticityMoment (r : ℝ≥0∞) (T : ℝ) (u : Velocity) (p : ℝ) : ℝ≥0∞ :=
  mixedNorm r T (fun t => curl (u t)) p

/-- **Continuation criterion (c)**, global moments. For conjugate exponents `r`, `r'` with `r > 1`, the
divergence of either integral is equivalent to smooth continuation; for `r = 1` the integrals are
replaced by lower limits. -/
def MomentContinuation : Prop :=
  ∀ T u P, IsEulerSolution T u P →
    (∀ r r' : ℝ≥0∞, 1 < r → r.HolderConjugate r' →
      (HasSmoothContinuation T u ↔ ∫⁻ p in Ioi (2 : ℝ),
        (ENNReal.ofReal p / (1 + gradientMoment r T u p)) ^ r'.toReal * ENNReal.ofReal (1 / p) = ⊤) ∧
      (HasSmoothContinuation T u ↔ ∫⁻ p in Ioi (2 : ℝ),
        (1 / (1 + vorticityMoment r T u p)) ^ r'.toReal * ENNReal.ofReal (1 / p) = ⊤)) ∧
    (HasSmoothContinuation T u ↔
      liminf (fun p : ℝ => gradientMoment 1 T u p / ENNReal.ofReal p) atTop = 0) ∧
    (HasSmoothContinuation T u ↔
      liminf (fun p : ℝ => vorticityMoment 1 T u p / ENNReal.ofReal (Real.log p)) atTop = 0)

/-- An `H³` norm on `𝕋³`. -/
noncomputable def sobolevH3 (w : Vec3 → Vec3) : ℝ :=
  Real.sqrt (∑ m ∈ Finset.range 4, ∫ x, ‖iteratedFDeriv ℝ m w x‖ ^ 2 ∂torusMeasure)

/-- `p_a(t) = 2 + Y(t)^a` with `Y(t) = log(e + ‖u(t)‖_{H³})`. -/
noncomputable def adaptiveExponent (a : ℝ) (u : Velocity) (t : ℝ) : ℝ :=
  2 + Real.log (Real.exp 1 + sobolevH3 (u t)) ^ a

/-- **Continuation criterion (c)**, continuation side of the adaptive moment. -/
def AdaptiveContinuation : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∀ T u P, IsEulerSolution T u P →
    ∫⁻ t in Ico 0 T,
      eLpNorm (curl (u t)) (ENNReal.ofReal (adaptiveExponent a u t)) torusMeasure < ⊤ →
    HasSmoothContinuation T u

/-- For `0 ≤ a < 1` and `1 ≤ r < ∞` the adaptive moments tend to zero. -/
def AdaptiveMomentsVanish (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  ∀ a ∈ Ico (0 : ℝ) 1, ∀ r : ℝ, 1 ≤ r → Tendsto (fun n => ∫⁻ t in Ico 0 (T n),
    (eLpNorm (fderiv ℝ (u n t)) (ENNReal.ofReal (adaptiveExponent a (u n) t)) torusMeasure +
      eLpNorm (curl (u n t)) (ENNReal.ofReal (adaptiveExponent a (u n) t)) torusMeasure) ^ r)
    atTop (𝓝 0)

/-- `log G_∞(p) ≥ exp(c' log p / log log p)` for large `p`, for every `n`. -/
def MomentsGrow (u : ℕ → Velocity) (T : ℕ → ℝ) : Prop :=
  ∀ n, ∃ c' > (0 : ℝ), ∀ᶠ p : ℝ in atTop,
    Real.exp (c' * (Real.log p / Real.log (Real.log p))) ≤
      Real.log (vorticityMoment ⊤ (T n) (u n) p).toReal

/-! ### Tests of the definitions -/

/-- The measure of the torus is one, as in the paper. -/
theorem torusMeasure_univ : torusMeasure univ = 1 := by
  have h : centeredCell = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin 3 => Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    ext x; exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rw [torusMeasure, Measure.restrict_apply_univ, h,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  norm_num

theorem latticeVector_add (m n : Fin 3 → ℤ) :
    latticeVector (m + n) = latticeVector m + latticeVector n := by
  ext i; simp [latticeVector]

theorem subset_periodize (S : Set Vec3) : S ⊆ periodize S := fun x hx =>
  mem_iUnion.mpr ⟨0, x, hx, by ext i; simp [latticeVector]⟩

/-- `periodize S` is invariant under the lattice. -/
theorem add_latticeVector_mem_periodize {S : Set Vec3} {x : Vec3} (hx : x ∈ periodize S)
    (n : Fin 3 → ℤ) : x + latticeVector n ∈ periodize S := by
  obtain ⟨m, y, hy, rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨m + n, y, hy, by simp only [latticeVector_add, add_assoc]⟩

/-- Constant fields are allowed as background, so that `v z ≠ 0` can be satisfied. -/
theorem isSmoothDivFree_const (c : Vec3) : IsSmoothDivFree fun _ => c where
  smooth := contDiff_const
  periodic := fun _ _ => rfl
  div_eq_zero := fun x => by simp [divergence]

/-- Maximality of the upstream package is the absence of a smooth continuation. -/
theorem isMaximalEulerSolution_iff {T : ℝ} {u : Velocity} {p : Pressure} :
    IsMaximalEulerSolution T u p ↔ IsEulerSolution T u p ∧ ¬ HasSmoothContinuation T u := by
  simp only [IsMaximalEulerSolution, HasSmoothContinuation, not_exists, not_and, gt_iff_lt]

/-- The solution at rest continues past every time. -/
theorem hasSmoothContinuation_zero {T : ℝ} (hT : 0 < T) : HasSmoothContinuation T fun _ _ => 0 :=
  ⟨T + 1, by linarith, _, _, isEulerSolution_zero (by linarith), fun _ _ => rfl⟩

theorem deviation_nonneg (u : Velocity) (v : Vec3 → Vec3) (t : ℝ) (x : Vec3) :
    0 ≤ deviation u v t x := by unfold deviation; positivity

/-- The maximal deviation grows with the time interval. -/
theorem maxDeviation_mono (u : Velocity) (v : Vec3 → Vec3) (c₀ x : Vec3) {T T' : ℝ} (h : T ≤ T') :
    maxDeviation u v T c₀ x ≤ maxDeviation u v T' c₀ x :=
  biSup_mono fun _ ht => ⟨ht.1, ht.2.trans_le h⟩

/-- In the rest frame the maximal deviation bounds the deviation at every time. -/
theorem ofReal_deviation_le_maxDeviation (u : Velocity) (v : Vec3 → Vec3) {T t : ℝ}
    (ht : t ∈ Ico 0 T) (x : Vec3) :
    ENNReal.ofReal (deviation u v t x) ≤ maxDeviation u v T 0 x := by
  have := le_biSup (fun s => ENNReal.ofReal (deviation u v s (x - s • (0 : Vec3)))) ht
  simpa [maxDeviation] using this

theorem orliczENN_ofReal (b γ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    orliczENN b γ (ENNReal.ofReal r) = ENNReal.ofReal (orliczPsi b γ r) := by
  simp [orliczENN, ENNReal.toReal_ofReal hr]

/-- The critical weight `f(s) = s` is admissible in continuation criterion (a). -/
theorem isOsgoodWeight_id : IsOsgoodWeight id where
  continuousOn := continuousOn_id
  monotoneOn := monotone_id.monotoneOn _
  pos := fun _ hs => zero_lt_one.trans_le hs

/-- The radial profile of a smooth dyadic decomposition, with `P_k` the multiplier `φ(|n| / 2^{k-1})`
for `k ≥ 1`. It is an example of the decompositions above, see `radial_partition` in
`PersistPartition`. -/
structure IsDyadicProfile (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  support : ∀ r, φ r ≠ 0 → r ∈ Ioo (1 / 2 : ℝ) 2
  sum_eq_one : ∀ r ≥ 1, HasSum (fun k : ℕ => φ (r / 2 ^ k)) 1

/-- Radial profiles exist, so that the statements of continuation criterion (b) are not empty. -/
theorem exists_isDyadicProfile : ∃ φ, IsDyadicProfile φ := by
  let θ : ℝ → ℝ := fun r => Real.smoothTransition (2 - r)
  have h1 : ∀ r ≤ 1, θ r = 1 := fun r hr => Real.smoothTransition.one_of_one_le (by linarith)
  have h0 : ∀ r, 2 ≤ r → θ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  refine ⟨fun r => θ r - θ (2 * r), hθ.sub (hθ.comp (contDiff_const.mul contDiff_id)), ?_, ?_⟩
  · intro r hr
    refine ⟨not_le.mp fun h => hr ?_, not_le.mp fun h => hr ?_⟩
    · simp only [h1 r (by linarith), h1 (2 * r) (by linarith), sub_self]
    · simp only [h0 r h, h0 (2 * r) (by linarith), sub_self]
  · intro r hr
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt r (one_lt_two : (1 : ℝ) < 2)
    have hsmall : ∀ k, K ≤ k → r / 2 ^ k ≤ 1 := fun k hk =>
      (div_le_one (by positivity)).mpr (hK.le.trans (pow_le_pow_right₀ one_le_two hk))
    have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), (θ (r / 2 ^ k) - θ (2 * (r / 2 ^ k))) =
        θ (r / 2 ^ N) - θ (2 * r) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (r / 2 ^ (N + 1)) = r / 2 ^ N by
          rw [pow_succ]; field_simp]
        ring
    have hval : ∑ k ∈ Finset.range (K + 1), (θ (r / 2 ^ k) - θ (2 * (r / 2 ^ k))) = 1 := by
      rw [hsum, h1 _ (hsmall K le_rfl), h0 _ (by linarith), sub_zero]
    rw [← hval]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    have hk : K + 1 ≤ k := by simpa using hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h2 : 2 * (r / 2 ^ (m + 1)) = r / 2 ^ m := by rw [pow_succ]; field_simp
    simp only [h2, h1 _ (hsmall (m + 1) (by omega)), h1 _ (hsmall m (by omega)), sub_self]

end FractalPaper
