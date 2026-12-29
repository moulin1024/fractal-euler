import FractalPaper.BranchNonlinear

/-! Localized nonlinear bounds. All terms contain one factor measured
with the selected packet's amplitude. This proof never compares two
packet amplitudes. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {n : ℕ} {h A D : ℝ} {y : ℕ → VP T k}

def quad (m : ℕ) (D A : ℝ) := hierarchyQuadraticConstant (Fin 4) m ^ 2 * D * A^2

theorem amp_nonneg (hl : 1 ≤ L) (hh : 0 < h) (i : ℕ) : 0 ≤ amp L h i := by
  unfold amp
  positivity

theorem slow_le (hl : 1 ≤ L) (hh : 0 < h) (i : ℕ) : slow L h i ≤ amp L h i :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (Nat.sub_le _ _)) (pow_nonneg hh.le _)

namespace Series
variable (s : Series T L K H U X k)

structure Window where
  τ : ℝ
  start : 0 ≤ τ
  stop : τ ≤ T
  β : ℝ → ℝ
  cont : ContinuousOn β (Icc τ T)
  pos : ∀ t ∈ Icc τ T, 0 < β t

def W (w : Window (T := T)) (r : ℕ) : Seminorm ℝ (VP T k) :=
  amplitudeSeminorm False L⁻¹ 1 r s.d.bg.pos w.start w.stop w.β w.cont w.pos

def plain (r : ℕ) : Seminorm ℝ (VP T k) :=
  unweightedSeminorm False L⁻¹ 1 r s.d.bg.pos

variable (w : Window (T := T))

structure Inputs (n : ℕ) (h A D : ℝ) (y : ℕ → VP T k) : Prop where
  pos : 0 < h
  coeff : 0 ≤ D
  size : 0 ≤ A
  coframe : ∀ i, unweightedSeminorm False L⁻¹ 1 (order s.N n) s.d.bg.pos
    (scaledCoframeRowProfile L⁻¹ s.d.G i) ≤ D * L
  phase : unweightedSeminorm False L⁻¹ 1 (order s.N n) s.d.bg.pos
    (scaledPhaseCoefficientProfile 1 s.d.κ) ≤ D * h⁻¹
  localY : ∀ j, 1 ≤ j → j < n →
    s.W w (order s.N n) (y j) ≤ A * amp L h j ∧
    s.W w (order s.N n+1) (y j) ≤ A * amp L h j
  total : ∀ j, 1 ≤ j → j < n → s.plain (order s.N n + 1) (s.u.Z j) ≤ A * amp L h j
  mean : ∀ j, 1 ≤ j → j ≤ n → s.plain (order s.N n) (s.u.B j) ≤ A * amp L h j
  curl : ∀ j, 2 ≤ j → j ≤ n → s.plain (order s.N n) (s.u.C (j-1)) ≤ A * amp L h j

theorem slow_pair (b : s.Inputs w n h A D y)
    {j : ℕ × ℕ} (hj : j ∈ hierarchyLevelPairs s.N 0 n) :
    s.W w (order s.N n) (s.slowPair y j) ≤ 6 * quad (order s.N n) D A * slow L h n := by
  obtain ⟨⟨hi,hi'⟩,⟨hb,hb'⟩,he⟩ := slow_indices hj
  have hl := s.d.bg.freq
  have hc := b.coeff
  have ht := amplitudeSeminorm_labelAdv_left_le w.start w.stop w.β w.cont w.pos
    s.d.bg.pos s.d.G s.d.M s.d.κ (y j.1) (s.u.Z j.2) L⁻¹ 1 (by positivity) (order s.N n) b.coframe
  have hs := amplitudeSeminorm_labelAdv_right_le w.start w.stop w.β w.cont w.pos
    s.d.bg.pos s.d.G s.d.M s.d.κ (s.u.B j.1) (y j.2) L⁻¹ 1 (by positivity) (order s.N n) b.coframe
  let C := 3 * hierarchyQuadraticConstant (Fin 4) (order s.N n) ^ 2 * (D * L)
  have hc' : 0 ≤ C := by unfold C; positivity
  have hmul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (eu : u ≤ A * amp L h j.1)
      (ev : v ≤ A * amp L h j.2) : C * u * v ≤ C * (A * amp L h j.1) * (A * amp L h j.2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left eu hc') ev hv
      (mul_nonneg hc' (hu.trans eu))
  apply (map_add_le_add (s.W w (order s.N n)) _ _).trans
  refine (add_le_add (ht.trans (hmul (apply_nonneg _ _) (apply_nonneg _ _)
    (b.localY _ hi hi').1 (b.total _ hb hb'))) (hs.trans (hmul (apply_nonneg _ _)
    (apply_nonneg _ _) (b.mean _ hi hi'.le) (b.localY _ hb hb').2))).trans ?_
  rw [← slow_loss hi hb he]
  unfold C quad
  exact le_of_eq (by ring)

theorem fast_pair (b : s.Inputs w n h A D y)
    {j : ℕ × ℕ} (hj : j ∈ hierarchyLevelPairs s.N 1 n) (z : VP T k)
    (hz : s.plain (order s.N n) z ≤ A * amp L h j.1) :
    s.W w (order s.N n) (s.d.op.phaseAdv z (y j.2)) ≤ quad (order s.N n) D A * amp L h n := by
  obtain ⟨⟨hi,_⟩,⟨hb,hb'⟩,he⟩ := fast_indices hj
  have ht := amplitudeSeminorm_phaseAdv_le L⁻¹ 1 one_ne_zero (order s.N n) s.d.bg.pos
    s.d.G s.d.M s.d.κ z (y j.2) w.start w.stop w.β w.cont w.pos
  have hp := b.phase
  have h₀ := (apply_nonneg _ _).trans hp
  have h₁ := (apply_nonneg _ _).trans hz
  have h₂ := sq_nonneg (hierarchyQuadraticConstant (Fin 4) (order s.N n))
  have hq := mul_le_mul_of_nonneg_left hp h₂
  have hm := mul_le_mul hq hz (apply_nonneg _ _) (mul_nonneg h₂ h₀)
  refine ht.trans ((mul_le_mul hm (b.localY _ hb hb').2 (apply_nonneg _ _)
    (mul_nonneg (mul_nonneg h₂ h₀) h₁)).trans ?_)
  rw [← fast_loss b.pos hi hb he]
  unfold quad
  exact le_of_eq (by ring)

end Series
end
end FractalPaper.Branch
