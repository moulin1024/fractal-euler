import FractalPaper.WordBounds
import FractalPaper.Pairing
import FractalPaper.Compression
import FractalPaper.Coefficients

/-! The two triangular inductions. All scalar costs here are polynomials
for each fixed order. The slice trace uses the zero integral of the label
velocity, a consequence of the two displacement endpoints. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

variable {Z : Type} [MeasurableSpace Z] {r : Sample T Z} {v : Velocity}
    {p : Data T D L H} {f : Velocity} {K : ℝ}

theorem Sample.induct_bounds {a b : ℝ} (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (step : ∀ α : Word, α.length ≤ m → ∀ R : ℝ, 0 ≤ R →
      (∀ β : Word, β.length < α.length → r.N (jet β v) ≤ R * Λ^β.length) →
      r.N (jet α v) ≤ (a + b * R) * Λ^α.length) :
    r.Bounds Λ ((1 + b)^(m+1) * a) m v := by
  have hb' : 1 ≤ 1 + b := by linarith
  suffices hh : ∀ n : ℕ, ∀ α : Word, α.length < n → α.length ≤ m →
      r.N (jet α v) ≤ (1+b)^n * a * Λ^α.length by
    exact fun α hα => hh (m+1) α (by omega) hα
  intro n
  induction n with
  | zero => intro α hα; omega
  | succ n ih =>
    intro α hα hα'
    apply le_trans (step α hα' ((1+b)^n * a) (by positivity)
      (fun β hβ => ih β (by omega) (by omega)))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hb' (n := n)) ha]

def velCost (m : ℕ) (D L C : ℝ) :=
  let E := 2 * D^2 * (1+L)^2
  (1 + E * (2 * (4^m * C)))^(m+1) * E

def accCost (m : ℕ) (D C : ℝ) :=
  (1 + D^2 * (2 * (4^m * C)))^(m+1) * (D^2 * 4)

theorem Solution.velocity_slab (s : Solution p f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hH : H * T^2 ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L) (hf : Regular T f)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hG : Pointwise T Λ C m (gram p)) (hJ : Pointwise T Λ C m (skew p))
    (hg : (Sample.slab T).Bounds Λ B m (pullForce p f)) :
    (Sample.slab T).Bounds Λ (velCost m D L C * (T * B)) m s.v := by
  let E := 2 * D^2 * (1+L)^2
  let P := 4^m * C
  have he : 0 ≤ E := by unfold E; positivity
  have heq : velCost m D L C * (T * B) =
      (1+E*(2*P))^(m+1) * (E * (T * B)) := mul_assoc _ _ _
  rw [heq]
  apply Sample.induct_bounds hΛ (by positivity) (by unfold P; positivity)
  intro α hα R hR ih
  have cg := (Sample.slab T).lower hT hΛ (smooth_gram p) s.hv hC hR hG hα ih
  have cj := (Sample.slab T).lower hT hΛ (smooth_skew p) s.hv hC hR hJ hα ih
  have cj' := (mul_le_of_le_one_left ((Sample.slab T).pos _) hT1).trans cj
  exact (s.jet_estimate hT hT1 hH hD hL hf α).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hg α hα) hT.le) cg) cj') he).trans_eq
      (by unfold P; ring))

theorem Solution.acceleration_bounds (s : Solution p f) (hT : 0 < T)
    {V : ℝ} (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hG : Pointwise T Λ C m (gram p)) (hW : Pointwise T Λ C m (twice p))
    (hg : r.Bounds Λ B m (pullForce p f)) (hv : r.Bounds Λ V m s.v)
    (hcomp : ∀ α, r.N (jet α (accel T s.v)) ≤ D^2 *
      r.N (jet α (pullForce p f) - jet α (act (twice p) s.v) -
        comm α (gram p) (accel T s.v))) :
    r.Bounds Λ (accCost m D C * (B + 4^m * C * V)) m (accel T s.v) := by
  have hc := Compression.smooth_twice p
  have ha := Compression.smooth_accel s hT
  have hw := r.product hT hΛ hc s.hv hC hV hW hv
  unfold accCost
  rw [mul_assoc]
  apply Sample.induct_bounds hΛ (by positivity) (by positivity)
  intro α hα R hR ih
  have cg := r.lower hT hΛ (smooth_gram p) ha hC hR hG hα ih
  have cf := smooth_jet hT (Compression.smooth_force s hT) α
  have cw := smooth_jet hT (smooth_act hc s.hv) α
  have ce := smooth_comm hT (smooth_gram p) ha α
  have sub {u v : Velocity} (cu : Regular T u) (cv : Regular T v) :
      r.N (u-v) ≤ 2 * (r.N u + r.N v) := r.pair cu cv (fun _ _ _ => norm_sub_le _ _)
  have e1 := (sub cf cw).trans (mul_le_mul_of_nonneg_left (add_le_add (hg α hα) (hw α hα))
    (by norm_num : (0:ℝ) ≤ 2))
  have e2 := (sub (u := jet α (pullForce p f) - jet α (act (twice p) s.v))
    (cf.sub cw) ce).trans (mul_le_mul_of_nonneg_left (add_le_add e1 cg)
      (by norm_num : (0:ℝ) ≤ 2))
  exact (hcomp α).trans ((mul_le_mul_of_nonneg_left e2 (sq_nonneg D)).trans_eq (by ring))

def traceCost (m : ℕ) (D L C : ℝ) :=
  accCost m D C * (1 + 4^m * C * velCost m D L C)

def sliceCost (m : ℕ) (D L C : ℝ) :=
  accCost m D C * (1 + 4^m * C * traceCost m D L C)

theorem velCost_nonneg (m : ℕ) (D L : ℝ) (hC : 0 ≤ C) : 0 ≤ velCost m D L C := by
  unfold velCost; dsimp; positivity

theorem accCost_nonneg (m : ℕ) (D : ℝ) (hC : 0 ≤ C) : 0 ≤ accCost m D C := by
  unfold accCost; positivity

theorem traceCost_nonneg (m : ℕ) (D L : ℝ) (hC : 0 ≤ C) : 0 ≤ traceCost m D L C := by
  have := velCost_nonneg m D L hC
  have := accCost_nonneg m D hC
  unfold traceCost; positivity

theorem Sample.Bounds.weaken (h : r.Bounds Λ B m v) (hΛ : 0 ≤ Λ) (hBC : B ≤ C) :
    r.Bounds Λ C m v :=
  fun α hα => (h α hα).trans (mul_le_mul_of_nonneg_right hBC (pow_nonneg hΛ _))

theorem Solution.slices (s : Solution p f) (hT : 0 < T) (hT1 : T ≤ 1)
    (hH : H * T^2 ≤ 1) (hD : 1 ≤ D) (hL : 0 ≤ L) (hf : Regular T f)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hG : Pointwise T Λ C m (gram p)) (hJ : Pointwise T Λ C m (skew p))
    (hW : Pointwise T Λ C m (twice p)) (hg : Pointwise T Λ B m (pullForce p f))
    {t : ℝ} (ht : t ∈ I(T)) :
    (Sample.slice ht).Bounds Λ (T * (traceCost m D L C * B)) m s.v ∧
    (Sample.slice ht).Bounds Λ (sliceCost m D L C * B) m (accel T s.v) := by
  have g := (Sample.slab T).of_pointwise hΛ hB hg
  rw [Sample.mass_slab hT] at g
  have v := s.velocity_slab hT hT1 hH hD hL hf hΛ hC (by positivity) hG hJ g
  have c := velCost_nonneg m D L hC
  have d := traceCost_nonneg m D L hC
  have v' := v.weaken hΛ (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity : 0 ≤ √T * B) hT1) c)
  have a := s.acceleration_bounds hT hΛ hC (by positivity) (by positivity)
    hG hW g v' (s.compression_slab hT)
  have vt : (Sample.slice ht).Bounds Λ (T * (traceCost m D L C * B)) m s.v := by
    intro α hα
    refine (s.velocity_slice_trace hT α ht).trans
      ((mul_le_mul_of_nonneg_left (a α hα) (Real.sqrt_nonneg _)).trans_eq ?_)
    unfold traceCost
    generalize accCost m D C = A
    generalize velCost m D L C = V
    linear_combination A * B * (1 + 4^m * C * V) * Λ^α.length * Real.sq_sqrt hT.le
  refine ⟨vt, ?_⟩
  have gt := (Sample.slice ht).of_pointwise hΛ hB hg
  rw [Sample.mass_slice ht, Real.sqrt_one, one_mul] at gt
  have vt' := vt.weaken hΛ (mul_le_of_le_one_left (by positivity) hT1)
  have at' := s.acceleration_bounds hT hΛ hC hB (by positivity)
    hG hW gt vt' (fun α => s.compression_slice hT α ht)
  exact at'.weaken hΛ (le_of_eq (by unfold sliceCost; ring))

end
end FractalPaper.Endpoint
