import FractalPaper.Background

/-! The mean and its material derivative use the same label solution.
The pressure estimate follows by subtraction in the original equation,
so there is no second use of the Sobolev embedding. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

variable {K : ℝ} {U f b : Velocity} {X : ℝ → Velocity} {q : Pressure}

def meanCost (m : ℕ) (K : ℝ) :=
  let n := m+2
  transportCost m (parentCost n K) *
    labelCost m K K (parentCost n K) * changeCost n K

def totalCost (m : ℕ) (K : ℝ) :=
  (1 + (3 + 2^m * rate m K) * meanCost m K) * 3^(m+2)

def outputNorm (T Λ : ℝ) (m : ℕ) (U b : Velocity) (q : Pressure) :=
  T⁻¹ * uniform T Λ m b + uniform T Λ m (terminalMaterialStep 0 T U b) +
    uniform T Λ m (fun t => gradient (q t))

namespace Background

variable (h : Background T Λ K H U X)
include h

theorem mean_bound {p : Data T K K H}
    (hF : ∀ t ∈ I(T), ∀ a, p.F (t,toUnitTorus a) = fderiv ℝ (X 0 t) a)
    (hM : ∀ t ∈ I(T), ∀ a, p.M (t,toUnitTorus a) = fderiv ℝ (U t) (X 0 t a))
    (hf : Regular T f) (hg : Regular T (carried X f))
    (s : Solution p (carried X f)) (hB : 0 ≤ B)
    (hfb : ∀ t ∈ I(T), Weighted (m+2) Λ B (f t)) {t : ℝ} (ht : t ∈ I(T)) :
    Weighted m Λ (T * (meanCost m K * Λ^(3/2:ℝ) * B)) (inSpace X s.b t) ∧
    Weighted m Λ (meanCost m K * Λ^(3/2:ℝ) * B)
      (terminalMaterialStep 0 T U (inSpace X s.b) t) := by
  have hp := parentCost_one (m+2) h.size
  have hl := zero_le_one.trans h.freq
  have hk := zero_le_one.trans h.size
  have hc := changeCost_pos (m+2) h.size
  have hz := labelCost_nonneg m K K hp
  have prep := fun t ht => h.prepare hF hM (m+2) (t := t) ht
  obtain ⟨hv, ha⟩ := s.label_bound h.pos h.short h.small h.size hk hg h.freq hp
    (mul_nonneg hc.le hB) (fun u hu => (prep u hu).1) (fun u hu => (prep u hu).2.1)
    (fun u hu => h.carry hu (atTime hf hu) (hfb u hu)) ht
  obtain ⟨hft, hmt, hyt⟩ := prep t ht
  obtain ⟨hb, hd⟩ := s.transport_bounds h.pos h.short h.flow h.smooth h.periodic ht
    h.freq hp (by positivity) (hft.lower_order (by omega : m ≤ m+2))
    (hmt.lower_order (by omega)) (fun j hj hjm => hyt j hj (by omega)) hv ha
  exact ⟨hb.mono hl (by unfold meanCost; exact le_of_eq (by ring)),
    hd.mono hl (by unfold meanCost; exact le_of_eq (by ring))⟩

theorem pressure_bound (hf : Regular T f) (hb : Regular T b)
    (he : ∀ t ∈ I(T), ∀ x, terminalMaterialStep 0 T U b t x +
      fderiv ℝ (U t) x (b t x) + gradient (q t) x = f t x)
    {t : ℝ} (ht : t ∈ I(T)) (hft : Weighted m Λ B (f t))
    (hbt : Weighted m Λ (T * C) (b t)) (hdt : Weighted m Λ C (terminalMaterialStep 0 T U b t)) :
    Weighted m Λ (B + (C + 2^m * rate m K * C)) (gradient (q t)) ∧
    ContDiff ℝ ∞ (gradient (q t)) := by
  have hl := zero_le_one.trans h.freq
  have hbt' := hbt.mono hl (mul_le_of_le_one_left hdt.nonneg h.short)
  have cd := atTime (terminal_contDiffOn_materialStep h.pos h.smooth hb) ht
  have cu : ContDiff ℝ ∞ (fderiv ℝ (U t)) := (atTime h.smooth ht).fderiv_right (by simp)
  have cb := atTime hb ht
  have cp := cu.clm_apply cb
  have ab := (h.gradient_bound m ht).apply hbt' hl cu cb
  have eq : gradient (q t) = f t - (terminalMaterialStep 0 T U b t +
      (fun x => fderiv ℝ (U t) x (b t x))) := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [← he t ht x]
    abel
  rw [eq]
  exact ⟨hft.sub (hdt.add ab cd cp) (atTime hf ht) (cd.add cp),
    (atTime hf ht).sub (cd.add cp)⟩

/-- The order-independent witnesses b and q satisfy the three-term inequality.
The two extra derivatives are requested only of f. -/
theorem estimate {p : Data T K K H}
    (hF : ∀ t ∈ I(T), ∀ a, p.F (t,toUnitTorus a) = fderiv ℝ (X 0 t) a)
    (hM : ∀ t ∈ I(T), ∀ a, p.M (t,toUnitTorus a) = fderiv ℝ (U t) (X 0 t a))
    (hf : Regular T f) (hfp : ∀ t ∈ I(T), SpatiallyPeriodic (f t))
    (hg : Regular T (carried X f)) (s : Solution p (carried X f))
    (he : ∀ t ∈ I(T), ∀ x, terminalMaterialStep 0 T U (inSpace X s.b) t x +
      fderiv ℝ (U t) x (inSpace X s.b t x) + gradient (q t) x = f t x) (m : ℕ) :
    outputNorm T Λ m U (inSpace X s.b) q ≤
      totalCost m K * Λ^(3/2:ℝ) * uniform T Λ (m+2) f := by
  let A := 3^(m+2) * uniform T Λ (m+2) f
  let M := meanCost m K * Λ^(3/2:ℝ) * A
  have ha : 0 ≤ A := mul_nonneg (by positivity) (uniform_nonneg h.pos h.freq _ hf hfp)
  have fbound (u : ℝ) (hu : u ∈ I(T)) : Weighted (m+2) Λ A (f u) :=
    weighted_uniform h.pos h.freq _ hf hfp hu
  have cb := smooth_inSpace h.pos h.flow h.smooth h.periodic s.hb
  have cd := terminal_contDiffOn_materialStep h.pos h.smooth cb
  have pair := fun t ht => h.mean_bound hF hM hf hg s ha fbound (t := t) ht
  have hb : uniform T Λ m (inSpace X s.b) ≤ T * M :=
    uniform_le h.pos h.freq (fun t ht => (pair t ht).1) (fun _ ht => atTime cb ht)
  have hd : uniform T Λ m (terminalMaterialStep 0 T U (inSpace X s.b)) ≤ M :=
    uniform_le h.pos h.freq (fun t ht => (pair t ht).2) (fun _ ht => atTime cd ht)
  have qp := fun t ht => h.pressure_bound hf cb he ht
    ((fbound t ht).lower_order (by omega : m ≤ m+2)) (pair t ht).1 (pair t ht).2
  have hq : uniform T Λ m (fun u => gradient (q u)) ≤ A + (M + 2^m * rate m K * M) :=
    uniform_le h.pos h.freq (fun t ht => (qp t ht).1) (fun t ht => (qp t ht).2)
  have hbt : T⁻¹ * uniform T Λ m (inSpace X s.b) ≤ M :=
    (inv_mul_le_iff₀ h.pos).mpr hb
  have hl : 1 ≤ Λ^(3/2:ℝ) := Real.one_le_rpow h.freq (by norm_num)
  refine (add_le_add (add_le_add hbt hd) (hq.trans (add_le_add
    (le_mul_of_one_le_left ha hl) le_rfl))).trans_eq ?_
  unfold M A totalCost
  ring

end Background

end
end FractalPaper.Endpoint
