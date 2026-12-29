import FractalPaper.MatRowJet
import FractalPaper.RieszJacobian
import FractalPaper.SliceTrace

/-! The Jacobians of all material iterates are Cauchy at the terminal time in
every Lebesgue norm. The divergence and the antisymmetric part of the next
Jacobian are polynomials in the lower ones, so Hölder's inequality and the
bound for the Riesz transforms give one step of the induction. -/
open Filter Set MeasureTheory TorusEuler
open scoped ContDiff ENNReal NNReal Topology

namespace FractalPaper.Material
noncomputable section

open Endpoint.JetIdentities Riesz

variable {T : ℝ} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The Lebesgue distance of two time slices, with exponent 2, 4, 8, … -/
def gap (n : ℕ) (A : ℝ → Vec3 → E) (z : ℝ × ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => A z.1 x - A z.2 x) (ex n) torusMeasure

/-- Cauchy at the terminal time in every Lebesgue norm. -/
def Tame (T : ℝ) (A : ℝ → Vec3 → E) : Prop := (∀ s ∈ Ico 0 T, Continuous (A s)) ∧
  ∀ n, Tendsto (gap n A) ((𝓝[<] T) ×ˢ (𝓝[<] T)) (𝓝 0)

theorem early (pos : 0 < T) : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := Ico_mem_nhdsLT pos

theorem early₂ (pos : 0 < T) :
    ∀ᶠ z : ℝ × ℝ in (𝓝[<] T) ×ˢ (𝓝[<] T), z.1 ∈ Ico 0 T ∧ z.2 ∈ Ico 0 T :=
  (tendsto_fst.eventually (early pos)).and (tendsto_snd.eventually (early pos))

omit [NormedSpace ℝ E] in
theorem cell_finite {f : Vec3 → E} (hf : Continuous f) (p : ℝ≥0∞) :
    eLpNorm f p torusMeasure ≠ ⊤ := by
  obtain ⟨B, hB⟩ := isCompact_centeredCell.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure torusMeasure := ⟨by rw [torusMeasure_univ]; simp⟩
  have cell : ∀ᵐ x ∂torusMeasure, x ∈ centeredCell :=
    ae_restrict_mem isCompact_centeredCell.measurableSet
  exact (MemLp.of_bound hf.aestronglyMeasurable B (cell.mono hB)).2.ne

namespace Tame

variable {A : ℝ → Vec3 → E} {B : ℝ → Vec3 → F}

omit [NormedSpace ℝ E] in
theorem squeeze (hA : ∀ s ∈ Ico 0 T, Continuous (A s)) (pos : 0 < T) {f : ℕ → ℝ × ℝ → ℝ≥0∞}
    (hf : ∀ n, Tendsto (f n) ((𝓝[<] T) ×ˢ (𝓝[<] T)) (𝓝 0))
    (le : ∀ n, ∀ᶠ z : ℝ × ℝ in (𝓝[<] T) ×ˢ (𝓝[<] T), z.1 ∈ Ico 0 T → z.2 ∈ Ico 0 T →
      gap n A z ≤ f n z) : Tame T A :=
  ⟨hA, fun n => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf n)
    (.of_forall fun _ => bot_le) (((le n).and (early₂ pos)).mono fun _ h => h.1 h.2.1 h.2.2)⟩

omit [NormedSpace ℝ E] in
theorem bounded (hA : Tame T A) (pos : 0 < T) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ s in 𝓝[<] T, eLpNorm (A s) (ex n) torusMeasure ≤ C := by
  have h := ((hA.2 n).eventually (gt_mem_nhds one_pos)).and (early₂ pos)
  obtain ⟨s₀, hs⟩ := (h.curry).exists
  obtain ⟨r, hr⟩ := hs.exists
  refine ⟨1 + eLpNorm (A s₀) (ex n) torusMeasure,
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, cell_finite (hA.1 _ hr.2.1) _⟩, ?_⟩
  filter_upwards [hs] with s hs
  have c0 := (hA.1 _ hs.2.1).aestronglyMeasurable (μ := torusMeasure)
  have c1 := (hA.1 _ hs.2.2).aestronglyMeasurable (μ := torusMeasure)
  have e : A s = fun x => (A s x - A s₀ x) + A s₀ x := funext fun x => (sub_add_cancel ..).symm
  rw [e]
  refine (eLpNorm_add_le (c1.sub c0) c0 Fact.out).trans (add_le_add ?_ le_rfl)
  exact (eLpNorm_sub_comm (A s) (A s₀) _ _).trans_le hs.1.le

/-- The Sobolev trace of the solution supplies the first case. -/
theorem of_trace {u : Velocity} (pos : 0 < T) (c : ∀ s ∈ Ico 0 T, Continuous (fderiv ℝ (u s)))
    (h : ∀ p : ℝ≥0, 1 ≤ p → SobolevTrace u T p) : Tame T (fun s => fderiv ℝ (u s)) := by
  have last := right_mem_Icc.mpr pos.le
  have lim (n : ℕ) : Tendsto (fun s => eLpNorm (fun x => fderiv ℝ (u s) x - fderiv ℝ (u T) x)
      (ex n) torusMeasure) (𝓝[<] T) (𝓝 0) := by
    have hn : ((2 ^ (n+1) : ℝ≥0) : ℝ≥0∞) = ex n := by simp [ex]
    have k := (h (2 ^ (n+1)) (one_le_pow₀ one_le_two) T last).2.2.2
    rw [hn] at k
    exact k.mono_left (nhdsWithin_le_iff.mpr ((early pos).mono fun _ hs => Ico_subset_Icc_self hs))
  refine squeeze c pos (fun n => by
    simpa using ((lim n).comp tendsto_fst).add ((lim n).comp tendsto_snd)) fun n => .of_forall
      fun z h1 h2 => ?_
  have m := (h 1 le_rfl T last).2.1.1
  have b := eLpNorm_sub_le ((c _ h1).aestronglyMeasurable.sub m) ((c _ h2).aestronglyMeasurable.sub m)
    (p := ex n) Fact.out
  rw [sub_sub_sub_cancel_right] at b
  exact b

theorem linear (hA : Tame T A) (pos : 0 < T) (Q : E →L[ℝ] F) : Tame T (fun s x => Q (A s x)) := by
  refine squeeze (fun s hs => Q.continuous.comp (hA.1 s hs)) pos
    (f := fun n z => ENNReal.ofReal ‖Q‖ * gap n A z)
    (fun n => by simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hA.2 n) (.inr ENNReal.ofReal_ne_top))
    fun n => .of_forall fun z _ _ => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (.of_forall fun x => by rw [← map_sub]; exact Q.le_opNorm _) _

omit [NormedSpace ℝ E] in
theorem sub {B : ℝ → Vec3 → E} (hA : Tame T A) (hB : Tame T B) (pos : 0 < T) :
    Tame T (fun s x => A s x - B s x) := by
  refine squeeze (fun s hs => (hA.1 s hs).sub (hB.1 s hs)) pos (f := fun n z => gap n A z + gap n B z)
    (fun n => by simpa using (hA.2 n).add (hB.2 n)) fun n => .of_forall fun z h1 h2 => ?_
  refine (congrArg (eLpNorm · (ex n) torusMeasure) (funext fun x => ?_)).trans_le
    (eLpNorm_sub_le (((hA.1 _ h1).sub (hA.1 _ h2)).aestronglyMeasurable)
      (((hB.1 _ h1).sub (hB.1 _ h2)).aestronglyMeasurable) Fact.out)
  simp only [Pi.sub_apply]
  abel

theorem mul {A B : ℝ → Vec3 → End3} (hA : Tame T A) (hB : Tame T B) (pos : 0 < T) :
    Tame T (fun s x => A s x * B s x) := by
  choose a ha hA' using hA.bounded pos
  choose b hb hB' using hB.bounded pos
  refine squeeze (fun s hs => (hA.1 s hs).mul (hB.1 s hs)) pos
    (f := fun n z => gap (n+1) A z * b (n+1) + a (n+1) * gap (n+1) B z) (fun n => ?_) fun n => ?_
  · simpa using (ENNReal.Tendsto.mul_const (hA.2 (n+1)) (.inr (hb (n+1)))).add
      (ENNReal.Tendsto.const_mul (hB.2 (n+1)) (.inr (ha (n+1))))
  filter_upwards [tendsto_snd.eventually (hA' (n+1)), tendsto_fst.eventually (hB' (n+1))]
    with z h1 h2 t1 t2
  have hold {f g : Vec3 → End3} (hf : Continuous f) (hg : Continuous g) :
      eLpNorm (fun x => f x * g x) (ex n) torusMeasure ≤
        eLpNorm f (ex (n+1)) torusMeasure * eLpNorm g (ex (n+1)) torusMeasure := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (r := ex n) (p := ex (n+1)) (q := ex (n+1))
      (μ := torusMeasure) hf.aestronglyMeasurable hg.aestronglyMeasurable (fun a b => a * b) 1
      (.of_forall fun x => by simpa using norm_mul_le (f x) (g x))
  have cA := (hA.1 _ t1).sub (hA.1 _ t2)
  have cB := (hB.1 _ t1).sub (hB.1 _ t2)
  have e : (fun x => A z.1 x * B z.1 x - A z.2 x * B z.2 x) =
      (fun x => (A z.1 x - A z.2 x) * B z.1 x) + fun x => A z.2 x * (B z.1 x - B z.2 x) :=
    funext fun x => by simp only [Pi.add_apply]; noncomm_ring
  rw [gap, e]
  refine (eLpNorm_add_le (cA.mul (hB.1 _ t1)).aestronglyMeasurable
    ((hA.1 _ t2).mul cB).aestronglyMeasurable Fact.out).trans (add_le_add ?_ ?_)
  · exact (hold cA (hB.1 _ t1)).trans (mul_le_mul_right h2 _)
  · exact (hold (hA.1 _ t2) cB).trans (mul_le_mul_left h1 _)

end Tame

variable {u : Velocity} {p : Pressure}

theorem Expr.tame (pos : 0 < T) {n : ℕ} (P : Expr) (le : P.Below n)
    (ih : ∀ i < n, Tame T (fun s x => matrices T u s x i)) :
    Tame T (fun s x => P.eval (matrices T u s x)) := by
  induction P with
  | zero => exact ⟨fun _ _ => continuous_const, fun n => tendsto_const_nhds.congr fun z => by simp [gap, eval]⟩
  | coord j => exact ih j le
  | sub a b ha hb => exact (ha le.1).sub (hb le.2) pos
  | mul a b ha hb => exact (ha le.1).mul (hb le.2) pos

/-- Every material Jacobian is Cauchy in every Lebesgue norm. -/
theorem material_tame (e : IsEulerSolution T u p) (h0 : Tame T (fun s => fderiv ℝ (u s))) (n : ℕ) :
    Tame T (fun s x => matrices T u s x n) := by
  have pos := e.time_pos
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have d := ((divExpr n).tame pos (lower_orders n).1 ih).linear pos traceMap
      have k := ((skewExpr n).tame pos (lower_orders n).2 ih).linear pos
        (ContinuousLinearMap.id ℝ End3 - adjMap)
      choose C hC bound using jacobian_bound
      refine Tame.squeeze (fun s hs => (field_smooth e (n+1) hs).continuous_fderiv (by simp)) pos
        (f := fun m z => C m * (gap m _ z + gap m _ z)) (fun m => by
          simpa using ENNReal.Tendsto.const_mul ((d.2 m).add (k.2 m)) (.inr (hC m)))
        fun m => .of_forall fun z h1 h2 => ?_
      have s1 := field_smooth e (n+1) h1
      have s2 := field_smooth e (n+1) h2
      have b := bound m (fun x => field T u (n+1) z.1 x - field T u (n+1) z.2 x) (s1.sub s2)
        fun j x => by simp only [field_periodic e h1 _ j x, field_periodic e h2 _ j x]
      have eq (x : Vec3) : fderiv ℝ (fun x => field T u (n+1) z.1 x - field T u (n+1) z.2 x) x =
          matrices T u z.1 x (n+1) - matrices T u z.2 x (n+1) :=
        fderiv_fun_sub (s1.differentiable (by simp) x) (s2.differentiable (by simp) x)
      rw [funext eq] at b
      have tr (x : Vec3) : traceMap (matrices T u z.1 x (n+1) - matrices T u z.2 x (n+1)) =
          traceMap ((divExpr n).eval (matrices T u z.1 x)) -
            traceMap ((divExpr n).eval (matrices T u z.2 x)) := by
        rw [map_sub, (divergence_skew e h1 n x).1, (divergence_skew e h2 n x).1]
      have sk (x : Vec3) : matrices T u z.1 x (n+1) - matrices T u z.2 x (n+1) -
          adjMap (matrices T u z.1 x (n+1) - matrices T u z.2 x (n+1)) =
          (ContinuousLinearMap.id ℝ End3 - adjMap) ((skewExpr n).eval (matrices T u z.1 x)) -
            (ContinuousLinearMap.id ℝ End3 - adjMap) ((skewExpr n).eval (matrices T u z.2 x)) := by
        have k1 := (divergence_skew e h1 n x).2
        have k2 := (divergence_skew e h2 n x).2
        rw [map_sub, sub_sub_sub_comm]
        exact congrArg₂ (· - ·) k1 k2
      simp only [tr, sk] at b
      exact b

end
end FractalPaper.Material
