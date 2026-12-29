import FractalPaper.PersistFourier
import FractalPaper.WordBounds

/-! Time derivative of the L² norm of an ordered spatial derivative along a
periodic Euler flow. Transport by the velocity and the pressure gradient have
zero pairing, so that only the commutator with the advection term remains. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

open Endpoint
open Endpoint.JetIdentities

/-- The advection term of a field in its own direction. -/
def adv (v : Vec3 → Vec3) : Vec3 → Vec3 := fun x => fderiv ℝ v x (v x)

def defect (α : Word) (v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  spatialDerivativeWord α (adv v) x - fderiv ℝ (spatialDerivativeWord α v) x (v x)

/-- The squared L² norm of one ordered derivative. -/
def part (α : Word) (v : Vec3 → Vec3) : ℝ :=
  ∫ x in centeredCell, ‖spatialDerivativeWord α v x‖ ^ 2

def rate (α : Word) (v : Vec3 → Vec3) : ℝ :=
  -2 * ∫ x in centeredCell, ⟪spatialDerivativeWord α v x, defect α v x⟫_ℝ

/-- Integrals over the cell depend continuously on time. -/
theorem continuousOn_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Vec3 → E} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ (univ : Set Vec3))) :
    ContinuousOn (fun t => ∫ x in centeredCell, F t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (t : Icc a b) x => F t x)
    (hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun z => ⟨z.1.2, mem_univ _⟩) isCompact_centeredCell

lemma smooth_adv {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (adv v) :=
  (hv.fderiv_right (by simp)).clm_apply hv

lemma smooth_defect {v : Vec3 → Vec3} (hv : ContDiff ℝ ∞ v) (α : Word) :
    ContDiff ℝ ∞ (defect α v) :=
  (smooth_word (smooth_adv hv) α).sub (((smooth_word hv α).fderiv_right (by simp)).clm_apply hv)

lemma cell_integrable {E : Type*} [NormedAddCommGroup E] {g : Vec3 → E} (hg : Continuous g) :
    IntegrableOn g centeredCell :=
  hg.continuousOn.integrableOn_compact isCompact_centeredCell

variable {T : ℝ} {u : Velocity} {P : Pressure}

theorem slab_rate (h : IsEulerSolution T u P) {S : ℝ} (hS : 0 < S) (hST : S < T) (α : Word) :
    (∀ t ∈ Icc 0 S, HasDerivWithinAt (fun s => part α (u s)) (rate α (u t)) (Icc 0 S) t) ∧
      ContinuousOn (fun t => rate α (u t)) (Icc 0 S) := by
  have hs : Icc 0 S ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hST⟩
  have hu : Regular S u := h.smooth_velocity.mono (prod_mono_left hs)
  have hP : Regular S P := h.smooth_pressure.mono (prod_mono_left hs)
  let A : Coef := fun t x => fderiv ℝ (u t) x
  have hA : Regular S A := terminal_contDiffOn_spaceDerivative hS hu
  let W : Velocity := fun t => -(act A u t) - gradient (P t)
  have hG : Regular S (fun t => gradient (P t)) := smooth_gradient hS hP
  have hW : Regular S W := (smooth_act hA hu).neg.sub hG
  have hd : ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun r => u r x) (W t x) (Icc 0 S) t := by
    intro t ht x
    refine ((h.hasDerivWithinAt_velocity (hs ht) x).mono hs).congr_deriv ?_
    have hm := h.momentum t (hs ht) x
    change _ = -(fderiv ℝ (u t) x (u t x)) - gradient (P t) x
    rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← hm]
    abel
  have hj : Regular S (jet α u) := smooth_jet hS hu α
  have hjW : Regular S (jet α W) := smooth_jet hS hW α
  have c1 : ContinuousOn (fun z : ℝ × Vec3 => ‖jet α u z.1 z.2‖ ^ 2)
      (Icc 0 S ×ˢ (univ : Set Vec3)) := hj.continuousOn.norm.pow 2
  refine ⟨fun t ht => ?_, ?_⟩
  · refine (hasDerivWithinAt_integral_prod_Icc (F := fun s x => ‖jet α u s x‖ ^ 2)
      (D := fun s x => 2 * ⟪jet α u s x, jet α W s x⟫_ℝ) isCompact_centeredCell ht
      (c1.mono (prod_mono_right (subset_univ _)))
      ((continuousOn_const.mul (hj.continuousOn.inner hjW.continuousOn)).mono
        (prod_mono_right (subset_univ _)))
      (fun s hs' x _ => (derivative_jet hS hu hd α s hs' x).norm_sq)).congr_deriv ?_
    have hut := atTime hu ht
    have hPt := atTime hP ht
    have hw := smooth_word hut α
    have hwp := periodic_word hut (h.periodic_velocity t (hs ht)) α
    have hdiv : ∀ x, divergence (spatialDerivativeWord α (u t)) x = 0 := by
      have h0 : divergence (u t) = 0 := funext (h.incompressible t (hs ht))
      intro x
      rw [← word_divergence hut, h0, word_zero]
      rfl
    have h1 := integral_inner_advection_centeredCell_eq_zero (hw.of_le (by simp))
      (hut.of_le (by simp)) hwp (h.periodic_velocity t (hs ht)) (h.incompressible t (hs ht))
    have h2 := integral_inner_gradient_centeredCell_eq_zero (hw.of_le (by simp))
      ((smooth_word hPt α).of_le (by simp)) hwp
      (periodic_word hPt (h.periodic_pressure t (hs ht)) α) hdiv
    have hsplit : ∀ x, 2 * ⟪jet α u t x, jet α W t x⟫_ℝ =
        -2 * ⟪spatialDerivativeWord α (u t) x, defect α (u t) x⟫_ℝ +
        (-2 * ⟪spatialDerivativeWord α (u t) x,
          fderiv ℝ (spatialDerivativeWord α (u t)) x (u t x)⟫_ℝ +
        -2 * ⟪spatialDerivativeWord α (u t) x,
          gradient (spatialDerivativeWord α (P t)) x⟫_ℝ) := by
      intro x
      have e : jet α W t x = -(spatialDerivativeWord α (adv (u t)) x) -
          gradient (spatialDerivativeWord α (P t)) x := by
        have hg : ContDiff ℝ ∞ (gradient (P t)) := atTime hG ht
        have ha := smooth_adv hut
        change spatialDerivativeWord α (-(adv (u t)) - gradient (P t)) x = _
        have hna : ContDiff ℝ ∞ (-(adv (u t))) := ha.neg
        rw [word_sub hna hg, word_gradient hPt]
        have hn : spatialDerivativeWord α (-(adv (u t))) = -spatialDerivativeWord α (adv (u t)) :=
          word_linear ha (-ContinuousLinearMap.id ℝ Vec3) α
        rw [hn]
        rfl
      rw [e]
      simp only [defect, inner_sub_right, inner_neg_right, jet]
      ring
    simp_rw [hsplit]
    have cu := hut.continuous
    have cw := hw.continuous
    have i1 : IntegrableOn (fun x => -2 * ⟪spatialDerivativeWord α (u t) x,
        defect α (u t) x⟫_ℝ) centeredCell :=
      cell_integrable (continuous_const.mul (cw.inner (smooth_defect hut α).continuous))
    have i2 : IntegrableOn (fun x => -2 * ⟪spatialDerivativeWord α (u t) x,
        fderiv ℝ (spatialDerivativeWord α (u t)) x (u t x)⟫_ℝ) centeredCell :=
      cell_integrable (continuous_const.mul (cw.inner
        ((hw.continuous_fderiv (by simp)).clm_apply cu)))
    have i3 : IntegrableOn (fun x => -2 * ⟪spatialDerivativeWord α (u t) x,
        gradient (spatialDerivativeWord α (P t)) x⟫_ℝ) centeredCell :=
      cell_integrable (continuous_const.mul (cw.inner
        ((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp
          ((smooth_word hPt α).continuous_fderiv (by simp)))))
    have i4 : IntegrableOn (fun x => -2 * ⟪spatialDerivativeWord α (u t) x,
        fderiv ℝ (spatialDerivativeWord α (u t)) x (u t x)⟫_ℝ + -2 * ⟪spatialDerivativeWord α (u t) x,
        gradient (spatialDerivativeWord α (P t)) x⟫_ℝ) centeredCell := i2.add i3
    rw [integral_add i1 i4, integral_add i2 i3, integral_const_mul, integral_const_mul,
      integral_const_mul, h1, h2, rate]
    simp
  · unfold rate
    refine continuousOn_const.mul (continuousOn_cell
      (F := fun t x => ⟪spatialDerivativeWord α (u t) x, defect α (u t) x⟫_ℝ) ?_)
    have hB : Regular S (fun t x => fderiv ℝ (jet α u t) x) :=
      terminal_contDiffOn_spaceDerivative hS hj
    exact hj.continuousOn.inner
      ((smooth_jet hS (smooth_act hA hu) α).sub (smooth_act hB hu)).continuousOn

/-- The same formula on the full half-open lifespan. -/
theorem part_rate (h : IsEulerSolution T u P) (α : Word) :
    (∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => part α (u s)) (rate α (u t)) (Ico 0 T) t) ∧
      ContinuousOn (fun t => rate α (u t)) (Ico 0 T) := by
  have hn : ∀ t ∈ Ico 0 T, ∃ S, 0 < S ∧ S < T ∧ t ∈ Icc 0 S ∧ Icc 0 S ∈ 𝓝[Ico 0 T] t := by
    intro t ht
    obtain ⟨S, h1, h2⟩ := exists_between ht.2
    exact ⟨S, ht.1.trans_lt h1, h2, ⟨ht.1, h1.le⟩, mem_nhdsWithin.mpr
      ⟨Iio S, isOpen_Iio, h1, fun r hr => ⟨hr.2.1, (show r < S from hr.1).le⟩⟩⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> obtain ⟨S, h0, h1, h2, h3⟩ := hn t ht
  · exact ((slab_rate h h0 h1 α).1 t h2).mono_of_mem_nhdsWithin h3
  · exact ((slab_rate h h0 h1 α).2 t h2).mono_of_mem_nhdsWithin h3

end
end FractalPaper.Persist
