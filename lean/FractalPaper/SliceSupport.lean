import FractalPaper.SliceFlow
import FractalPaper.SliceBall
import FractalPaper.BandDomain
import FractalPaper.BandSchedule

/-! A spatial slice of the gradient increment. The domains depend on t
and are transported by the old velocity field at that same time. -/

open Set MeasureTheory TorusEuler
open scoped Real ENNReal

namespace FractalPaper.Bands

open Handover Control Control.Seed

private theorem count_union {ι : Type*} [Fintype ι] {A : ι → Set Vec3}
    (disj : Pairwise fun i k => Disjoint (A i) (A k)) (x : Vec3) :
    (∑ i, (A i).indicator (fun _ => (1:ℝ)) x) =
      (⋃ i, A i).indicator (fun _ => (1:ℝ)) x := by
  classical
  by_cases hx : x ∈ ⋃ i, A i
  · rw [indicator_of_mem hx]
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),indicator_of_mem hi]
    exact fun k _ ne => indicator_of_notMem (fun hk => disjoint_left.mp (disj ne) hk hi) _
  · rw [indicator_of_notMem hx]
    exact Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)) _

private theorem union_mass {ι : Type*} [Fintype ι] (z : ι → Vec3) {r : ℝ} (hr : 0 < r)
    {F : Vec3 → Vec3} (hf : MeasurePreserving F volume volume)
    (he : ∀ n x, F (x + latticeVector n) = F x + latticeVector n) :
    let A := ⋃ i, Bumps.S (z i) ((2*π)⁻¹*r)
    MeasurableSet (F ⁻¹' A) ∧ torusMeasure (F ⁻¹' A) ≤ ENNReal.ofReal (Fintype.card ι * r^3) := by
  have hm := MeasurableSet.iUnion fun i => (Bumps.closed (z i) ((2*π)⁻¹*r)).measurableSet
  refine ⟨hm.preimage hf.measurable,?_⟩
  have inv (n : Fin 3 → ℤ) (x : Vec3) :
      x + latticeVector n ∈ ⋃ i, Bumps.S (z i) ((2*π)⁻¹*r) ↔
      x ∈ ⋃ i, Bumps.S (z i) ((2*π)⁻¹*r) := by
    have e : toUnitTorus (x + latticeVector n) = toUnitTorus x :=
      (toUnitTorus_eq_iff _ _).mpr ⟨n,rfl⟩
    simp only [mem_iUnion,Bumps.S,mem_preimage,e]
  rw [FractalPaper.Domain.periodic_preimage_measurable hf he hm inv]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => slice_ball_mass (z i) hr).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

/-- The global truncation error is kept outside the transported support. -/
theorem slice_support (S : Stage p₀ u Hv W j I)
    (ht : t ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) j)) :
    ∃ E : Set Vec3, MeasurableSet E ∧
      torusMeasure E ≤ ENNReal.ofReal (Fintype.card I.Index * (ρ p₀ u W j)^3) ∧
      ∀ x : Vec3, ‖fderiv ℝ (S.Y t - S.U t) ((2*π) • x)‖ ≤
        6*Parameters.M (Real.log (p₀*u)) j * E.indicator (fun _ => (1:ℝ)) x +
          (Real.exp (scaleQ p₀ u W (j+1)))^(-(1/3:ℝ)) := by
  classical
  let L := Real.exp (scaleQ p₀ u W j)
  let M := Parameters.M (Real.log (p₀*u)) j
  let F := chartFlow (2*π) S.X t 0
  let z := centers (2*π) I.z
  let r := radius (2*π) L (M^10)
  let A (i : I.Index) := Bumps.S (z i) r
  let E := F ⁻¹' (⋃ i, A i)
  have hc : 0 < 2*π := by positivity
  have hr : r = (2*π)⁻¹ * ρ p₀ u W j := by rw [radius_eq]; rfl
  have hr' : 0 < r := by rw [hr]; exact mul_pos (inv_pos.mpr hc) (radius_pos _ _ _ _)
  have disj : Pairwise fun i k => Disjoint (A i) (A k) := fun i k ne =>
    Bumps.disjoint hr' (by linarith only [hr']) (chart_sep hc S.packets.sep i k ne)
  obtain ⟨hf,he,hl,hi⟩ := slice_flow S ht
  have mass := union_mass z (radius_pos p₀ u W j) hf he
  rw [← hr] at mass
  refine ⟨E,mass.1,mass.2,fun x => ?_⟩
  have eq : (∑ i, (S.X 0 t '' packetSet L (M^10) (I.z i)).indicator
      (fun _ => (1:ℝ)) ((2*π) • x)) = E.indicator (fun _ => (1:ℝ)) x := by
    refine Eq.trans ?_ (count_union disj (F x))
    exact Finset.sum_congr rfl fun i _ => if_congr (slice_packet_image hl hi (I.z i) x) rfl rfl
  refine (S.grad t ht ((2*π) • x)).trans (add_le_add_left ?_ _)
  have hm : 0 < M := Real.exp_pos _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hm.le)
  split
  · exact indicator_nonneg (fun _ _ => zero_le_one) _
  · exact eq.le

end FractalPaper.Bands
