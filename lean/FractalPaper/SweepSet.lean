import FractalPaper.SliceSupport

/-! The set swept in the moving frame y by all active supports of one
generation. The active time interval is closed and compact, hence the
swept set is closed. No countable exhaustion of the times is needed. -/

open Set MeasureTheory TorusEuler
open scoped Real ENNReal

namespace FractalPaper.Bands

open Handover Control Control.Seed Endpoint.Period

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

theorem clock_nonneg (q : ℝ) (j : ℕ) : 0 ≤ Parameters.s q j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have := FractalPaper.delayD_pos j
    have := Parameters.refK_pos q j
    have := Parameters.Ω_pos q j
    rw [Parameters.s]
    positivity

/-- The supports of the generation in label coordinates of the unit chart. -/
def packetUnion (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) (I : Labels) : Set Vec3 :=
  ⋃ i, Bumps.S ((2*π)⁻¹ • I.z i) ((2*π)⁻¹ * ρ p₀ u W j)

/-- Points of the frame moving with velocity y that meet a support of
generation j at some time between its launch and t. -/
def sweep (S : Stage p₀ u Hv W j I) (t : ℝ) (y : Vec3) : Set Vec3 :=
  {x | ∃ s ∈ Icc (Parameters.s (Real.log (p₀*u)) (j-1)) t,
    chartFlow (2*π) S.X s 0 (x - s • y) ∈ packetUnion p₀ u W j I}

theorem packetUnion_closed : IsClosed (packetUnion p₀ u W j I) :=
  isClosed_iUnion_of_finite fun _ => Bumps.closed _ _

theorem sweep_closed (S : Stage p₀ u Hv W j I)
    (ht : t ≤ Parameters.T (Real.log (p₀*u)) j) (y : Vec3) : IsClosed (sweep S t y) := by
  let J := Icc (Parameters.s (Real.log (p₀*u)) (j-1)) t
  let F : J × Vec3 → Vec3 := fun z => chartFlow (2*π) S.X z.1 0 (z.2 - (z.1:ℝ) • y)
  have hc : 0 < 2*π := by positivity
  have cont := ((unit_flow hc S.input.flow).contDiffOn_inverseLabelFlow S.input.pos
    (unit_regular (2*π) S.input.smooth)
    (fun s hs => unit_periodic (S.input.periodic s hs))).continuousOn
  have hF : Continuous F := cont.comp_continuous
    (f := fun z : J × Vec3 => ((z.1:ℝ),z.2 - (z.1:ℝ) • y)) (by fun_prop)
    (fun z => ⟨⟨(clock_nonneg _ _).trans z.1.2.1,z.1.2.2.trans ht⟩,mem_univ _⟩)
  have closed := isClosedMap_snd_of_compactSpace _
    ((packetUnion_closed (p₀ := p₀) (u := u) (W := W) (j := j) (I := I)).preimage hF)
  convert closed using 1
  ext x
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨(⟨s,hs⟩,x),h,rfl⟩
  · rintro ⟨⟨s,x'⟩,h,rfl⟩
    exact ⟨s,s.2,h⟩

private theorem count_le {ι : Type*} [Fintype ι] {A : ι → Set Vec3} {B : Set Vec3}
    (disj : Pairwise fun i k => Disjoint (A i) (A k)) {x z : Vec3} (hit : ∀ i, x ∈ A i → z ∈ B) :
    (∑ i, (A i).indicator (fun _ => (1:ℝ)) x) ≤ B.indicator (fun _ => (1:ℝ)) z := by
  classical
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i,hi⟩ := hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),indicator_of_mem hi,
      indicator_of_mem (hit i hi)]
    exact fun k _ ne => indicator_of_notMem (fun hk => disjoint_left.mp (disj ne) hk hi) _
  · push Not at hx
    rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (hx i) _]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- One set serves every time up to t. The bound holds at every point. -/
theorem sweep_gradient (S : Stage p₀ u Hv W j I)
    (ht : t ≤ Parameters.T (Real.log (p₀*u)) j) (y : Vec3) {s : ℝ} (hs : s ∈ Icc 0 t) (x : Vec3) :
    ‖fderiv ℝ (S.Y s - S.U s) ((2*π) • (x - s • y))‖ ≤
      6*Parameters.M (Real.log (p₀*u)) j * (sweep S t y).indicator (fun _ => (1:ℝ)) x +
        (Real.exp (scaleQ p₀ u W (j+1)))^(-(1/3:ℝ)) := by
  have hs' : s ∈ Icc 0 (Parameters.T (Real.log (p₀*u)) j) := ⟨hs.1,hs.2.trans ht⟩
  refine (S.grad s hs' _).trans (add_le_add_left ?_ _)
  have hm : 0 < Parameters.M (Real.log (p₀*u)) j := Real.exp_pos _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hm.le)
  split_ifs with early
  · exact indicator_nonneg (fun _ _ => zero_le_one) _
  have late : Parameters.s (Real.log (p₀*u)) (j-1) ≤ s := by
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · exact hs.1
    · exact le_of_lt (not_le.mp fun h => early ⟨pos.ne',h⟩)
  have hc : 0 < 2*π := by positivity
  have hr' : 0 < Control.radius (2*π) (Real.exp (scaleQ p₀ u W j))
      (Parameters.M (Real.log (p₀*u)) j ^ 10) := by
    unfold Control.radius Parameters.M; positivity
  obtain ⟨_,_,hl,hi⟩ := slice_flow S hs'
  have eq (i : I.Index) := slice_packet_image (L := Real.exp (scaleQ p₀ u W j))
    (K := Parameters.M (Real.log (p₀*u)) j ^ 10) hl hi (I.z i) (x - s • y)
  refine count_le (fun i k ne => disjoint_left.mpr ?_) ?_
  · intro z hz hz'
    obtain ⟨x',rfl⟩ : ∃ x', (2*π) • x' = z := ⟨(2*π)⁻¹ • z,smul_inv_smul₀ hc.ne' z⟩
    exact disjoint_left.mp (Bumps.disjoint hr' (by linarith only [hr'])
      (chart_sep hc S.packets.sep i k ne))
      ((slice_packet_image hl hi (I.z i) x').mp hz) ((slice_packet_image hl hi (I.z k) x').mp hz')
  · intro i hit
    refine ⟨s,⟨late,hs.2⟩,mem_iUnion.mpr ⟨i,?_⟩⟩
    have h := (eq i).mp hit
    rw [Control.radius] at h
    rw [radius_eq]
    exact h

end FractalPaper.Bands
