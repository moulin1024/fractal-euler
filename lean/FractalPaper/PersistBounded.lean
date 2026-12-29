import FractalPaper.PersistHigher
import FractalPaper.PersistGlue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A bound of the energy of order three on the whole lifespan bounds every
spatial derivative and therefore gives a smooth continuation. -/

open MeasureTheory TorusEuler Set Filter
open scoped ContDiff Topology

namespace FractalPaper.Persist

noncomputable section
set_option maxHeartbeats 750000

variable {T : ℝ} {u : Velocity} {P : Pressure}

theorem en_deriv (h : IsEulerSolution T u P) (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => en m (u s)) (enRate m (u t)) (Ico 0 T) t :=
  HasDerivWithinAt.fun_sum fun i _ => (part_rate h (List.replicate m i)).1 t ht

theorem enRate_continuous (h : IsEulerSolution T u P) (m : ℕ) :
    ContinuousOn (fun t => enRate m (u t)) (Ico 0 T) :=
  continuousOn_finsetSum _ fun i _ => (part_rate h (List.replicate m i)).2

/-- A function with non-positive derivative on the lifespan decreases. -/
theorem decreasing {f f' : ℝ → ℝ} (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t)
    (h0 : ∀ t ∈ Ico 0 T, f' t ≤ 0) : AntitoneOn f (Ico 0 T) := by
  have hi : ∀ t ∈ interior (Ico 0 T), HasDerivAt f (f' t) t := fun t ht =>
    (hf t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 T) (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hi t ht).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(hi t ht).deriv]
  exact h0 t (interior_subset ht)

theorem linear_growth {f f' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (f' t) (Ico 0 T) t)
    (h : ∀ t ∈ Ico 0 T, f' t ≤ C * (1 + f t)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    1 + f t ≤ (1 + f 0) * Real.exp (C * t) := by
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => (1 + f s) * Real.exp (-(C * s)))
      (f' s * Real.exp (-(C * s)) + (1 + f s) * (Real.exp (-(C * s)) * (-(C * 1)))) (Ico 0 T) s :=
    fun s hs => ((hf s hs).const_add 1).mul
      (((hasDerivWithinAt_id s _).const_mul C).neg.exp)
  have hn := decreasing hd (fun s hs => by
    have := mul_le_mul_of_nonneg_right (h s hs) (Real.exp_pos (-(C * s))).le
    linarith) ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht ht.1
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hn
  have := mul_le_mul_of_nonneg_right hn (Real.exp_pos (C * t)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this

/-- Conservation of the kinetic energy. -/
theorem en_zero (h : IsEulerSolution T u P) {t : ℝ} (ht : t ∈ Ico 0 T) :
    en 0 (u t) = en 0 (u 0) := by
  have h0 : ∀ v : Vec3 → Vec3, enRate 0 v = 0 := by
    intro v
    have hd : defect [] v = 0 := funext fun x => sub_self (fderiv ℝ v x (v x))
    simp [enRate, rate, hd]
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, h.time_pos⟩
  have hd := fun s (hs : s ∈ Ico 0 T) => en_deriv h 0 hs
  have h1 := decreasing hd (fun s _ => (h0 _).le) hz ht ht.1
  have h2 := decreasing (fun s hs => (hd s hs).neg) (fun s _ => by rw [h0, neg_zero]) hz ht ht.1
  exact le_antisymm h1 (neg_le_neg_iff.mp h2)

variable (h : IsEulerSolution T u P)
include h

theorem energies_bounded {K : ℝ} (hK : ∀ t ∈ Ico 0 T, en 3 (u t) ≤ K) (m : ℕ) :
    ∃ B, ∀ t ∈ Ico 0 T, en m (u t) ≤ B := by
  have hs := fun t (ht : t ∈ Ico 0 T) => h.contDiff_velocity_slice ht
  have hp := h.periodic_velocity
  rcases Nat.lt_or_ge m 3 with hm | hm
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ⟨_, fun t ht => (en_zero h ht).le⟩
    · exact ⟨K, fun t ht => (en_mono (hs t ht) (hp t ht) hm0 hm.le).trans (hK t ht)⟩
  induction m, hm using Nat.le_induction with
  | base => exact ⟨K, hK⟩
  | succ m hm ih =>
    obtain ⟨B, hB⟩ := ih
    let E := en 0 (u 0)
    let G := VectorEmbedding.C 1 * √(E + max K 0)
    have hG : ∀ t ∈ Ico 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ G := by
      intro t ht x
      rw [← jet_one]
      refine (jet_sup (hs t ht) (hp t ht) le_rfl x).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (VectorEmbedding.C_pos 1).le)
      rw [en_zero h ht]
      exact add_le_add le_rfl ((hK t ht).trans (le_max_left _ _))
    have hG0 : 0 ≤ G := mul_nonneg (VectorEmbedding.C_pos 1).le (Real.sqrt_nonneg _)
    obtain ⟨C, hC, hr⟩ := rate_high (m := m + 1) (K := max E B) (by omega) hG0
      (le_max_of_le_left (en_nonneg 0 (u 0)))
    refine ⟨(1 + en (m + 1) (u 0)) * Real.exp (C * T), fun t ht => ?_⟩
    have hg := linear_growth (fun s hs' => en_deriv h (m + 1) hs')
      (fun s hs' => hr (u s) (hs s hs') (hp s hs') (hG s hs')
        ((en_zero h hs').le.trans (le_max_left _ _)) ((hB s hs').trans (le_max_right _ _))) ht
    have h1 := en_nonneg (m + 1) (u 0)
    have h2 : Real.exp (C * t) ≤ Real.exp (C * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hC)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + en (m + 1) (u 0) by linarith)
    linarith

theorem jets_bounded {K : ℝ} (hK : ∀ t ∈ Ico 0 T, en 3 (u t) ≤ K) (N : ℕ) :
    ∃ B, ∀ t ∈ Ico 0 T, JetBound N B (u t) := by
  obtain ⟨B, hB⟩ := energies_bounded h hK (N + 2)
  refine ⟨VectorEmbedding.C N * √(en 0 (u 0) + B), fun t ht m hm x => ?_⟩
  refine (jet_sup (h.contDiff_velocity_slice ht) (h.periodic_velocity t ht) hm x).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (VectorEmbedding.C_pos N).le)
  rw [en_zero h ht]
  exact add_le_add le_rfl (hB t ht)

/-- Boundedness of the energy of order three suffices for continuation. -/
theorem continue_of_energy (ex : ForcedLocalExistence) (un : ForcedUniqueness)
    (hb : ∃ K, ∀ t ∈ Ico 0 T, en 3 (u t) ≤ K) : HasSmoothContinuation T u :=
  continue_of_jets ex un h fun N => jets_bounded h hb.choose_spec N

end
end FractalPaper.Persist
