import FractalPaper.SweepDescend
import FractalPaper.SweepCells
import FractalPaper.SweepCount

/-! The swept volume on the upper branch at dimension two. All supports of a
generation stay near the terminal positions of its labels. These positions
are covered at the radius given by the remaining time, using the plane
squares of the generation whose frequency first exceeds that scale. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology ENNReal

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory Handover Control Control.Seed Endpoint.Period Layers

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels} {V : Vec3 → Vec3}
    {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

namespace Realization

/-- Only the remaining time and the terminal positions of the centres enter. -/
theorem sweep_cells (h : Realization a Hv f t c) (clock : Clock p₀ u t) (j : ℕ) {κ : Type*}
    [Fintype κ] {y : Vec3} {K v b : ℝ}
    (speed : ∀ s ∈ Icc 0 t, ∀ x, ‖unit (2*π) (h.seq j).stage.U s x‖ ≤ K) (hv : ‖y‖ + K ≤ v)
    (cell : (h.seq j).labels.Index → κ) (hb : 0 ≤ b)
    (near : ∀ i i', cell i = cell i' → ‖(h.seq j).stage.X 0 t ((h.seq j).labels.z i) -
      (h.seq j).stage.X 0 t ((h.seq j).labels.z i')‖ ≤ b) :
    torusMeasure (sweep (h.seq j).stage t y) ≤ ENNReal.ofReal (Fintype.card κ *
      (reach p₀ u W j + 7*(v*(t - Parameters.s (Real.log (p₀*u)) (j-1))) + b)^3) := by
  let S := (h.seq j).stage
  let e := v*(t - Parameters.s (Real.log (p₀*u)) (j-1))
  have hc : 0 < 2*π := by positivity
  have h₀ := clock.pos.le
  have ht := (clock.bracket j).2.le
  have hK : 0 ≤ K := (norm_nonneg _).trans (speed 0 (left_mem_Icc.mpr h₀) 0)
  have hv' : 0 ≤ v := (add_nonneg (norm_nonneg y) hK).trans hv
  have he : 0 ≤ e := mul_nonneg hv' (sub_nonneg.mpr (clock.bracket (j-1)).1.le)
  have hr : 0 < tubeRadius p₀ u W j := tubeRadius_pos
  have cover : sweep S t y ⊆ ⋃ i, Bumps.S (centrePath S y i t) (tubeRadius p₀ u W j + e) := by
    intro x hx
    obtain ⟨i,s,hs,hit⟩ := sweep_path S ht hx
    refine mem_iUnion.mpr ⟨i,bump_mono ?_ le_rfl hit⟩
    refine (centrePath_lip S ht speed y i ⟨(clock_nonneg _ _).trans hs.1,hs.2⟩
      (right_mem_Icc.mpr h₀)).trans ?_
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_mul hv (by linarith only [hs.1]) (sub_nonneg.mpr hs.2) hv'
  have near' (i i' : (h.seq j).labels.Index) (hi : cell i = cell i') :
      ‖centrePath S y i t - centrePath S y i' t‖ ≤ (2*π)⁻¹ * b := by
    rw [centrePath,centrePath,add_sub_add_left_eq_sub,chart_label,chart_label,← smul_sub,
      norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le]
    exact mul_le_mul_of_nonneg_left (near i i' hi) (inv_pos.mpr hc).le
  refine (cell_mass (by positivity) (by positivity) _ cell near' cover).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have eq : 2*π*(tubeRadius p₀ u W j + e + (2*π)⁻¹*b) = reach p₀ u W j + 2*π*e + b := by
    rw [tubeRadius_eq]
    field_simp
  rw [eq]
  have hpi : 2*π ≤ 7 := by linarith only [Real.pi_lt_d2]
  have := reach_pos (p₀ := p₀) (u := u) (W := W) j
  change _ ≤ (Fintype.card κ : ℝ) * (reach p₀ u W j + 7*e + b)^3
  gcongr

theorem root_cells (h : Realization a Hv f t c) (clock : Clock p₀ u t) (j : ℕ) :
    ∃ cell : (h.seq j).labels.Index → (h.seq 0).labels.Index, ∀ i i', cell i = cell i' →
      ‖(h.seq j).stage.X 0 t ((h.seq j).labels.z i) -
        (h.seq j).stage.X 0 t ((h.seq j).labels.z i')‖ ≤ reach p₀ u W 0 := by
  obtain ⟨e,he⟩ := h.ancestor 0 j (Nat.zero_le _)
  have hr := radius_pos p₀ u W j
  refine ⟨e,fun i i' hi => ?_⟩
  have d (i) : ‖(h.seq j).labels.z i - (h.seq 0).labels.z (e i)‖ ≤ ρ p₀ u W 0/4 := by
    linarith only [he i,hr]
  refine (h.image_close clock 0 j (Nat.zero_le _) (right_mem_Icc.mpr clock.pos.le)
    (d i) (d i')).trans_eq ?_
  rw [hi,sub_self,norm_zero,zero_add]
  rfl

/-- Cells at level k: a parent, one of its planes, and a square of side s. -/
theorem plane_cells {hd : (2:ℝ) ∈ Icc 2 3} (h : Realization a Hv f t (fun _ => .many 2 hd))
    (clock : Clock p₀ u t) {k j : ℕ} (le : k+1 ≤ j) {s : ℝ} (hs : 0 < s) :
    let G := a.grid k (.many 2 hd)
    ∃ cell : (h.seq j).labels.Index →
        (h.seq k).labels.Index × Fin G.m × Fin (G.squares s) × Fin (G.squares s),
      ∀ i i', cell i = cell i' → ‖(h.seq j).stage.X 0 t ((h.seq j).labels.z i) -
        (h.seq j).stage.X 0 t ((h.seq j).labels.z i')‖ ≤
          Real.exp (scaleσ p₀ u (k+1)/100) * (2*s + ρ p₀ u W (k+1)) := by
  intro G
  have one : G.n = 1 := by
    change n p₀ u W (excess 2) k = 1
    rw [excess_zero (by norm_num),n_zero]
  have ha : 0 ≤ G.a := by
    change 0 ≤ 16 * ρ p₀ u W (k+1)
    have := radius_pos p₀ u W (k+1)
    positivity
  obtain ⟨e,he⟩ := h.ancestor (k+1) j le
  have grid (o : (h.seq k).labels.Index) :
      ∃ cell : G.Site → Fin G.m × Fin (G.squares s) × Fin (G.squares s), ∀ i i',
        cell i = cell i' → ‖(h.seq (k+1)).labels.z ((h.built.edge k).e (o,i)) -
          (h.seq (k+1)).labels.z ((h.built.edge k).e (o,i'))‖ ≤ 2*s := by
    obtain ⟨b,_,hf⟩ := ((h.built.edge k).placed o).grid
    obtain ⟨cell,hc⟩ := G.cells hs ha one
      (d := mainStep (ρ p₀ u W k) G.m (Grid.period (scaleh p₀ u W k) ((h.seq k).stage.bandPull o))) b
    refine ⟨cell,fun i i' hi => ?_⟩
    have g := hc i i' hi
    have e₁ := congrFun hf i
    have e₂ := congrFun hf i'
    beta_reduce at e₁ e₂
    rw [← sub_sub_sub_cancel_right _ _ ((h.seq k).labels.z o)]
    exact (congrArg norm (congrArg₂ (· - ·) e₁ e₂)).trans_le g
  choose plane hp using grid
  let addr (i : (h.seq j).labels.Index) := (h.built.edge k).e.symm (e i)
  have hr := radius_pos p₀ u W j
  have d (i) : ‖(h.seq j).labels.z i - (h.seq (k+1)).labels.z (e i)‖ ≤ ρ p₀ u W (k+1)/4 := by
    linarith only [he i,hr]
  refine ⟨fun i => ((addr i).1,plane (addr i).1 (addr i).2),fun i i' hi => ?_⟩
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp hi
  beta_reduce at h₁ h₂
  have base : ‖(h.seq (k+1)).labels.z (e i) - (h.seq (k+1)).labels.z (e i')‖ ≤ 2*s := by
    have r (i) : (h.built.edge k).e ((addr i).1,(addr i).2) = e i := Equiv.apply_symm_apply _ _
    rw [← r i,← r i']
    generalize addr i = α at *
    generalize addr i' = α' at *
    obtain ⟨o,m⟩ := α
    obtain ⟨o',m'⟩ := α'
    obtain rfl : o = o' := h₁
    exact hp o m m' h₂
  refine (h.image_close clock (k+1) j le (right_mem_Icc.mpr clock.pos.le)
    (d i) (d i')).trans ?_
  gcongr

end Realization

end
end FractalPaper.Bands
