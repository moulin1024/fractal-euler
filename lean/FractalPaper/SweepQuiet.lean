import FractalPaper.SweepPoint
import FractalPaper.SweepGauge
import FractalPaper.SweepSeries
import FractalPaper.PickRich
import FractalPaper.Revised

/-! The one-plane families are quiet in every frame. The external scale at
index n controls all frames and gauges with parameters up to n+1 at once. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover Endpoint.Period

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

/-- One generation of the major series for all frames and gauges up to index n. -/
def quietTerm (p₀ : ℕ) (W : ℕ → ℝ) (D B : ℝ) (n : ℕ) (d u : ℝ) (j : ℕ) : ℝ :=
  32 * (7 * (sliceIndex n + B + 2) + 1) *
    Real.exp (sliceIndex n * (2+2*(6*d))^sliceIndex n * scaleσ p₀ u j ^ sliceIndex n -
      sweepRate D * Real.sqrt (scaleQ p₀ u W j))

def QuietScale (p₀ : ℕ) (W : ℕ → ℝ) (D B : ℝ) (n : ℕ) (d u : ℝ) : Prop :=
  2/d * Parameters.T (Real.log (p₀*u)) 0 < 1 ∧
    ∑' j, ENNReal.ofReal (quietTerm p₀ W D B n d u j) ≤ ENNReal.ofReal ((sliceIndex n)⁻¹)

theorem eventual_quiet (hp : 400^3 ≤ p₀) (hW : Monotone W) (hD : D ≤ 2) {B : ℝ} (hB : 0 ≤ B)
    (n : ℕ) {d : ℝ} (hd : 0 < d) : ∀ᶠ u in atTop, QuietScale p₀ W D B n d u := by
  have hn := sliceIndex_pos n
  have ser := root_series (C := 32 * (7 * (sliceIndex n + B + 2) + 1)) hp hW
    (by positivity : 0 < sliceIndex n * (2+2*(6*d))^sliceIndex n) (by positivity) hn
    (sweepRate_pos hD)
  filter_upwards [eventual_duration (W := W) hp hd one_pos,
    ser.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (inv_pos.mpr hn)))] with u h₁ h₂
  exact ⟨h₁.1,h₂.le⟩

namespace Sample
variable (s : Sample p₀ W w z D n)

theorem duration_le (h : 2/s.f.d * Parameters.T (Real.log (p₀*s.u)) 0 < 1) : s.duration ≤ 1 :=
  (short_time s.clock s.h.init.positive s.h.init.upper h).le

theorem sweepCost_le {R B N : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (le : R ≤ N) (short : s.duration ≤ 1) :
    s.sweepCost R B ≤ 32 * (7 * (N + B + 2) + 1) := by
  have h : s.duration * (R+B+2) ≤ 1 * (N+B+2) :=
    mul_le_mul short (by linarith only [le]) (by positivity) zero_le_one
  unfold sweepCost
  linarith only [h]

/-- The estimate for one frame and one gauge at a scale fixed beforehand. -/
theorem quiet_estimate {hd : D ∈ Icc (0:ℝ) 2} (single : s.c = fun _ => .single D hd)
    {B : ℝ} (hB : ∀ x, ‖w x‖ ≤ B) (scale : QuietScale p₀ W D B n s.f.d s.u) (hn : 2 ≤ n)
    {R b γ : ℝ} (hR : R ≤ sliceIndex n) (hb : 0 < b) (hγ : 0 < γ)
    (bn : b ≤ sliceIndex n) (gn : γ ≤ sliceIndex n) {c : Vec3} (hc : ‖c‖ ≤ R) :
    ∫⁻ x, orliczENN b γ (maxDeviation s.U w s.duration c x) ∂torusMeasure ≤
      sliceDiagonal b γ n := by
  have a := s.a
  have pos := sliceIndex_pos n
  have hB' : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hd' := s.f.pos
  have hη : 3 * (sliceIndex n)⁻¹ ∈ Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    rw [← div_eq_mul_inv,div_le_iff₀ pos,one_mul,sliceIndex]
    linarith only [show (2:ℝ) ≤ n by exact_mod_cast hn]
  have base : 1 ≤ 2+2*(6*s.f.d) := by linarith only [hd']
  have term (j : ℕ) : ENNReal.ofReal (Real.exp (b * (2+2*(6*s.f.d))^γ * scaleσ p₀ s.u j ^ γ)) *
      torusMeasure (s.sweep c j) ≤ ENNReal.ofReal (quietTerm p₀ W D B n s.f.d s.u j) := by
    refine (mul_le_mul_right (s.sweep_mass single hB hc j) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have expo : b * (2+2*(6*s.f.d))^γ * scaleσ p₀ s.u j ^ γ ≤
        sliceIndex n * (2+2*(6*s.f.d))^sliceIndex n * scaleσ p₀ s.u j ^ sliceIndex n := by
      have hσ := a.sigma_one j
      have hσ' := one_pos.trans_le hσ
      have base' := one_pos.trans_le base
      gcongr
    have root := sweepLoss_sqrt hd.2 (a.q_ten j)
    have cost := s.sweepCost_le ((norm_nonneg c).trans hc) hB' hR (s.duration_le scale.1)
    rw [mul_left_comm,← Real.exp_add,quietTerm]
    exact mul_le_mul cost (Real.exp_le_exp.mpr (by linarith only [expo,root]))
      (Real.exp_pos _).le (by positivity)
  have total := (ENNReal.tsum_le_tsum term).trans scale.2
  have fin : ∑' j, torusMeasure (s.sweep c j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (ENNReal.tsum_le_tsum fun j => ?_) total)
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (mul_nonneg (mul_nonneg hb.le (Real.rpow_nonneg (by linarith only [base]) _))
      (Real.rpow_nonneg (zero_le_one.trans (a.sigma_one j)) _))
  exact (gauge_sweep a hb hγ (by positivity : 0 < 6*s.f.d) hη (s.sweep_measurable c)
    (s.maximal_visits c fin)).trans (add_le_add_right total _)

end Sample

def OnePlane (D : ℝ) (hd : D ∈ Icc (0:ℝ) 2) : ℝ → (ℕ → Pattern) → Prop :=
  fun _ c => c = fun _ => .single D hd

theorem onePlane_allowed (hd : D ∈ Icc (0:ℝ) 2) : Allowed p₀ W D (OnePlane D hd) :=
  Eventually.of_forall fun _ _ => ⟨_,.lower hd,rfl⟩

/-- Every one-plane family at 0 ≤ D ≤ 2 is quiet, once the external scales are large. -/
theorem quiet_attainable (hp : 400^3 ≤ p₀) (hW : Monotone W) (hw : IsSmoothDivFree w)
    (z : Vec3) (hd : D ∈ Icc (0:ℝ) 2) (C : ℝ) :
    Attainable p₀ W w z D C (OnePlane D hd) (Quiet w) := by
  obtain ⟨B,hB⟩ := target_bound hw
  refine ⟨fun n _ _ f _ u => QuietScale p₀ W D B n f.d u,
    fun n _ _ _ _ f _ _ => eventual_quiet hp hW hd.2 ((norm_nonneg _).trans (hB 0)) n f.pos,?_⟩
  intro F good R hR b hb γ hγ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sliceDiagonal_tendsto hb hγ) (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 2,sliceIndex_tendsto.eventually_ge_atTop R,
    sliceIndex_tendsto.eventually_ge_atTop b,sliceIndex_tendsto.eventually_ge_atTop γ]
    with n hn rn bn gn
  exact iSup₂_le fun c hc =>
    (F.sample n).quiet_estimate (good n).1 hB (good n).2.1 hn rn hb hγ bn gn hc

end
end FractalPaper.Bands
