import FractalPaper.SlicePointwise
import FractalPaper.SweepSet

/-! Interference from later generations. Up to the start of generation j+1
all later increments are still in their early interval, so the full gradient
differs from the one of the first j+1 stages by a summable tail. -/

open Set Filter TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Bands.Realization
noncomputable section

set_option maxHeartbeats 750000

open Handover

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "Q" => scaleQ p₀ u W
local notation "s₀" => Parameters.s (Real.log (p₀*u))
local notation "T₀" => Parameters.T (Real.log (p₀*u))

variable (h : Realization a Hv f t c)

theorem next_velocity (j : ℕ) : (h.seq (j+1)).stage.U = (h.seq j).stage.Y :=
  (h.play.2 j).coherence.1

theorem next_flow (j : ℕ) : (h.seq (j+1)).stage.X = (h.seq j).stage.Z :=
  (h.play.2 j).coherence.2.1

theorem early_gradient (clock : Clock p₀ u t) {k : ℕ} (hk : k ≠ 0) {r : ℝ}
    (hr : r ∈ Icc 0 (s₀ (k-1))) (x : Vec3) :
    ‖fderiv ℝ ((h.seq (k+1)).stage.U r) x - fderiv ℝ ((h.seq k).stage.U r) x‖ ≤
      (Real.exp (Q k))⁻¹ := by
  have pos : 0 < u := by linarith only [a.hundred]
  have deg : (400:ℝ)^3 ≤ scaleDeg p₀ u W k := by
    exact_mod_cast a.degree.trans (le_scaleDeg p₀ u W k)
  have deg' : 1 ≤ scaleDeg p₀ u W k := (by norm_num : 1 ≤ 400^3).trans
    (a.degree.trans (le_scaleDeg p₀ u W k))
  have e := (h.seq k).stage.early hk 1 deg' r hr 1 le_rfl x
  have ht : r ∈ Icc 0 (T₀ k) :=
    ⟨hr.1,hr.2.trans ((clock.bracket (k-1)).1.le.trans (clock.bracket k).2.le)⟩
  have ht' : r ∈ Icc 0 (T₀ (k+1)) :=
    ⟨hr.1,hr.2.trans ((clock.bracket (k-1)).1.le.trans (clock.bracket (k+1)).2.le)⟩
  have dY : DifferentiableAt ℝ ((h.seq k).stage.Y r) x :=
    (Endpoint.atTime (h.seq k).stage.nextInput.smooth ht').contDiffAt.differentiableAt (by simp)
  have dU : DifferentiableAt ℝ ((h.seq k).stage.U r) x :=
    (Endpoint.atTime (h.seq k).stage.input.smooth ht).contDiffAt.differentiableAt (by simp)
  rw [norm_iteratedFDeriv_one,fderiv_sub dY dU,one_pow,mul_one] at e
  rw [h.next_velocity]
  refine e.trans ?_
  rw [← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp_iff.mpr
    (pos.le.trans (le_scaleQ' a.degree_two pos k))) ?_
  push_cast
  linarith only [deg]

theorem later_gradient (clock : Clock p₀ u t) (j : ℕ) {r : ℝ} (hr : r ∈ Icc 0 (s₀ j))
    (x : Vec3) :
    ‖fderiv ℝ (treeVelocity h.seq r) x - fderiv ℝ ((h.seq j).stage.Y r) x‖ ≤ 1 := by
  have hu : 10 ≤ u := by linarith only [a.hundred]
  have mono : Monotone s₀ := strictMono_nat_of_lt_succ (fun i => by
    have := (Parameters.nested ((h.seq 0).stage.path
      (h.seq 0).labels.populated.some).large i).1
    linarith only [this,inv_pos.mpr (Parameters.Ω_pos (Real.log (p₀*u)) i)]) |>.monotone
  obtain ⟨b,sb,bt⟩ := exists_between (clock.bracket j).1
  have jets := h.play.jets a.degree_two hu (fun j => (clock.bracket j).2.le) clock.left
    ((clock_nonneg _ j).trans_lt sb) bt 1
  have lim := (tendstoUniformlyOn_spatial_fderiv_of_first_jet jets).tendsto_at
    (x := (r,x)) ⟨⟨hr.1,hr.2.trans sb.le⟩,mem_univ _⟩
  obtain ⟨sum,bd⟩ := tree_frequency_tail (W := W) a.degree_two hu (j+1)
  have step (n : ℕ) : dist (fderiv ℝ ((h.seq (n+(j+1))).stage.U r) x)
      (fderiv ℝ ((h.seq (n.succ+(j+1))).stage.U r) x) ≤ (Real.exp (Q (j+1+n)))⁻¹ := by
    rw [dist_comm,dist_eq_norm,Nat.succ_add,add_comm n]
    refine h.early_gradient clock (by omega) ⟨hr.1,hr.2.trans (mono (by omega))⟩ x
  have e := dist_le_tsum_of_dist_le_of_tendsto₀ _ step sum
    ((tendsto_add_atTop_iff_nat (j+1)).mpr lim)
  rw [zero_add,h.next_velocity,dist_comm,dist_eq_norm] at e
  refine e.trans (bd.trans ?_)
  have big : 2 ≤ Real.exp (Q (j+1)) := by
    have := hu.trans (le_scaleQ' (W := W) a.degree_two (by linarith only [hu]) (j+1))
    linarith only [this,Real.add_one_le_exp (Q (j+1))]
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr big

end
end FractalPaper.Bands.Realization
