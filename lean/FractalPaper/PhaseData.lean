import FractalPaper.PhasePaste
import FractalPaper.PhaseTransport
import FractalPaper.ControlLaunch

/-! A single periodic phase realizes every locally prescribed covector.
The cutoff and the extension of the coframe may differ off the packet balls. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Phase
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}

variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T

structure Layout (L K ρ : ℝ) (z : ι → Vec3) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1/16
  inverse : ρ⁻¹ ≤ 8*(L*K^32)
  sep : ∀ i j, i ≠ j → ∀ n, 12*ρ ≤ ‖z i - z j + latticeVector n‖

theorem paper_layout (hl : 1 ≤ L) (hk : floorK ≤ K)
    (sep : ∀ i j, i ≠ j → ∀ n, 12*(L*K^32)⁻¹ ≤ ‖z i - z j + (2*π) • latticeVector n‖) :
    Layout L K (radius (2*π) L K) (centers (2*π) z) := by
  have hc : 2*π ∈ Icc (1:ℝ) 8 := ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_lt_four]⟩
  obtain ⟨hp,hs,hi,_⟩ := radius_bounds hc hl hk
  exact ⟨hp,hs,hi,chart_sep (by positivity) sep⟩

def price (m : ℕ) (K : ℝ) := transportCost m K (jetCost m K)

theorem price_growth (m : ℕ) : PolyGrowth (price m) :=
  transportCost_growth m (jet_growth m)

variable [Fintype ι] (u : Launch L K H T U X 0 z τ h ρ κ a) (l : Layout L K ρ z)

def initial (_u : Launch L K H T U X 0 z τ h ρ κ a) := h⁻¹ • total ρ z (pull X z τ κ)

theorem initial_periodic : SpatiallyPeriodic (initial u) := by
  intro n x
  simp only [initial,Pi.smul_apply,periodic_total ρ z (pull X z τ κ) n x]

include l

theorem initial_smooth : ContDiff ℝ ∞ (initial u) :=
  contDiff_const.smul (smooth_total z (pull X z τ κ) l.pos l.small)

theorem initial_affine (j : ι) (n : Fin 3 → ℤ) (hx : ‖x+latticeVector n-z j‖ ≤ 4*ρ) :
    initial u x = ⟪pull X z τ κ j,x+latticeVector n-z j⟫_ℝ / h := by
  rw [initial,Pi.smul_apply,affine _ l.pos l.small l.sep j n hx,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem initial_match : ∀ t ∈ I(T), u.d.Matches (initial u) (⋃ j, u.b.c.S j) t := by
  apply matchesPhase
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨n,hn⟩ := (u.b.ball j x).mp hj
  rw [(u.prepared.germ j x hj).self_of_nhds,← normal (pull X z τ κ) l.pos l.small l.sep j n hn]
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,initial,
    fderiv_const_smul_field,Pi.smul_apply,smul_apply,smul_eq_mul]

theorem initial_bound (m : ℕ) :
    ∀ t ∈ I(T), Weighted m L (price m K * h⁻¹) (fderiv ℝ (initial u ∘ X t 0)) := by
  have he := left_mem_Icc.mpr u.start.2
  have ho (j : ι) := (pullback_bounds u.d.bg u.start (z j)
    (u.waves.lower j τ he) (u.waves.upper j τ he)).2
  have hw := total_jet (pull X z τ κ) l.pos l.small l.sep m u.d.bg.freq u.d.bg.size l.inverse ho
  have c := smooth_total z (pull X z τ κ) l.pos l.small
  have hw' := hw.smul (c.fderiv_right (by simp)) h⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr u.positive.le), mul_comm] at hw'
  apply transport_scaled u.d.bg (initial_smooth u l) (D := jetCost m K)
  rw [initial,fderiv_const_smul_field]
  exact hw'

omit l in
theorem paper_affine (v : paperChart L K H T U X 0 z τ h κ a)
    (b : Layout L K (radius (2*π) L K) (centers (2*π) z))
    (j : ι) (hx : ‖x - z j‖ ≤ 4*(L*K^32)⁻¹) :
    initial v ((2*π)⁻¹ • x) = ⟪pull X z τ κ j,x-z j⟫_ℝ / h / (2*π) := by
  have hc : 0 < 2*π := by positivity
  have hz : latticeVector 0 = 0 := by ext; simp [latticeVector]
  have he : ‖(2*π)⁻¹ • x + latticeVector 0 - centers (2*π) z j‖ ≤ 4*radius (2*π) L K := by
    rw [hz,add_zero,centers,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
      radius,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  rw [initial_affine v b j 0 he,hz,add_zero,chart_pull hc,centers,← smul_sub,real_inner_smul_right]
  simp only [div_eq_mul_inv]
  ring

end
end FractalPaper.Control.Phase
