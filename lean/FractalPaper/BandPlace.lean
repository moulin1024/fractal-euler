import FractalPaper.BandPhase
import FractalPaper.BandSchedule

/-! Admissibility of all the geometric choices at the actual scales.
The phase period is chosen separately at each parent. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Layers
variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} {j : ℕ} {G : Grid}
local notation "R" => ρ p₀ u W j
local notation "r" => ρ p₀ u W (j+1)
local notation "B" => Real.exp (τ p₀ u j)
local notation "h₀" => scaleh p₀ u W j
local notation "μ" => Parameters.M (Real.log (p₀*u)) j
local notation "M₀" => m p₀ u W j
local notation "w₀" => w p₀ u W j

structure Admissible (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) (G : Grid) : Prop where
  supply : G.m ≤ m p₀ u W j
  mesh : 12 * ρ p₀ u W (j+1) ≤ G.a
  layer : 16 * ρ p₀ u W (j+1) ≤ G.b
  width : G.n * G.b = w p₀ u W j
  side : G.g * G.a ≤ ρ p₀ u W j / 16

/-- All conclusions refer to the very same list of offsets. -/
structure Placed (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (j : ℕ) (G : Grid)
    (K : E3) (f : G.Site → E3) : Prop where
  grid : ∃ e : OrthonormalBasis (Fin 3) ℝ E3, K = ‖K‖ • e 0 ∧
    f = G.offset (mainStep (ρ p₀ u W j) G.m (Grid.period (scaleh p₀ u W j) K)) e
  period_pos : 0 < Grid.period (scaleh p₀ u W j) K
  fit : G.m * Grid.period (scaleh p₀ u W j) K ≤ ρ p₀ u W j / 128
  near : ∀ i, ‖f i‖ ≤ ρ p₀ u W j / 8
  sep : ∀ i i', i ≠ i' → 12 * ρ p₀ u W (j+1) ≤ ‖f i - f i'‖
  same : ∀ i i', i ≠ i' → G.plane i = G.plane i' → G.layer i = G.layer i' →
    G.a ≤ ‖f i - f i'‖
  half : ∀ i, ∃ z : ℤ, |⟪K, f i⟫_ℝ / scaleh p₀ u W j - 2*π*z| ≤
    ((Parameters.M (Real.log (p₀*u)) j)⁻¹)^110/8

theorem Admissible.fits (h : Admissible p₀ u W j G) (a : Schedule p₀ u W)
    {Δ : ℝ} (hd : 0 < Δ) (fit : G.m * Δ ≤ R / 128) :
    G.Fits R r (mainStep R G.m Δ) := by
  obtain ⟨hl,hu⟩ := mainStep_bounds G.hm hd fit
  refine ⟨radius_pos _ _ _ _,radius_pos _ _ _ _,h.mesh,h.layer,?_,hu,h.side⟩
  have hm : (0:ℝ) < G.m := by exact_mod_cast G.hm
  have hw : 0 < w₀ := by unfold w Layers.width; positivity
  have scale := total_band_width (q := q p₀ u W j) (radius_pos p₀ u W j)
    (show 0 ≤ S p₀ u j from zero_le_one.trans (a.sigma_one _)) (a.tau_bounds j).1
  have bound : G.m * w₀ ≤ R / 8192 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h.supply : (G.m:ℝ) ≤ M₀) hw.le).trans scale
  rw [h.width]
  apply le_of_mul_le_mul_left _ hm
  linarith only [bound,hl,radius_pos p₀ u W j]

theorem Admissible.place (h : Admissible p₀ u W j G) (a : Schedule p₀ u W)
    {K : E3} (lo : B⁻¹ ≤ ‖K‖) (hi : ‖K‖ ≤ 2*B) :
    ∃ f : G.Site → E3, Placed p₀ u W j G K f := by
  have hb : 0 < B := Real.exp_pos _
  have hh : 0 < h₀ := by rw [scaleh_eq]; positivity
  have hk := (inv_pos.mpr hb).trans_le lo
  obtain ⟨hd,hp⟩ := Grid.period_le hh hb lo
  have pfit : Grid.period h₀ K ≤ 2*π * Real.exp (τ p₀ u j - q p₀ u W j/2) := by
    refine hp.trans_eq ?_
    rw [scaleh_eq, mul_assoc,← Real.exp_add,q]
    congr 2
    ring
  have fm : G.m * Grid.period h₀ K ≤ R / 128 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h.supply : (G.m:ℝ) ≤ M₀) hd.le).trans
      (period_fit (radius_pos _ _ _ _) hd pfit)
  have hf := h.fits a hd fm
  obtain ⟨e,he⟩ := exists_basis_of_norm_eq_one
    (n := ‖K‖⁻¹ • K) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hk.ne'])
  have eq : K = ‖K‖ • e 0 := by rw [he,smul_inv_smul₀ hk.ne']
  have heps : 0 < (μ⁻¹)^110 := pow_pos (inv_pos.mpr (Real.exp_pos _)) _
  exact ⟨G.offset _ e,⟨e,eq,rfl⟩,hd,fm,hf.local_bound e,fun _ _ => hf.separated e,
    fun _ _ => hf.in_layer e,fun i =>
      Grid.phase hh hb heps lo hi eq hf.bp (h.width.trans (width_eq _ _ _ _)) i _⟩

end
end FractalPaper.Bands
