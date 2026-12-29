import FractalPaper.BranchLaunch
import FractalPaper.PowerCost

/-! A common switching budget for the root and all later launches.
Smallness is tested only on the part of the transition in the time slab. -/

open Set TorusEuler

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch

variable {τ T K r ε : ℝ} {χ : ℝ → ℝ} {ι : Type*}

def switchPrice (K : ℝ) : ℝ := 1 + waveSwitch_weighted_derivative_bound.choose * K

theorem switchPrice_one (hk : 1 ≤ K) : 1 ≤ switchPrice K :=
  le_add_of_nonneg_right (mul_nonneg waveSwitch_weighted_derivative_bound.choose_spec.1
    (zero_le_one.trans hk))

theorem switchPrice_growth : PolyGrowth switchPrice :=
  (PolyGrowth.const 1).add
    ((PolyGrowth.const waveSwitch_weighted_derivative_bound.choose).mul PolyGrowth.id)

structure Cut (τ T K : ℝ) (χ : ℝ → ℝ) : Prop extends Polarization.Switch τ χ where
  unit : ∀ t ∈ Icc τ T, χ t ∈ Icc (0 : ℝ) 1
  rate : ∀ t ∈ Icc τ T, ‖deriv χ t‖ ≤ switchPrice K

namespace Cut

theorem norm (a : Cut τ T K χ) (t : ℝ) (ht : t ∈ Icc τ T) : ‖χ t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (a.unit t ht).1]
  exact (a.unit t ht).2

theorem root (hk : 1 ≤ K) : Cut 0 T K (fun _ => 1) := by
  refine ⟨Polarization.root, fun _ _ => ⟨zero_le_one,le_rfl⟩,?_⟩
  intro t _
  simpa using zero_le_one.trans (switchPrice_one hk)

theorem later (hr : 0 < r) (hk : r ≤ K) : Cut τ T K (waveSwitch τ r) := by
  refine ⟨Polarization.later hr, fun _ _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,?_⟩
  intro t _
  obtain ⟨hc,hd⟩ := waveSwitch_weighted_derivative_bound.choose_spec
  have h := hd (t₀ := τ) hr zero_le_one (fun _ => 1) (by simp) t
  rw [mul_one,mul_one] at h
  rw [Real.norm_eq_abs]
  exact h.trans ((mul_le_mul_of_nonneg_left hk hc).trans (le_add_of_nonneg_left zero_le_one))

theorem root_small (β : ι → ℝ → ℝ) :
    ∀ j t, t ∈ Icc 0 T → deriv (fun _ : ℝ => (1 : ℝ)) t ≠ 0 → β j t ≤ ε :=
  Polarization.root_small β

theorem later_small (hr : 0 < r) {β : ι → ℝ → ℝ}
    (small : ∀ j t, t ∈ Icc τ (τ + 1/r) ∩ Icc τ T → β j t ≤ ε) :
    ∀ j t, t ∈ Icc τ T → deriv (waveSwitch τ r) t ≠ 0 → β j t ≤ ε := by
  intro j t ht dn
  have h : t ∈ Ioo τ (τ + 1/r) := by
    by_contra hn
    apply dn
    simpa only [iteratedDeriv_one] using
      iteratedDeriv_waveSwitch_zero_of_not_mem_open (q := 1) one_pos hr hn
  exact small j t ⟨Ioo_subset_Icc_self h, ht⟩

end Cut
end
end FractalPaper.Control.Seed
