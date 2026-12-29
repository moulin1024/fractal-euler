import FractalPaper.SeedStart
import FractalPaper.SeedRotation

/-! Fix the trigonometric polynomial first. The positive amplitude
normalization is allowed to vary with the initial frequency. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Seed
noncomputable section

set_option maxHeartbeats 800000

open Parameters Endpoint Endpoint.Period

variable {p₀ : ℕ} {u D d H r : ℝ} {v w : Vec3 → Vec3}
  {U : Velocity} {X : ℝ → Velocity} {P : Pressure}

structure Field (D : ℝ) (v : Vec3 → Vec3) : Prop where
  large : 1 ≤ D
  smooth : SmoothPeriodic v
  band : HasFourierBand D v
  solenoidal : ∀ x, divergence v x = 0

theorem physical_scale (v : Vec3 → Vec3) (r : ℝ) :
    physical (r • v) = r • physical v := by
  funext x
  exact smul_comm (2*π) r (v ((2*π)⁻¹ • x))

theorem jet_scale (v : Vec3 → Vec3) (r : ℝ) (x : Vec3) :
    jet (r • v) x = r • jet v x := by
  unfold jet
  rw [fderiv_const_smul_field]
  rfl

theorem Field.smul (h : Field D v) (r : ℝ) : Field D (r • v) := by
  refine ⟨h.large,h.smooth.const_smul r,HasFourierBand.smul h.smooth h.band r,?_⟩
  intro x
  have div := h.solenoidal x
  unfold divergence at div ⊢
  rw [fderiv_const_smul_field]
  simp only [Pi.smul_apply,smul_apply,PiLp.smul_apply,← Finset.smul_sum,div,smul_zero]

def amplitude (p₀ : ℕ) (u d : ℝ) :=
  Real.sqrt (1 + refK (Real.log (p₀*u)) 0 ^ 2) / d

theorem Field.starts (h : Field D v) (hp : 1 ≤ p₀) (hd : 0 < d) :
    ∃ H, 1 ≤ H ∧ ∀ᶠ u in atTop,
      let r := amplitude p₀ u d
      0 < r ∧ 1/d ≤ r ∧ r ≤ 2/d ∧ |Real.log r| ≤ sigma (Real.log (p₀*u)) 0 / 8 ∧
        ∃ U X P, Start p₀ u H (r • v) U X P := by
  let V : Exist.X := ⟨v,h.smooth.smooth,h.smooth.periodic⟩
  obtain ⟨H,hH,all⟩ := start hp D fun m => 2/d * Exist.nm m V
  refine ⟨H,hH,?_⟩
  filter_upwards [all,rotation_eventually hp hd] with u hu rot
  obtain ⟨hr,hl,hh,log⟩ := rot
  let r := amplitude p₀ u d
  have b := h.smul r
  refine ⟨hr,hl,hh,log,hu (r • V) (Exist.mem_Sol.mpr b.solenoidal) b.band fun m => ?_⟩
  rw [Exist.nm_smul,abs_of_pos (show 0 < r from hr)]
  exact mul_le_mul_of_nonneg_right hh (Exist.nm_nonneg _ _)

theorem Start.g2 {ε : ℝ} (a : Start p₀ u H (r • v) U X P) (hr : 0 < r)
    (close : ∀ x, ‖jet (physical v) x - jet w x‖ ≤ ε)
    (t : ℝ) (ht : t ∈ Icc 0 (T (Real.log (p₀*u)) 0)) (x : Vec3) :
    ‖jet (U t) x - r • jet w x‖ ≤ H*t + r*ε := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (jet (U 0) x) _).trans
    (add_le_add (a.close t ht x) ?_)
  rw [a.initial,physical_scale,jet_scale,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (close x) hr.le

end
end FractalPaper.Seed
