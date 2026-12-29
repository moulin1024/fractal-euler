import FractalPaper.SeedSchedule
import FractalPaper.SliceSeries
import FractalPaper.Orlicz

/-! The physical slice cost at fixed background and fixed gauge. The
time error uses the same root endpoint as the synchronized evolution. -/

open Filter
open scoped ENNReal Topology

namespace FractalPaper.Bands
noncomputable section

def sliceError (p₀ : ℕ) (u H d : ℝ) : ℝ :=
  d * (2 * Real.exp (-(49/100:ℝ) * u) +
    2 * H * Parameters.T (Real.log (p₀*u)) 0 + 2 * Real.exp (-u))

def sliceCost (p₀ : ℕ) (u H d : ℝ) (W : ℕ → ℝ) (b γ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (orliczPsi b γ (sliceError p₀ u H d)) +
    ∑' j, ENNReal.ofReal (Real.exp
      (b * (2+2*(6*d))^γ * scaleσ p₀ u j ^ γ - loss p₀ u W j))

variable {p₀ : ℕ} {W : ℕ → ℝ} {d b γ : ℝ}

theorem sliceError_tendsto (hp : 400^3 ≤ p₀) (H d : ℝ) :
    Tendsto (fun u => sliceError p₀ u H d) atTop (𝓝 0) := by
  have hp' : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have log : Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp')
  have time : Tendsto (fun u : ℝ => Parameters.T (Real.log (p₀*u)) 0) atTop (𝓝 0) := by
    have fast : Tendsto (fun u : ℝ => Real.log (p₀*u)^3 / 4) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp log).atTop_div_const (by norm_num)
    simpa only [Seed.root_time,neg_div,Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp fast
  have first : Tendsto (fun u : ℝ => Real.exp (-(49/100:ℝ)*u)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 49/100))
  simpa only [sliceError,mul_zero,add_zero] using
    (((first.const_mul 2).add (time.const_mul (2*H))).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2)).const_mul d

theorem sliceCost_tendsto (hp : 400^3 ≤ p₀) (hW : Monotone W) (H : ℝ)
    (hd : 0 < d) (hb : 0 < b) (hγ : 0 < γ) :
    Tendsto (fun u => sliceCost p₀ u H d W b γ) atTop (𝓝 0) := by
  have log : Tendsto (fun u => Real.log (1 + sliceError p₀ u H d)) atTop (𝓝 0) := by
    simpa only [add_zero,Real.log_one] using
      ((sliceError_tendsto hp H d).const_add 1).log (by norm_num)
  have small : Tendsto (fun u => ENNReal.ofReal (orliczPsi b γ (sliceError p₀ u H d)))
      atTop (𝓝 0) := by
    simpa only [orliczPsi,mul_zero,Real.exp_zero,sub_self,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (((log.rpow_const_nhds_zero hγ).const_mul b).rexp.sub_const 1)
  have series := slice_series hp hW hγ (by positivity : 0 < b * (2+2*(6*d))^γ)
  simpa only [sliceCost,add_zero] using small.add series

end
end FractalPaper.Bands
