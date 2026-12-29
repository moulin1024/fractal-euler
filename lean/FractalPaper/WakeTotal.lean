import FractalPaper.WakeStep
import FractalPaper.WakeTonelli

/-! Iteration over the generations and the lower bound for the swept volume.
The numbers of planes cancel exactly between the mass of the packets and the
time spent near them. -/

open Set MeasureTheory TorusEuler
open scoped Real ENNReal

namespace FractalPaper.Bands.Realization
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V' : Vec3 → Vec3} {f : Seed.Frame I V'} {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)
local notation "R" => ρ p₀ u W

variable (h : Realization a Hv f t c) (clock : Clock p₀ u t)
variable {V₀ V₁ α₀ β V α θ : ℝ} {o : (h.seq 0).labels.Index} {v x ξ : Vec3} {k l : ℕ}

/-- The grids fill their planes. -/
def Full (_ : Realization a Hv f t c) (i : ℕ) : Prop :=
  (R i/(512*R (i+1)))^2 ≤ (a.grid i (c i)).P

/-- The loss in one generation. -/
def loss (α₀ : ℝ) : ℝ := 512^2*(3072/α₀)

theorem loss_pos (hα : 0 < α₀) : 0 < loss α₀ := by unfold loss; positivity

include clock in
/-- Occupation times and packet masses, compared generation by generation. -/
theorem balance (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ)
    (ready : ∀ i ∈ Icc l k, Ready p₀ u W V₁ α₀ i)
    (many : ∀ i ∈ Icc l k, Many p₀ u W (h.G i).m (α₀*V₀) k i)
    (full : ∀ i ∈ Icc l k, h.Full i) (hθ : 0 < θ)
    (base : ∀ x, volume (h.visits k v β x o l (R l/4)) ≤ ENNReal.ofReal θ) :
    ∀ n, l+n ≤ k+1 → ∃ θ' : ℝ, 0 < θ' ∧
      (∀ x, volume (h.visits k v β x o (l+n) (R (l+n)/4)) ≤ ENNReal.ofReal θ') ∧
      (h.kept o l).card*R l^3*θ' ≤ loss α₀^n*((h.kept o (l+n)).card*R (l+n)^3)*θ := by
  have hα := x'.opening
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨θ,hθ,base,by rw [pow_zero,one_mul,add_zero]⟩
  | succ n ih =>
    intro hn
    obtain ⟨θ',pos,time,mass⟩ := ih (by omega)
    let i := l+n
    have hi : i ∈ Icc l k := ⟨by omega,by omega⟩
    have hρ := radius_pos p₀ u W i
    have hρ' := radius_pos p₀ u W (i+1)
    have hm : (0:ℝ) < (h.G i).m := by exact_mod_cast (h.G i).hm
    let C := 3072/α₀*((h.G i).m*R (i+1)/R i)
    have hC : 0 < C := by positivity
    refine ⟨C*θ',by positivity,fun x => ?_,?_⟩
    · refine (h.occupation_step clock x' (ready i hi) hi.2 (many i hi)).trans ?_
      rw [ENNReal.ofReal_mul hC.le]
      exact mul_le_mul_right (time x) _
    · have hN : (0:ℝ) < (h.kept o i).card := by exact_mod_cast h.kept_pos (o := o) i
      have side : R i^2 ≤ 512^2*R (i+1)^2*(h.G i).P := by
        have := full i hi
        rw [Full,div_pow,div_le_iff₀ (by positivity)] at this
        refine this.trans_eq ?_
        change ((h.G i).P:ℝ)*_ = _
        ring
      have card : ((h.kept o (i+1)).card:ℝ) = (h.kept o i).card*((h.G i).m*(h.G i).P) := by
        rw [h.kept_card]
        push_cast
        ring
      calc
        (h.kept o l).card*R l^3*(C*θ') = C*((h.kept o l).card*R l^3*θ') := by ring
        _ ≤ C*(loss α₀^n*((h.kept o i).card*R i^3)*θ) := mul_le_mul_of_nonneg_left mass hC.le
        _ = 3072/α₀*loss α₀^n*(h.kept o i).card*(h.G i).m*R (i+1)*θ*R i^2 := by
          simp only [C]
          field_simp
        _ ≤ 3072/α₀*loss α₀^n*(h.kept o i).card*(h.G i).m*R (i+1)*θ*
            (512^2*R (i+1)^2*(h.G i).P) := by
          have := loss_pos hα
          gcongr
        _ = loss α₀^(n+1)*((h.kept o (i+1)).card*R (i+1)^3)*θ := by
          rw [card,pow_succ,loss]
          ring

theorem visits_mono {i : ℕ} {r r' : ℝ} (le : r ≤ r') :
    h.visits k v β x o i r ⊆ h.visits k v β x o i r' :=
  fun _ hr => ⟨hr.1,let ⟨w,hw,n,hn⟩ := hr.2; ⟨w,hw,n,hn.trans le⟩⟩

include clock in
theorem swept_lower (x' : Cross h.seq t V₀ V₁ α₀ o v β V α ξ) (hl : l ≤ k+1)
    (ready : ∀ i ∈ Icc l k, Ready p₀ u W V₁ α₀ i)
    (many : ∀ i ∈ Icc l k, Many p₀ u W (h.G i).m (α₀*V₀) k i)
    (full : ∀ i ∈ Icc l k, h.Full i) (hθ : 0 < θ)
    (base : ∀ x, volume (h.visits k v β x o l (R l/4)) ≤ ENNReal.ofReal θ) :
    ENNReal.ofReal ((h.kept o l).card*R l^3*span q₀ k/((16*π)^3*loss α₀^(k+1-l)*θ)) ≤
      torusMeasure {x | (h.visits k v β ((2*π) • x) o (k+1) (R (k+1)/8)).Nonempty} := by
  obtain ⟨θ',pos,time,mass⟩ := h.balance clock x' ready many full hθ base (k+1-l) (by omega)
  rw [show l+(k+1-l) = k+1 by omega] at time mass
  have hρ := radius_pos p₀ u W (k+1)
  have hL := span_pos q₀ k
  have hK := loss_pos x'.opening
  have key := h.swept_mass x'.frame (o := o) (v := v) (k := k) (i := k+1) (fun x =>
    (measure_mono (h.visits_mono (by linarith only [hρ]))).trans (time x))
  rw [lastWindow,Real.volume_Icc,sub_sub_cancel,← ENNReal.ofReal_mul (by positivity)] at key
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pos).ne' ENNReal.ofReal_ne_top).mp
    (le_trans ?_ key)
  rw [← ENNReal.ofReal_mul pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  change _ ≤ _*span q₀ k
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have e : ((h.kept o (k+1)).card*((2*π)⁻¹*(R (k+1)/8))^3*span q₀ k)*
      ((16*π)^3*loss α₀^(k+1-l)*θ) =
      span q₀ k*(loss α₀^(k+1-l)*((h.kept o (k+1)).card*R (k+1)^3)*θ) := by
    field_simp
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left mass hL.le]

end
end FractalPaper.Bands.Realization
