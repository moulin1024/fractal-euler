import FractalPaper.BranchRaw

/-! The mean pressure in the acceleration increment. No extra spatial
derivative is taken after recovery by the endpoint solver. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

variable [Nonempty ι] {m : ℕ} {t : ℝ}

theorem weighted_relax {f : Vec3 → Vec3} (hw : Weighted m L B f) (hl : 1 ≤ L)
    (hh : 0 < h) (hr : h * L ≤ 1) : Weighted m h⁻¹ B f := by
  have he : L ≤ h⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hh).mpr (by rwa [mul_comm])
  exact fun j hj x => (hw j hj x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hl) he j) hw.nonneg)

theorem grad_add {f g : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradient (f + g) = gradient f + gradient g := by
  funext x
  unfold gradient
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), map_add]
  rfl

theorem grad_smooth {f : Vec3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  (InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearEquiv.contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

def qMean (s : Series T L K H U X k) (t : ℝ) (x : Vec3) :=
  ∑ j ∈ Finset.Icc 1 s.N, field X (s.u.q j) t x

theorem q_level (b : p.Seed) (ht : t ∈ I(T)) (hm : m ≤ order s.N s.N)
    (hr : h*L^4 ≤ 1) (j : ℕ) (hj : j ∈ Finset.Icc 1 s.N) :
    ContDiff ℝ ∞ (field X (s.u.q j) t) ∧
    Weighted m L (p.budget * h) (gradient (field X (s.u.q j) t)) := by
  have hb := p.budget_nonneg
  have hh := p.parent.pos
  have hl := s.d.bg.freq
  obtain ⟨hl',hu⟩ := Finset.mem_Icc.mp hj
  by_cases he : j = 1
  · rw [he,s.leading.2.2.2,show field X (0 : SP T k) t = 0 by rfl]
    refine ⟨contDiff_const, fun i _ x => ?_⟩
    have hg : gradient (0 : Vec3 → ℝ) = 0 := by
      funext y
      simp [gradient]
    rw [hg]
    simp
    positivity
  obtain ⟨r,_,hq,hw⟩ := p.mean_all b (n := j) (Finset.mem_Icc.mpr ⟨by omega,hu⟩)
  refine ⟨by rw [hq,(r.read ht).2]; exact atTime r.hq ht, ?_⟩
  have ha := amp_le hl hh hr le_rfl hl'
  apply ((hw t ht).2.2.lower_order (by unfold order at *; omega : m ≤ order s.N j)).mono
    (zero_le_one.trans hl)
  exact (div_le_self (mul_nonneg hb (amp_nonneg hl hh _))
    (Real.one_le_rpow hl (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (ha.trans (by simp [amp,weight])) hb)

theorem q_mean (b : p.Seed) (ht : t ∈ I(T)) (hm : m ≤ order s.N s.N)
    (hr : h*L^4 ≤ 1) :
    ContDiff ℝ ∞ (qMean s t) ∧ Weighted m h⁻¹
      ((Finset.Icc 1 s.N).card * (p.budget * h)) (gradient (qMean s t)) := by
  have he := p.q_level b ht hm hr
  have hg : gradient (qMean s t) = ∑ j ∈ Finset.Icc 1 s.N, gradient (field X (s.u.q j) t) := by
    funext x
    unfold qMean gradient
    rw [fderiv_fun_sum (fun j hj => (he j hj).1.differentiable (by simp) x),
      map_sum,Finset.sum_apply]
  have hs := weighted_sum (Finset.Icc 1 s.N)
    (fun j hj => grad_smooth (he j hj).1) (fun j hj => (he j hj).2)
  rw [hg]
  refine ⟨ContDiff.sum (fun j hj => (he j hj).1), weighted_relax hs.2 s.d.bg.freq p.parent.pos ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ s.d.bg.freq (by decide : 4 ≠ 0))
    p.parent.pos.le).trans hr

end Series.Scheme
end
end FractalPaper.Branch
