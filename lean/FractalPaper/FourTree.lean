import FractalPaper.FourPrepare
import FractalPaper.SeedMatch

/-! Initial data for the four trees and the single sequence of Euler
approximations. Mesh first, polynomial second, initial frequency last.
The tolerance is fixed before the choice of a moving frame. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Four
noncomputable section

set_option maxHeartbeats 850000

open Endpoint.Period Handover

variable {w : Field} {z : Vec3} {b : Roots.Frame} {M r : ℝ} {D : ℝ}
    {p₀ : ℕ} {W : ℕ → ℝ} {v : Field}

namespace Prepared

variable (p : Prepared w z b M r)

def labels : Labels := ⟨Fin 4,inferInstance,inferInstance,p.Z⟩

theorem distinct : ∀ i j, i ≠ j → ∀ n, p.Z i-p.Z j+(2*π) • latticeVector n ≠ 0 :=
  fun i j hij n => norm_pos_iff.mp (p.scale.trans_le (p.sep i j hij n))

theorem estimates (hw : ContDiff ℝ ∞ w) (hm : 0 < M)
    (h : Seed.Near v (w+p.u) (r^2)) (x : Vec3) :
    ‖Seed.jet (Seed.physical v) x - Seed.jet w x‖ ≤ (1+M)*r ∧
    ‖fderiv ℝ (fderiv ℝ (Seed.physical v)) x - fderiv ℝ (fderiv ℝ w) x‖ ≤ 1+M := by
  have hr := p.scale
  have hr' := p.small
  have hsq : r^2 ≤ r := by nlinarith
  have eq : Seed.jet (w+p.u) x = Seed.jet w x + Seed.jet p.u x := by
    unfold Seed.jet
    rw [deriv_add hw p.cost.smooth]
    rfl
  constructor
  · have size : ‖Seed.jet p.u x‖ ≤ M*r := Seed.jet_bound.mpr
      ⟨(p.cost.value x).trans (mul_le_mul_of_nonneg_left hsq hm.le),p.cost.first x⟩
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Seed.jet (w+p.u) x) _).trans ?_
    rw [eq,add_sub_cancel_left,← eq]
    rw [add_mul,one_mul]
    exact add_le_add ((h.first x).trans hsq) size
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (fderiv ℝ (fderiv ℝ (w+p.u)) x) _).trans (add_le_add
        ((h.second x).trans (hsq.trans hr')) ?_)
    rw [deriv_add hw p.cost.smooth,fderiv_add
      ((smooth_grad hw).differentiable (by simp) x)
      ((smooth_grad p.cost.smooth).differentiable (by simp) x),add_sub_cancel_left]
    exact p.cost.second x

end Prepared

structure Forest (p₀ : ℕ) (W : ℕ → ℝ) (w : Field) (z : Vec3)
    (b : Roots.Frame) (M r : ℝ) where
  data : Prepared w z b M r
  D : ℝ
  v : Field
  valid : Seed.Field D v
  matchAt : ∀ i, Seed.jet (Seed.physical v) (data.Z i) = Seed.jet (w+data.u) (data.Z i)
  close : ∀ x, ‖Seed.jet (Seed.physical v) x - Seed.jet w x‖ ≤ (1+M)*r ∧
    ‖fderiv ℝ (fderiv ℝ (Seed.physical v)) x - fderiv ℝ (fderiv ℝ w) x‖ ≤ 1+M
  frame : Seed.Frame data.labels v
  length : frame.d = data.d
  axis : frame.e = data.e
  normal : frame.ν = Roots.normal b r
  longitudinal : frame.c = fun _ => data.c
  available : Seed.Available p₀ W frame

namespace Forest

variable (s : Forest p₀ W w z b M r)

def values (i : Fin 4) := Seed.physical s.v (s.data.Z i)

theorem matrix : MatrixMargin b r s.values s.data.μ := by
  have eq : s.values = (w+s.data.u) ∘ s.data.Z :=
    funext (fun i => congrArg Prod.fst (s.matchAt i))
  rw [eq]
  exact s.data.matrix

theorem observer (c : Vec3) : ∃ i, Observed s.data.μ (s.frame.ν i) (s.values i) c := by
  obtain ⟨i,h⟩ := s.data.observer c
  have eq : s.values i = (w+s.data.u) (s.data.Z i) := congrArg Prod.fst (s.matchAt i)
  exact ⟨i,by rw [s.normal,eq]; exact h⟩

end Forest

theorem four_tree :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w : Field},
    ContDiff ℝ ∞ w → periodic (2*π) w → (∀ x, divergence w x = 0) →
    ∀ z : Vec3, ∃ (b : Roots.Frame) (M : ℝ), 0 < M ∧ ∀ᶠ N in atTop,
      Nonempty (Forest p₀ W w z b M (mesh N)) := by
  obtain ⟨W₀,hm,build⟩ := Seed.matching_tree
  refine ⟨W₀,hm,?_⟩
  intro W mw hw p₀ hp w sw pw dw z
  obtain ⟨b,M,hM,make⟩ := prepare sw dw z
  refine ⟨b,M,hM,?_⟩
  filter_upwards [make] with N hn
  obtain ⟨p⟩ := hn
  have per : periodic (2*π) (w+p.u) := by
    intro n x
    simp only [Pi.add_apply,pw n x,p.cost.per n x]
  have div (x : Vec3) : divergence (w+p.u) x = 0 := by
    rw [Four.divergence_add sw p.cost.smooth,dw,p.cost.div,zero_add]
  obtain ⟨D,v,h,near,agree,f,fl,fa,fn,fc,run⟩ :=
    build W mw hw p₀ hp (sw.add p.cost.smooth) per div
      (I := p.labels) (c := fun _ => p.c) p.distinct p.length p.unit
      (Roots.normal_unit b _) p.ortho p.jet _ (sq_pos_of_pos p.scale)
  exact ⟨⟨p,D,v,h,agree,p.estimates sw hM near,f,fl,fa,fn,fc,run⟩⟩

end
end FractalPaper.Four
