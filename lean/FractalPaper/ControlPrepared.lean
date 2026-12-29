import FractalPaper.ControlDirections
import FractalPaper.ControlFrame
import FractalPaper.ControlRealize

/-! Initial coordinates on one fixed copy of ℝ² for the entire family.
All orders use the very same frame and covector field. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {ρ : ℝ} {o : ι → Vec3}
variable {ν : ι → Vec3} {a : ι → Arc} {h : ℝ}

structure Prepared (b : Bumps L K ρ o) (h : ℝ) (ν : ι → Vec3)
    {d : Branch.Frame T L K H U X k} (i : Initial d Two) : Prop where
  budget : ∀ r, i.Budget r h (initialCost r K)
  J : ∀ x, ‖i.J x‖ ≤ 1
  R : ∀ x, ‖i.R x‖ ≤ 1
  equal : ∀ j x, x ∈ b.c.S j → i.J x = i.J (o j) ∧ i.R x = i.R (o j)
  germ : ∀ j x, x ∈ b.c.S j →
    ∀ᶠ y in 𝓝 x, d.osc.covector 0 y = h⁻¹ • ν j

namespace Bumps
variable (b : Bumps L K ρ o)

theorem realize (bg : Background T L K H U X) (k : Vec3) (hh : 0 < h)
    (lo : ∀ i, 1 ≤ K^2*‖ν i‖) (up : ∀ i, ‖ν i‖ ≤ K^2) :
    ∃ (d : Branch.Frame T L K H U X k) (i : Initial d Two), Prepared b h ν i := by
  have hl := zero_le_one.trans bg.freq
  have hn : ∀ j, ν j ≠ 0 := by
    intro j he
    have := lo j
    norm_num [he] at this
  choose a ha using fun j => Arc.reach (ν j) (hn j)
  let q := h⁻¹ • b.vector a ν
  have hp := b.mag_pos bg.size lo
  have hq : ∀ x, q x ≠ 0 := by
    intro x
    apply smul_ne_zero (inv_ne_zero hh.ne')
    exact norm_pos_iff.mp ((b.vector_norm a bg.size lo x).symm ▸ hp x)
  obtain ⟨d,hd⟩ := prescribed_frame bg k q
    ((b.vector_jet 0 a hl up).1.const_smul h⁻¹)
    (fun n x => by simp only [q,Pi.smul_apply,b.vector_per a ν n x]) hq
  have hd' (x : Vec3) : d.osc.covector 0 x = h⁻¹ • b.vector a ν x := hd x
  obtain ⟨j,r,hj,hr,hjr,hrj⟩ := standard_plane
  have cm := (b.rotation_jet 0 a hl).1
  let i : Initial d Two := {
    J := fun x => (b.rotation a x).comp j
    R := fun x => r.comp (b.rotation a x)
    smoothJ := cm.clm_comp contDiff_const
    smoothR := contDiff_const.clm_comp cm
    left := by
      intro x
      ext z : 1
      simp only [ContinuousLinearMap.comp_apply,rotation,Function.comp_apply,
        turn_twice (b.axis_unit a x)]
      exact DFunLike.congr_fun hjr z
    right := by
      intro x
      rw [hd',vector,smul_smul,rotation,Function.comp_apply]
      rw [← turn_projection (b.axis_unit a x) (mul_ne_zero (inv_ne_zero hh.ne') (hp x).ne'),
        ← hrj]
      rfl
  }
  have scale : (fun x => h • d.osc.covector 0 x) = b.vector a ν := by
    funext x
    rw [hd',smul_inv_smul₀ hh.ne']
  have hrot (x) : ‖b.rotation a x‖ ≤ 1 := turn_le (b.axis_unit a x)
  refine ⟨d,i,?_,?_,?_,?_,?_⟩
  · intro m
    obtain ⟨cv,hv⟩ := b.vector_jet m a hl up
    obtain ⟨ct,hw⟩ := b.rotation_jet m a hl
    have hj' : Weighted m L (headCost m K) i.J :=
      hw.compCLM (wconst m hl hj) hl ct contDiff_const
    have hr' : Weighted m L (headCost m K) i.R := by
      have hh' := (wconst m hl hr).compCLM hw hl contDiff_const ct
      rw [mul_one,← mul_one ((2:ℝ)^m * turnCost m K)] at hh'
      exact hh'
    have h₁ := hj'.nonneg
    have h₂ := hv.nonneg
    have h₃ : headCost m K ≤ initialCost m K := by unfold initialCost; linarith [sq_nonneg K]
    refine ⟨hj'.mono hl h₃,hr'.mono hl h₃,?_,?_⟩
    · rw [scale]
      exact hv.mono hl (by unfold initialCost; linarith [sq_nonneg K])
    · intro x
      rw [show h • d.osc.covector 0 x = _ from congrFun scale x,b.vector_norm a bg.size lo]
      exact ((inv_le_iff_one_le_mul₀ (hp x)).mpr (b.mag_low bg.size lo x)).trans
        (by unfold initialCost; linarith)
  · intro x
    exact ((b.rotation a x).opNorm_comp_le j).trans (mul_le_one₀ (hrot x) (norm_nonneg _) hj)
  · intro x
    exact (r.opNorm_comp_le (b.rotation a x)).trans (mul_le_one₀ hr (norm_nonneg _) (hrot x))
  · intro l x hx
    have he := (b.rotation_core a l hx).eq_of_nhds.trans
      (b.rotation_core a l (b.center l)).eq_of_nhds.symm
    simp only [i,he,and_self]
  · intro l x hx
    filter_upwards [b.vector_core ha l hx] with y hy
    rw [hd',hy]

end Bumps

end
end FractalPaper.Control
