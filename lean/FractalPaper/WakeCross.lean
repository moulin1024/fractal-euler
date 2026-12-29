import FractalPaper.SliceOrigin
import FractalPaper.WakeSlow

/-! The observer data that the lower bounds need, for one root and one
constant frame. The three bounds V₀, V₁ and α₀ depend on the solution only,
which is the source of uniformity over all frames. -/

open Set Filter TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {p₀ : ℕ} {u H : ℝ} {W : ℕ → ℝ}

/-- The observer moves with the constant velocity -v, and time runs slower by β. -/
structure Cross (seq : ∀ j, Position p₀ u H W j) (tEnd V₀ V₁ α₀ : ℝ)
    (o : (seq 0).labels.Index) (v : Vec3) (β V α : ℝ) (ξ : Vec3) : Prop where
  positive : 0 < V₀
  opening : 0 < α₀
  one : 1 ≤ V₁
  frame : 1 ≤ β
  slow : ‖v‖ ≤ V₁*β
  unit : ‖ξ‖ = 1
  lower : V₀ ≤ V
  upper : V ≤ V₁
  wide : α₀ ≤ α
  narrow : α ≤ 1/2
  normal : ∀ j (i : (seq j).labels.Index), FromRoot (seq 0).stage o (seq j).stage i →
    ∀ t ∈ Icc (s (Real.log (p₀*u)) j) (T (Real.log (p₀*u)) j),
      2*α ≤ |⟪ξ,normalize ((seq j).stage.k i t)⟫_ℝ|
  drift : ∀ j k, ∀ t ∈ Icc 0 tEnd, ∀ x, ‖x - (seq 0).labels.z o‖ ≤ 3*ρ p₀ u W 0 →
    ‖β⁻¹ • ((seq j).stage.U t ((seq k).stage.X 0 t x) + v) - V • ξ‖ ≤ α*V/2

theorem normalize_le (x : Vec3) : ‖normalize x‖ ≤ 1 := by
  by_cases h : x = 0
  · rw [h,NormedSpace.normalize_zero_eq_zero,norm_zero]
    exact zero_le_one
  · exact (NormedSpace.norm_normalize_eq_one_iff.mpr h).le

private theorem root_copy {I : Labels} {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
    {seq : ∀ j, Position p₀ u H W j} (play : Plays S rule seq) (o : I.Index) :
    ∃ o' : (seq 0).labels.Index, (seq 0).labels.z o' = I.z o ∧
      ∀ j (i : (seq j).labels.Index), FromRoot (seq 0).stage o' (seq j).stage i →
        FromRoot S o (seq j).stage i := by
  have e := play.1
  generalize seq 0 = P at e ⊢
  subst e
  exact ⟨o,rfl,fun _ _ h => h⟩

variable {n : ℕ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

/-- Every frame selects one of the four roots, with bounds from the sample only. -/
theorem Sample.crossed (s : Sample p₀ W w z D n) (mixed : ¬Plain D s.c) :
    ∃ V₀ V₁ α₀ : ℝ, 0 < V₀ ∧ 1 ≤ V₁ ∧ 0 < α₀ ∧ ∀ y : Vec3, ∃ o V α ξ,
      Cross s.h.seq s.t V₀ V₁ α₀ o (s.factor • y) (1+‖y‖) V α ξ := by
  obtain ⟨b,M,r,F,S,scale,init,play,-,obs⟩ := s.observers_play mixed
  let l := Seed.amplitude p₀ s.u F.frame.d
  let B := Roots.seedBound F.values
  have hl : s.factor = l := by simp only [Sample.factor,l,scale]
  have pos : 0 < l := init.positive
  have hB : 1 ≤ B := le_trans (by linarith only [norm_nonneg (F.values 0)])
    (Roots.seedBound_le F.values 0)
  have hμ := F.data.margin
  have q : 1000000 ≤ Real.log (p₀*s.u) := ((s.h.seq 0).stage.path
    (s.h.seq 0).labels.populated.some).large
  have one : 1 ≤ l*B+1 := by linarith only [mul_pos pos (zero_lt_one.trans_le hB)]
  refine ⟨l*F.data.μ,l*B+1,F.data.μ/(4*B),by positivity,one,by positivity,fun y => ?_⟩
  obtain ⟨o,⟨unit,lo,hi,wide,normal,drift⟩,-⟩ := obs y
  obtain ⟨o',ho,back⟩ := root_copy play o
  let α := Roots.aperture (F.values o) y (F.frame.ν o)
  refine ⟨o',_,α,_,⟨by positivity,by positivity,one,by linarith only [norm_nonneg y],?_,
    unit,lo,?_,wide,?_,?_,?_⟩⟩
  · rw [hl,norm_smul,Real.norm_of_nonneg pos.le]
    refine mul_le_mul ?_ (by linarith only [norm_nonneg y]) (norm_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hB pos.le]
  · linarith only [hi]
  · have t := times q 0
    have h := normal 0 o' (back 0 o' .root) (Parameters.s (Real.log (p₀*s.u)) 0)
      (left_mem_Icc.mpr t.2.2.le)
    have h' := (abs_real_inner_le_norm (Roots.axis (F.values o) y)
      (normalize ((s.h.seq 0).stage.k o' (Parameters.s (Real.log (p₀*s.u)) 0)))).trans
        (mul_le_one₀ unit.le (norm_nonneg _) (normalize_le _))
    linarith only [h.trans h']
  · exact fun j i hi t ht => normal j i (back j i hi) t ht
  · intro j k t ht x hx
    rw [hl]
    refine drift j k t ht x ?_
    rw [ho] at hx
    refine hx.trans_eq ?_
    rw [radius_eq]
    rfl

/-- For a fixed solution all later scales are large. -/
theorem Realization.big {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {t : ℝ} (h : Realization a H f t c) {C : ℝ} :
    ∀ᶠ j in atTop, C ≤ M (Real.log (p₀*u)) j ∧ Stage.Big p₀ u W j := by
  have q := ((h.seq 0).stage.path (h.seq 0).labels.populated.some).large
  have lim : Tendsto (M (Real.log (p₀*u))) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    unfold sigma
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 400)).const_mul_atTop
      (by positivity)
  filter_upwards [lim.eventually_ge_atTop C,lim.eventually_ge_atTop 100,
    lim.eventually_ge_atTop (Bernstein.C 2)] with j h₁ h₂ h₃
  exact ⟨h₁,Real.one_le_exp ((by linarith only [a.hundred] : 0 ≤ u).trans
    (le_scaleQ' a.degree_two (by linarith only [a.hundred]) j)),h₃,h₂,(nested q j).2.2.le⟩

/-- Largeness of one generation, relative to the constants of the sample. -/
structure Ready (p₀ : ℕ) (u : ℝ) (W : ℕ → ℝ) (V₁ α₀ : ℝ) (i : ℕ) : Prop where
  big : Stage.Big p₀ u W i
  thin : 4 ≤ α₀*M (Real.log (p₀*u)) i
  swift : (2*V₁)^2 ≤ M (Real.log (p₀*u)) i

theorem Realization.ready {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {t V₁ α₀ : ℝ} (h : Realization a H f t c)
    (hα : 0 < α₀) : ∀ᶠ j in atTop, Ready p₀ u W V₁ α₀ j := by
  filter_upwards [h.big (C := 4/α₀),h.big (C := (2*V₁)^2)] with j h₁ h₂
  exact ⟨h₁.2,(div_le_iff₀' hα).mp h₁.1,h₂.1⟩

end
end FractalPaper.Bands
