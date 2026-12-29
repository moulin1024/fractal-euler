import FractalPaper.SlowDistance
import FractalPaper.SlowCoordinates

/-! Compare the two solutions in the initial coordinates fixed in the
construction. The initial comparison costs a difference of read maps.
The reference norm is kept in every denominator until the final lift. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Slow
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H B h t τ δ : ℝ} {U : Velocity} {X : ℝ → Velocity} {k o x : Vec3}
variable {d : Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {i : Initial d E}

variable [CompleteSpace E] {κ a : ℝ → Vec3}

def ampError (B K δ : ℝ) :=
  let A := K*(4*K^5)*K
  δ*B+B*(A*(δ+B*(2*B*δ))+Real.exp 1*A^2*B*(2*B^2*(δ+(δ+B*(2*B*δ))+δ)))

theorem Pair.coordinate_error (p : Pair i x o B δ)
    (ht₀ : τ ∈ I(T)) (hh : 0 < h) (hJ : ‖i.J o‖ ≤ 1) (hR : ‖i.R o‖ ≤ 1)
    (ref : Reference τ T K (fun t => d.osc.strain t o) κ a)
    (eqk : ∀ t ∈ Icc τ T, h • d.osc.covector t o = κ t)
    (small : (K*(4*K^5)*K)*(2*B^2*(δ+(δ+B*(2*B*δ))+δ)) ≤ 1)
    {y : ℝ → E} (init : y τ = i.read τ x (a τ))
    (ode : ∀ u ∈ Icc τ T, HasDerivWithinAt y (i.generatorAt x u (y u)) (Icc τ T) u)
    (ht : t ∈ Icc τ T) :
    ‖i.lift t x (y t) - a t‖ ≤ ampError B K δ * ‖a t‖ := by
  let A := K*(4*K^5)*K
  let dR := δ+B*(2*B*δ)
  let dG := 2*B^2*(δ+(δ+B*(2*B*δ))+δ)
  have hB := zero_lt_one.trans_le p.size
  have hδ := p.nonneg
  have hK := zero_lt_one.trans_le ref.size
  have hA : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ dG := by unfold dG; positivity
  have sub : Icc τ T ⊆ I(T) := Icc_subset_Icc_left ht₀.1
  have ha := left_mem_Icc.mpr ht₀.2
  have hperp : ⟪d.osc.covector τ o, a τ⟫_ℝ = 0 := by
    have e := ref.orthogonal τ ha
    rw [← eqk τ ha,real_inner_smul_left] at e
    exact (mul_eq_zero.mp e).resolve_left hh.ne'
  have phys (z : ℝ) (hz : z ∈ Icc τ T) : HasDerivWithinAt a
      (affineWaveAmplitudeOperator (d.osc.strain z o) (d.osc.covector z o) (a z)) (Icc τ T) z := by
    have e := ref.wave z hz
    rw [← eqk z hz,scale_affine hh _ _ (cov_ne d (sub hz) o)] at e
    exact e
  obtain ⟨sol,back⟩ := i.read_solution ht₀ phys hperp
  obtain ⟨dg,cont,dif⟩ := beta_derivative ht₀.1 ref
  have cmp := weighted_near_label_difference_norm_le hA hd ref.duration small
    (i.continuous_generator ht₀.1 o) (i.continuous_generator ht₀.1 x)
    (fun u hu => p.gen u (sub hu)) ref.pos dif cont
    (i.center_forward ht₀.1 hh hJ hR ref eqk) ode sol ht
  have he : ‖y τ - i.read τ o (a τ)‖ / ‖a τ‖ ≤ dR := by
    rw [init,div_le_iff₀ (ref.pos _ ha),← _root_.sub_apply]
    exact ((i.read τ x-i.read τ o).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (p.readDiff _ ht₀) (norm_nonneg _))
  have hs : ‖y τ‖ / ‖a τ‖ ≤ B := by
    rw [init,div_le_iff₀ (ref.pos _ ha)]
    exact ((i.read τ x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (p.read _ ht₀).1 (norm_nonneg _))
  have hdif : ‖y t - i.read t o (a t)‖ ≤
      (A*dR+Real.exp 1*A^2*B*dG)*‖a t‖ := by
    rw [← div_le_iff₀ (ref.pos _ ht)]
    exact cmp.trans (add_le_add (mul_le_mul_of_nonneg_left he hA)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hd))
  let v := i.read t o (a t)
  have hv : ‖v‖ ≤ B*‖a t‖ := ((i.read t o).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (p.read _ (sub ht)).2 (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (i.lift t x v) _).trans ?_
  have h₁ : ‖i.lift t x (y t) - i.lift t x v‖ ≤
      B*((A*dR+Real.exp 1*A^2*B*dG)*‖a t‖) := by
    rw [← map_sub]
    exact ((i.lift t x).le_opNorm _).trans (mul_le_mul (p.lift _ (sub ht)) hdif
      (norm_nonneg _) hB.le)
  have h₂ : ‖i.lift t x v - a t‖ ≤ δ*(B*‖a t‖) := by
    calc
      _ = ‖(i.lift t x - i.lift t o) v‖ := by
        rw [_root_.sub_apply,show i.lift t o v = a t from back t ht]
      _ ≤ _ := ((i.lift t x - i.lift t o).le_opNorm _).trans
        (mul_le_mul (p.liftDiff _ (sub ht)) hv (norm_nonneg _) hδ)
  exact (add_le_add h₁ h₂).trans_eq (by
    change _ = (δ*B+B*(A*dR+Real.exp 1*A^2*B*dG))*‖a t‖
    ring)

end
end FractalPaper.Control.Slow
