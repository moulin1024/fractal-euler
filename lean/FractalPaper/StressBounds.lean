import FractalPaper.Coefficients
import TorusEuler.PhaseProfileEstimates
import TorusEuler.TruncatedParentResidual

/-!
# Disjoint packet stresses on one time slice

The stress has one global term per ordered pair of orders. Only the
oscillatory products are summed over packets. Selecting one packet in a
neighborhood before taking derivatives avoids a factor counting packets.
We use ABC's unit-period angle, momentum tensor and second-index divergence.
-/

open Filter Set TorusEuler FractalPaper.Endpoint
open scoped ContDiff Topology

namespace FractalPaper.Stress
noncomputable section

abbrev Profile := Vec3 → ℝ → Vec3

variable {ι : Type*} [Fintype ι] {S : ι → Set Vec3}
  {b i : Vec3 → Vec3} {v w : ι → Profile}
  {Λ A B : ℝ} {r : ℕ}

def product (v w : Profile) (x : Vec3) (θ : ℝ) : MomentumTensor :=
  momentumTensor (v x θ) (w x θ)

def localStress (v w : Profile) (x : Vec3) : MomentumTensor :=
  phaseMean (product v w x)

def pair (b i : Vec3 → Vec3) (v w : ι → Profile) (x : Vec3) : MomentumTensor :=
  momentumTensor (b x) (i x) + ∑ a, localStress (v a) (w a) x

def force (b i : Vec3 → Vec3) (v w : ι → Profile) : Vec3 → Vec3 :=
  momentumTensorDivergence ∘ fderiv ℝ (pair b i v w)

theorem product_smooth {p q : Profile} (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) :
    ContDiff ℝ ∞ (Function.uncurry (product p q)) :=
  (momentumTensor.contDiff.comp hp).clm_apply hq

theorem localStress_smooth {p q : Profile} (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hq : ContDiff ℝ ∞ (Function.uncurry q)) : ContDiff ℝ ∞ (localStress p q) :=
  (contDiff_and_iteratedFDeriv_phaseInterval (product_smooth hp hq) 0 1).1

theorem pair_smooth (hb : ContDiff ℝ ∞ b) (hi : ContDiff ℝ ∞ i)
    (hv : ∀ a, ContDiff ℝ ∞ (Function.uncurry (v a)))
    (hw : ∀ a, ContDiff ℝ ∞ (Function.uncurry (w a))) :
    ContDiff ℝ ∞ (pair b i v w) :=
  ((momentumTensor.contDiff.comp hb).clm_apply hi).add
    (ContDiff.sum (fun a _ => localStress_smooth (hv a) (hw a)))

theorem momentumTensor_norm : ‖momentumTensor‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one
  intro u v
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [momentumTensor_apply, norm_smul, one_mul, mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v j) (norm_nonneg _)

theorem localStress_weighted {p q : Profile} (hΛ : 0 ≤ Λ)
    (hp : ContDiff ℝ ∞ (Function.uncurry p)) (hq : ContDiff ℝ ∞ (Function.uncurry q))
    (hP : ∀ θ, Weighted r Λ B (fun x => p x θ))
    (hQ : ∀ θ, Weighted r Λ A (fun x => q x θ)) :
    Weighted r Λ (2^r * B * A) (localStress p q) := by
  intro j hj x
  unfold localStress
  rw [iteratedFDeriv_phaseMean (product_smooth hp hq)]
  apply norm_phaseMean_le
  intro θ _
  exact (hP θ).bilinear (hQ θ) hΛ (hp.comp (contDiff_id.prodMk contDiff_const))
    (hq.comp (contDiff_id.prodMk contDiff_const)) momentumTensor momentumTensor_norm j hj x

/-- All other packets vanish on a common neighborhood. This selects a
single packet even at a point on the boundary of its support. -/
theorem select [Nonempty ι] (hs : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a d => Disjoint (S a) (S d)) (x : Vec3) :
    ∃ a : ι, ∀ᶠ y in 𝓝 x, ∀ d, d ≠ a → y ∉ S d := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, ∀ d, d ≠ a → x ∉ S d := by
    by_cases h : ∃ a, x ∈ S a
    · obtain ⟨a, hx⟩ := h
      exact ⟨a, fun d hda => disjoint_left.mp (hd hda.symm) hx⟩
    · exact ⟨Classical.arbitrary ι, fun d _ hx => h ⟨d,hx⟩⟩
  refine ⟨a, eventually_all.mpr fun d => ?_⟩
  by_cases he : d = a
  · exact Eventually.of_forall fun _ hda => (hda he).elim
  · exact ((hs d).isOpen_compl.eventually_mem (ha d he)).mono fun _ hy _ => hy

theorem disjoint_weighted [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Vec3 → E} (hs : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a d => Disjoint (S a) (S d))
    (hz : ∀ a x, x ∉ S a → f a x = 0)
    (hf : ∀ a, Weighted r Λ A (f a)) :
    Weighted r Λ A (fun x => ∑ a, f a x) := by
  intro j hj x
  obtain ⟨a, ha⟩ := select hs hd x
  have he : (fun y => ∑ d, f d y) =ᶠ[𝓝 x] f a := by
    filter_upwards [ha] with y hy
    exact Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
      (fun d _ hda => hz d y (hy d hda))
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf a j hj x

theorem pair_weighted [Nonempty ι] (hΛ : 0 ≤ Λ) (hs : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a d => Disjoint (S a) (S d))
    (hb : ContDiff ℝ ∞ b) (hi : ContDiff ℝ ∞ i)
    (hv : ∀ a, ContDiff ℝ ∞ (Function.uncurry (v a)))
    (hw : ∀ a, ContDiff ℝ ∞ (Function.uncurry (w a)))
    (hz : ∀ a x, x ∉ S a → ∀ θ, v a x θ = 0)
    (hB : Weighted r Λ B b) (hA : Weighted r Λ A i)
    (hV : ∀ a θ, Weighted r Λ B (fun x => v a x θ))
    (hW : ∀ a θ, Weighted r Λ A (fun x => w a x θ)) :
    Weighted r Λ (2^r * B * A + 2^r * B * A) (pair b i v w) := by
  have hz' : ∀ a x, x ∉ S a → localStress (v a) (w a) x = 0 := by
    intro a x hx
    simp [localStress, phaseMean, product, hz a x hx]
  exact (hB.bilinear hA hΛ hb hi momentumTensor momentumTensor_norm).add
    (disjoint_weighted hs hd hz' (fun a =>
      localStress_weighted hΛ (hv a) (hw a) (hV a) (hW a)))
    ((momentumTensor.contDiff.comp hb).clm_apply hi)
    (ContDiff.sum (fun a _ => localStress_smooth (hv a) (hw a)))

def cost (r : ℕ) : ℝ := (1 + ‖momentumTensorDivergence‖) * 2 * 2^(r+3)

theorem cost_pos (r : ℕ) : 0 < cost r := by unfold cost; positivity

/-- The order r+2 forcing requires r+3 derivatives on the two inputs.
The coefficient has no dependence on the number of nodes. -/
theorem force_weighted [Nonempty ι] (hΛ : 0 ≤ Λ) (hs : ∀ a, IsClosed (S a))
    (hd : Pairwise fun a d => Disjoint (S a) (S d))
    (hb : ContDiff ℝ ∞ b) (hi : ContDiff ℝ ∞ i)
    (hv : ∀ a, ContDiff ℝ ∞ (Function.uncurry (v a)))
    (hw : ∀ a, ContDiff ℝ ∞ (Function.uncurry (w a)))
    (hz : ∀ a x, x ∉ S a → ∀ θ, v a x θ = 0)
    (hB : Weighted (r+3) Λ B b) (hA : Weighted (r+3) Λ A i)
    (hV : ∀ a θ, Weighted (r+3) Λ B (fun x => v a x θ))
    (hW : ∀ a θ, Weighted (r+3) Λ A (fun x => w a x θ)) :
    Weighted (r+2) Λ (cost r * B * A * Λ) (force b i v w) := by
  have h := pair_weighted hΛ hs hd hb hi hv hw hz hB hA hV hW
  have hc := (pair_smooth hb hi hv hw).fderiv_right (m := ∞) (by simp)
  intro j hj x
  unfold force
  refine (momentumTensorDivergence.norm_iteratedFDeriv_comp_left hc.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  refine (mul_le_mul (le_add_of_nonneg_left zero_le_one) (h (j+1) (by omega) x)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold cost
  rw [pow_succ Λ]
  ring

end
end FractalPaper.Stress
