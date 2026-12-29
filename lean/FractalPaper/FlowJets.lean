import FractalPaper.FlowBounds
import TorusEuler.FlowHigherVariations
import TorusEuler.EulerLimitClosure

/-!
# Weighted derivatives of both directions of the label flow

Change time affinely along a segment from s to t. The two first-order
bounds apply with cost K² on the segment. ABC's forced variation estimate
controls the highest derivative, and the nonlinear terms are summed using
the exact degree count on ordered partitions. No exponential bound on
the velocity gradient is required.
-/

open TorusEuler Set
open scoped ContDiff

namespace FractalPaper.FlowJets
noncomputable section

variable {U : Velocity} {X : ℝ → Velocity} {T s t Λ K : ℝ} {m n : ℕ}

private theorem slice {r : ℝ}
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hr : r ∈ Icc 0 T) : ContDiff ℝ ∞ (U r) :=
  contDiffOn_univ.mp (hU.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨hr, mem_univ x⟩))

private def clock (s t r : ℝ) : ℝ := s + r * (t - s)

private lemma segment (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    MapsTo (clock s t) (Icc 0 1) (Icc 0 T) := by
  intro r hr
  have hr' := sub_nonneg.mpr hr.2
  unfold clock
  constructor
  · nlinarith [mul_nonneg hr' hs.1, mul_nonneg hr.1 ht.1]
  · nlinarith [mul_le_mul_of_nonneg_left hs.2 hr', mul_le_mul_of_nonneg_left ht.2 hr.1]

private def velocity (U : Velocity) (s t : ℝ) : Velocity :=
  fun r => (t - s) • U (clock s t r)

private def transition (X : ℝ → Velocity) (s t : ℝ) : ℝ → Velocity :=
  fun r u => X (clock s t r) (clock s t u)

private theorem rescale (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hp : ∀ u ∈ Icc 0 T, SpatiallyPeriodic (U u))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    IsLabelFlowOn (velocity U s t) (transition X s t) (Icc 0 1) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (velocity U s t)) (Icc 0 1 ×ˢ (univ : Set Vec3)) ∧
    ∀ r ∈ Icc 0 1, SpatiallyPeriodic (velocity U s t r) := by
  have hτ := segment hs ht
  refine ⟨⟨fun r hr a => hX.initial _ (hτ hr) a, ?_⟩, ?_, ?_⟩
  · intro r hr a u hu
    have hu' : HasDerivAt (clock s t) (t-s) u := by
      have hv := ((hasDerivAt_id' u).mul_const (t-s)).const_add s
      rw [one_mul] at hv
      exact hv
    exact (hX.trajectory _ (hτ hr) a _ (hτ hu)).scomp u hu'.hasDerivWithinAt hτ
  · have hc : ContDiff ℝ ∞ (fun z : ℝ × Vec3 => (clock s t z.1, z.2)) := by
      unfold clock
      fun_prop
    exact (contDiffOn_const (c := t-s)).smul
      (hU.comp hc.contDiffOn (fun z hz => ⟨hτ hz.1, mem_univ _⟩))
  · intro r hr k x
    exact congrArg (fun y : Vec3 => (t-s) • y) (hp _ (hτ hr) k x)

/-- Every transition, including backwards time, is spatially smooth. -/
theorem smooth_transition (_hT : 0 < T) (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hp : ∀ u ∈ Icc 0 T, SpatiallyPeriodic (U u))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (X s t) := by
  obtain ⟨hY, hV, hq⟩ := rescale hX hU hp hs ht
  refine contDiff_infty.mpr fun n => ?_
  have h := (hY.labelJets_evolve n zero_lt_one hV hq).1 1 (right_mem_Icc.mpr zero_le_one)
  simpa [transition, clock] using h

/-- The cocycle law bounds a general transition using only the two
first-order bounds relative to time zero. -/
theorem first_transition (hT : 0 < T) (hK : 1 ≤ K) (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hp : ∀ u ∈ Icc 0 T, SpatiallyPeriodic (U u))
    (hF : ∀ r ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X 0 r) x‖ ≤ K)
    (hG : ∀ r ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X r 0) x‖ ≤ K)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : Vec3) :
    ‖fderiv ℝ (X s t) x‖ ≤ K^2 := by
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hp
  have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have he : X 0 t ∘ X s 0 = X s t := funext (hX.restart hLip hs h₀ ht)
  rw [← he, fderiv_comp x
    ((smooth_transition hT hX hU hp h₀ ht).differentiable (by simp) _)
    ((smooth_transition hT hX hU hp hs h₀).differentiable (by simp) _), sq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hF _ ht _) (hG _ hs _) (norm_nonneg _) (zero_le_one.trans hK))

private theorem count_ge_one (m : ℕ) : 1 ≤ FlowBounds.C m := by
  unfold FlowBounds.C
  exact le_add_of_nonneg_right (by positivity)

/-- A combinatorial constant independent of K, Λ, T and the flow. -/
def C (m : ℕ) : ℝ := FlowBounds.C m ^ m

theorem C_ge_one (m : ℕ) : 1 ≤ C m := one_le_pow₀ (count_ge_one m)

private def cost (m : ℕ) (K Λ : ℝ) (n : ℕ) : ℝ :=
  K^2 * (FlowBounds.C m * K^9)^(n-1) * Λ^(n-1)

/-- The powers absorb the two factors from the propagator, one K from
the velocity, two per inner block and the number of partitions. -/
private theorem partition_cost (hΛ : 1 ≤ Λ) (hK : 1 ≤ K)
    (c : OrderedFinpartition n) (hb : 2 ≤ c.length) :
    (K^2)^2 * FlowBounds.C m * (K * Λ^(c.length-1) * ∏ i, cost m K Λ (c.partSize i)) ≤
      cost m K Λ n := by
  have hc := count_ge_one m
  have hc0 := zero_le_one.trans hc
  have hK0 := zero_le_one.trans hK
  have hΛ0 := zero_le_one.trans hΛ
  let D := FlowBounds.C m * K^9
  let k := ∑ i, (c.partSize i - 1)
  have he : c.length - 1 + k = n - 1 := by
    have := FlowBounds.block_count c
    dsimp only [k]
    omega
  have hkp : FlowBounds.C m * K^(5+2*c.length) ≤ D^(c.length-1) := by
    unfold D
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (le_self_pow₀ hc (by omega))
      (pow_le_pow_right₀ hK (by omega)) (by positivity) (by positivity)
  have hprod : (∏ i, cost m K Λ (c.partSize i)) =
      (K^2)^c.length * D^k * Λ^k := by
    simp only [cost, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, k, D]
  rw [hprod]
  calc
    _ = (FlowBounds.C m * K^(5+2*c.length)) * D^k * Λ^(n-1) := by
      rw [pow_add K 5, pow_mul, ← he, pow_add Λ]
      ring
    _ ≤ D^(c.length-1) * D^k * Λ^(n-1) := by
      have hD : 0 ≤ D := by unfold D; positivity
      gcongr
    _ ≤ cost m K Λ n := by
      rw [← pow_add, he]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by unfold D; positivity) (one_le_pow₀ hK)) (by positivity)

private theorem cost_le (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hn : 1 ≤ n) (hnm : n ≤ m) :
    cost m K Λ n ≤ C m * K^(9*m) * Λ^(n-1) := by
  have hc := count_ge_one m
  have hK0 := zero_le_one.trans hK
  have hΛ0 := zero_le_one.trans hΛ
  unfold cost C
  rw [mul_pow, ← pow_mul, mul_left_comm (K^2), ← pow_add]
  gcongr
  all_goals omega

private theorem forcing_le {f g : Vec3 → Vec3} {x : Vec3}
    (hΛ : 1 ≤ Λ) (hK : 1 ≤ K) (hn : 2 ≤ n) (hnm : n ≤ m)
    (hf : ContDiffAt ℝ n f (g x)) (hg : ContDiffAt ℝ n g x)
    (houter : ∀ b, 2 ≤ b → b ≤ m → ‖iteratedFDeriv ℝ b f (g x)‖ ≤ K * Λ^(b-1))
    (hinner : ∀ i, 1 ≤ i → i < n → ‖iteratedFDeriv ℝ i g x‖ ≤ cost m K Λ i) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x -
      (fderiv ℝ f (g x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n g x)‖ ≤
      cost m K Λ n / (K^2)^2 := by
  classical
  have hc := FlowBounds.C_pos m
  have hK0 := one_pos.trans_le hK
  have hΛ0 := one_pos.trans_le hΛ
  let S := Finset.univ.filter (fun c : OrderedFinpartition n => 2 ≤ c.length)
  let A := cost m K Λ n / ((K^2)^2 * FlowBounds.C m)
  have hA : 0 ≤ A := by unfold A cost; positivity
  have ht (c : OrderedFinpartition n) (hc' : c ∈ S) :
      ‖iteratedFDeriv ℝ c.length f (g x)‖ *
        (∏ i, ‖iteratedFDeriv ℝ (c.partSize i) g x‖) ≤ A := by
    have hb : 2 ≤ c.length := (Finset.mem_filter.mp hc').2
    have hi (i : Fin c.length) : c.partSize i < n := by
      have := FlowBounds.block_count c
      have h := Finset.single_le_sum (f := fun i => c.partSize i - 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    refine le_trans (mul_le_mul (houter _ hb (c.length_le.trans hnm))
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => hinner _ (c.partSize_pos i) (hi i)))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)) ?_
    exact (le_div_iff₀' (by positivity)).mpr (partition_cost hΛ hK c hb)
  refine (norm_iteratedFDeriv_comp_sub_linear_le (by omega : 0 < n) hf hg).trans ?_
  refine (Finset.sum_le_card_nsmul S _ A ht).trans ?_
  have hS : (S.card : ℝ) ≤ FlowBounds.C m := by
    refine le_trans ?_ (FlowBounds.card_le hnm)
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hS hA).trans_eq ?_
  unfold A
  field_simp

set_option maxHeartbeats 600000 in
private theorem forward (hT : 0 < T) (hT1 : T ≤ 1) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hp : ∀ u ∈ Icc 0 T, SpatiallyPeriodic (U u))
    (hF : ∀ r ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X 0 r) x‖ ≤ K^2)
    (hG : ∀ r ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X r 0) x‖ ≤ K^2)
    (hjet : ∀ j, 2 ≤ j → j ≤ m → ∀ u ∈ Icc 0 T, ∀ x,
      ‖iteratedFDeriv ℝ j (U u) x‖ ≤ K * Λ^(j-1))
    (a : Vec3) (n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖iteratedFDeriv ℝ n (X 0 t) a‖ ≤ cost m K Λ n := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
      simpa [cost] using hF t ht a
    have hn' : 2 ≤ n := by omega
    obtain ⟨hs, _, hrhs, hode⟩ := hX.labelJets_evolve n hT hU hp
    have h₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
    let z (r : ℝ) := iteratedFDeriv ℝ n (X 0 r) a
    let M (r : ℝ) := fderiv ℝ (U r) (X 0 r a)
    let N (r : ℝ) := iteratedFDeriv ℝ n (U r ∘ X 0 r) a -
      (M r).compContinuousMultilinearMap (z r)
    have hz₀ : z 0 = 0 := by
      unfold z
      rw [show X 0 0 = id from funext (hX.initial 0 h₀)]
      exact iteratedFDeriv_id_eq_zero_of_two_le hn' a
    have hM : ContinuousOn M (Icc 0 T) :=
      (contDiffOn_spatialDerivative_of_joint_contDiff (n := ∞) (uniqueDiffOn_Icc hT)
        (hU.of_le (by simp))).continuousOn.comp
        (continuousOn_id.prodMk (HasDerivWithinAt.continuousOn (hX.trajectory 0 h₀ a)))
        (fun r hr => ⟨hr, mem_univ _⟩)
    have hright : ContinuousOn (fun r => iteratedFDeriv ℝ n (U r ∘ X 0 r) a) (Icc 0 T) :=
      hrhs.comp (continuousOn_id.prodMk continuousOn_const)
        (fun r hr => ⟨hr, mem_univ a⟩)
    have hN : ContinuousOn N (Icc 0 T) := by
      let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin n => Vec3) Vec3 Vec3
      have hz : ContinuousOn z (Icc 0 T) := HasDerivWithinAt.continuousOn (hode a)
      exact hright.sub ((L.continuous.comp_continuousOn hM).clm_apply hz)
    have hforce : ∀ r ∈ Icc 0 T, ‖N r‖ ≤ cost m K Λ n / (K^2)^2 := by
      intro r hr
      exact forcing_le hΛ hK hn' hnm ((slice hU hr).contDiffAt.of_le (by simp))
        ((hs r hr).contDiffAt (x := a))
        (fun b hb hbm => hjet b hb hbm r hr _) (fun i hi hin => ih i hin hi (by omega) r hr)
    have hz : ∀ r ∈ Icc 0 T, HasDerivWithinAt z
        ((M r).compContinuousMultilinearMap (z r) + N r) (Icc 0 T) r := by
      intro r hr
      refine (hode a r hr).congr_deriv ?_
      unfold N
      abel
    refine (hX.norm_multilinear_forcedVariation_le hT hT1 (hU.of_le (by simp)) hp a
      hM hN hforce (fun r hr => hF r hr a) (fun r hr => hG r hr _) hz₀ hz ht).trans_eq ?_
    have hK0 := one_pos.trans_le hK
    field_simp

/-- The order-j transition costs exactly j-1 scale factors. Taking s = 0
gives the label map, and t = 0 gives the inverse. The argument does not
impose an ordering on the two times. -/
theorem bound (hT : 0 < T) (hT1 : T ≤ 1) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K)
    (hX : IsLabelFlowOn U X (Icc 0 T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hp : ∀ u ∈ Icc 0 T, SpatiallyPeriodic (U u))
    (hF : ∀ r ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X 0 r) x‖ ≤ K)
    (hG : ∀ r ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X r 0) x‖ ≤ K)
    (hjet : ∀ j, 2 ≤ j → j ≤ m → ∀ u ∈ Icc 0 T, ∀ x,
      ‖iteratedFDeriv ℝ j (U u) x‖ ≤ K * Λ^(j-1))
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ j (X s t) x‖ ≤ C m * K^(9*m) * Λ^(j-1) := by
  obtain ⟨hY, hV, hq⟩ := rescale hX hU hp hs ht
  have hτ := segment hs ht
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hfirst (r u : ℝ) (hr : r ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (a : Vec3) :
      ‖fderiv ℝ (transition X s t r u) a‖ ≤ K^2 :=
    first_transition hT hK hX hU hp hF hG (hτ hr) (hτ hu) a
  have hspeed : ‖t-s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hjet' : ∀ i, 2 ≤ i → i ≤ m → ∀ r ∈ Icc 0 1, ∀ a,
      ‖iteratedFDeriv ℝ i (velocity U s t r) a‖ ≤ K * Λ^(i-1) := by
    intro i hi him r hr a
    unfold velocity
    rw [iteratedFDeriv_const_smul_apply ((slice hU (hτ hr)).contDiffAt.of_le (by simp)),
      norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hspeed).trans (hjet i hi him _ (hτ hr) a)
  have he := forward zero_lt_one le_rfl hΛ hK hY hV hq (fun r hr => hfirst _ _ h₀ hr)
    (fun r hr => hfirst _ _ hr h₀) hjet' x j hj hjm 1 h₁
  refine le_trans ?_ (cost_le hΛ hK hj hjm)
  simpa [transition, clock] using he

end
end FractalPaper.FlowJets
