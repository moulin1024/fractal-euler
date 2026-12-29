import FractalPaper.SyncTree

/-! Uniform convergence of the physical velocities through terminal time.
Stage j holds the input of step j, so its first missing increment is paid
for at frequency exp (scaleQ (j+1)). No restriction on the strategy enters. -/
open Set Filter TorusEuler
open scoped Topology Real

namespace FractalPaper.Handover
noncomputable section

variable {p₀ : ℕ} {Qi Hv Tₛ : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W 0 I} {rule : Strategy p₀ Qi Hv W}
  {seq : ∀ j, Position p₀ Qi Hv W j}

local notation "Q" => scaleQ p₀ Qi W
local notation "T₀" => Parameters.T (Real.log (p₀ * Qi))
local notation "err" => (fun j => Real.exp (-(49/100:ℝ) * Q j))

/-- The limit uses only the actual sequence. Its properties below hold
on any common closed subinterval of the stage intervals. -/
def treeVelocity (seq : ∀ j, Position p₀ Qi Hv W j) : Velocity :=
  fun t x => limUnder atTop (fun j => (seq j).stage.U t x)

private theorem error_halves (hp : 2 ≤ p₀) (hu : 10 ≤ Qi) (j : ℕ) :
    2 * err (j+1) ≤ err j := by
  have pos : 0 < Qi := by linarith only [hu]
  have hq : 10 ≤ Q j := hu.trans (le_scaleQ' hp pos j)
  have hd : (2:ℝ) ≤ scaleDeg p₀ Qi W j := by exact_mod_cast hp.trans (le_scaleDeg p₀ Qi W j)
  have grow : 2*Q j ≤ Q (j+1) := by
    rw [scaleQ_succ]
    exact mul_le_mul_of_nonneg_right hd (by linarith only [hq])
  calc
    _ ≤ Real.exp 1 * err (j+1) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [grow,hq]

private theorem error_limit (hp : 2 ≤ p₀) (hu : 10 ≤ Qi) :
    Tendsto (fun j => 2 * err (j+1)) atTop (𝓝 0) := by
  have pos : 0 < Qi := by linarith only [hu]
  have ht := (scaleQ_tendsto (W := W) hp pos).comp (tendsto_add_atTop_nat 1)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop (by norm_num : (0:ℝ) < 49/100))
  simpa only [Function.comp_def, neg_mul, mul_zero] using he.const_mul 2

namespace Plays

variable (h : Plays S rule seq)
include h

theorem velocity_step (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (T₀ j)) (x : Vec3) :
    ‖(seq (j+1)).stage.U t x - (seq j).stage.U t x‖ ≤ err (j+1) := by
  rw [(h.2 j).coherence.1]
  exact ((seq j).stage.result.increment t ht x).trans_eq (by rw [← Real.exp_mul,mul_comm])

variable (hp : 2 ≤ p₀) (hu : 10 ≤ Qi) (hT : ∀ j, Tₛ ≤ Parameters.T (Real.log (p₀ * Qi)) j)
include hp hu hT

theorem velocity_tail (j n : ℕ) (le : j ≤ n) (t : ℝ) (ht : t ∈ Icc 0 Tₛ) (x : Vec3) :
    ‖(seq n).stage.U t x - (seq j).stage.U t x‖ ≤ 2 * err (j+1) := by
  have stronger : ‖(seq n).stage.U t x - (seq j).stage.U t x‖ + 2 * err (n+1) ≤
      2 * err (j+1) := by
    induction n,le using Nat.le_induction with
    | base => rw [sub_self,norm_zero,zero_add]
    | succ n le ih =>
      have step := h.velocity_step n t (Icc_subset_Icc_right (hT n) ht) x
      have tail := error_halves (W := W) hp hu (n+1)
      have tri := norm_sub_le_norm_sub_add_norm_sub
        ((seq (n+1)).stage.U t x) ((seq n).stage.U t x) ((seq j).stage.U t x)
      linarith only [ih,step,tail,tri]
  exact (le_add_of_nonneg_right (by positivity)).trans stronger

theorem velocity_from_seed (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 Tₛ) (x : Vec3) :
    ‖(seq j).stage.U t x - S.U t x‖ ≤ 2*Real.exp (-(49/100:ℝ)*Qi) := by
  have e := h.velocity_tail hp hu hT 0 j (Nat.zero_le _) t ht x
  rw [h.1] at e
  have hq := le_scaleQ' (W := W) hp (by linarith only [hu] : 0 < Qi) (0+1)
  exact e.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hq (by norm_num))) (by norm_num))

theorem velocity_tendsto (t : ℝ) (ht : t ∈ Icc 0 Tₛ) (x : Vec3) :
    Tendsto (fun j => (seq j).stage.U t x) atTop (𝓝 (treeVelocity seq t x)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ ?_ (error_limit (W := W) hp hu)))
  intro j n le
  rw [dist_comm,dist_eq_norm]
  exact h.velocity_tail hp hu hT j n le t ht x

theorem velocity_limit_tail (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 Tₛ) (x : Vec3) :
    ‖treeVelocity seq t x - (seq j).stage.U t x‖ ≤ 2 * err (j+1) := by
  apply le_of_tendsto ((h.velocity_tendsto hp hu hT t ht x).sub_const _).norm
  exact (eventually_ge_atTop j).mono (fun n le => h.velocity_tail hp hu hT j n le t ht x)

theorem velocity_limit_from_seed (t : ℝ) (ht : t ∈ Icc 0 Tₛ) (x : Vec3) :
    ‖treeVelocity seq t x - S.U t x‖ ≤ 2*Real.exp (-(49/100:ℝ)*Qi) :=
  le_of_tendsto ((h.velocity_tendsto hp hu hT t ht x).sub_const _).norm
    (Eventually.of_forall (fun n => h.velocity_from_seed hp hu hT n t ht x))

theorem velocity_uniform :
    TendstoUniformlyOn (fun j => Function.uncurry (seq j).stage.U)
      (Function.uncurry (treeVelocity seq)) atTop (Icc 0 Tₛ ×ˢ univ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε he => ?_)
  filter_upwards [(error_limit (W := W) hp hu).eventually (gt_mem_nhds he)] with j hj
  rintro ⟨t,x⟩ ⟨ht,_⟩
  rw [dist_eq_norm]
  exact (h.velocity_limit_tail hp hu hT j t ht x).trans_lt hj

theorem velocity_continuous :
    ContinuousOn (Function.uncurry (treeVelocity seq)) (Icc 0 Tₛ ×ˢ univ) := by
  apply (h.velocity_uniform hp hu hT).continuousOn
  exact (Eventually.of_forall fun j => (seq j).stage.input.smooth.continuousOn.mono
    (Set.prod_mono (Icc_subset_Icc_right (hT j)) Subset.rfl)).frequently

theorem velocity_periodic (t : ℝ) (ht : t ∈ Icc 0 Tₛ) :
    Endpoint.Period.periodic (2*π) (treeVelocity seq t) := by
  intro n x
  have e := h.velocity_tendsto hp hu hT t ht (x + (2*π) • latticeVector n)
  exact tendsto_nhds_unique e ((h.velocity_tendsto hp hu hT t ht x).congr'
    (Eventually.of_forall (fun j =>
      ((seq j).stage.input.periodic t (Icc_subset_Icc_right (hT j) ht) n x).symm)))

end Plays
end
end FractalPaper.Handover
