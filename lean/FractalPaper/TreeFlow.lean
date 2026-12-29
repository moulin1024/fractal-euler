import FractalPaper.TreeJets
import FractalPaper.StageFlow

/-! The two physical flow limits through terminal time. We take the outputs
of the steps: the first omitted transition then has input frequency L_{j+1}.
The relative motion estimate controls the backward map directly, so no
derivative of the inverse flow is needed for summability. -/

open Set Filter TorusEuler
open scoped Topology ContDiff

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 650000

variable {p₀ : ℕ} {Qi Hv tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ Qi Hv W 0 I} {rule : Strategy p₀ Qi Hv W}
  {seq : ∀ j, Position p₀ Qi Hv W j}

local notation "L₀" => (fun j => Real.exp (scaleQ p₀ Qi W j))
local notation "M₀" => Parameters.M (Real.log (p₀ * Qi))
local notation "T₀" => Parameters.T (Real.log (p₀ * Qi))
local notation "slab₀" => Set.prod (Icc 0 tEnd) (univ : Set Vec3)

def treeFlow (seq : ∀ j, Position p₀ Qi Hv W j) : Velocity :=
  fun t x => limUnder atTop (fun j => (seq j).stage.Z 0 t x)

def treeInverse (seq : ∀ j, Position p₀ Qi Hv W j) : Velocity :=
  fun t x => limUnder atTop (fun j => (seq j).stage.Z t 0 x)

private theorem motion_budget {L M : ℝ} (hl : 0 < L) (hm : 1 ≤ M^(1/100:ℝ)) (mp : 0 < M) :
    (L*(M^10)^32)⁻¹/12 ≤ L⁻¹ ∧ M^(1/100:ℝ)*((L*(M^10)^32)⁻¹/12) ≤ L⁻¹ := by
  have m : 1 ≤ M := by
    by_contra! h
    exact (Real.rpow_lt_one mp.le h (by norm_num : (0:ℝ) < 1/100)).not_ge hm
  have a : M^(1/100:ℝ) ≤ (M^10)^32 := by
    rw [← pow_mul,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le m (by norm_num)
  have b : M^(1/100:ℝ)*((L*(M^10)^32)⁻¹/12) ≤ L⁻¹ := by
    have := mul_le_mul_of_nonneg_right a
      (by positivity : 0 ≤ (L*(M^10)^32)⁻¹/12)
    refine this.trans ?_
    field_simp
    norm_num
  exact ⟨(le_mul_of_one_le_left (by positivity) hm).trans b,b⟩

namespace Plays

variable (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ Qi)
    (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀ * Qi)) j)
include h hT

theorem flow_step (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x : Vec3) :
    ‖(seq j).stage.Z 0 t x - (seq (j+1)).stage.Z 0 t x‖ ≤ (L₀ (j+1))⁻¹ ∧
    ‖(seq j).stage.Z t 0 x - (seq (j+1)).stage.Z t 0 x‖ ≤ (L₀ (j+1))⁻¹ := by
  have hs : t ∈ Icc 0 (T₀ j) := Icc_subset_Icc_right (hT j) ht
  have hr : t ∈ Icc 0 (T₀ (j+1)) := Icc_subset_Icc_right (hT (j+1)) ht
  have inv (i : ℕ) (hi : t ∈ Icc 0 (T₀ i)) := (seq i).stage.result.stage.flow_inverse
    (seq i).stage.input.pos (seq i).stage.result.flow (left_mem_Icc.mpr (hi.1.trans hi.2)) hi
  have move := fun y => (seq (j+1)).stage.result.motion y t hr
  have grad := (seq (j+1)).stage.input.forward t hr
  rw [(h.2 j).coherence.2.1] at move grad
  have budget := motion_budget (Real.exp_pos (scaleQ p₀ Qi W (j+1))) (M := M₀ (j+1))
    (seq (j+1)).stage.input.one (Real.exp_pos _)
  constructor
  · have c := (seq j).stage.result.stage.flow_transition (seq j).stage.input.pos
      (seq j).stage.result.flow (left_mem_Icc.mpr (seq j).stage.input.pos.le) hs
    let y := (seq (j+1)).stage.Z 0 t x
    have lip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => c.differentiable (by simp) z) (fun z _ => grad z)
      (mem_univ x) (mem_univ ((seq j).stage.Z t 0 y))
    rw [(inv j hs).2 y,norm_sub_rev] at lip
    exact lip.trans ((mul_le_mul_of_nonneg_left (move x)
      (zero_le_one.trans (seq (j+1)).stage.input.one)).trans budget.2)
  · have a := move ((seq (j+1)).stage.Z t 0 x)
    rw [(inv (j+1) hr).2 x] at a
    exact a.trans budget.1

omit h hT in
private theorem uniform_flow_limit (hp : 2 ≤ p₀) (hu : 10 ≤ Qi)
    {F : ℕ → Velocity} (step : ∀ j t, t ∈ Icc 0 tEnd → ∀ x,
      ‖F j t x - F (j+1) t x‖ ≤ (L₀ (j+1))⁻¹) :
    TendstoUniformlyOn (fun j => Function.uncurry (F j))
      (fun z => limUnder atTop (fun j => F j z.1 z.2)) atTop slab₀ ∧
    ∀ j t, t ∈ Icc 0 tEnd → ∀ x,
      ‖limUnder atTop (fun i => F i t x) - F j t x‖ ≤ 2*(L₀ (j+1))⁻¹ := by
  have sum : Summable (fun k => (L₀ (k+1))⁻¹) := by
    simpa only [Nat.add_comm 1] using (tree_frequency_tail (W := W) hp hu 1).1
  obtain ⟨f,c,tail⟩ := exists_uniformLimit_of_summable_increments
    (F := fun j => Function.uncurry (F j)) (s := slab₀) 0 sum
    (fun j _ z hz => by rw [dist_eq_norm]; exact step j z.1 hz.1 z.2)
  have he (z : ℝ × Vec3) (hz : z ∈ slab₀) :
      limUnder atTop (fun j => F j z.1 z.2) = f z := (c.tendsto_at hz).limUnder_eq
  refine ⟨c.congr_right (fun z hz => (he z hz).symm),?_⟩
  intro j t ht x
  have e := he (t,x) ⟨ht,mem_univ _⟩
  rw [← dist_eq_norm,dist_comm,e]
  refine (tail j (Nat.zero_le _) (t,x) ⟨ht,mem_univ _⟩).trans ?_
  simpa only [Nat.add_assoc,Nat.add_comm 1] using
    (tree_frequency_tail (W := W) hp hu (j+1)).2

include hp hu

theorem flow_uniform :
    TendstoUniformlyOn (fun j => Function.uncurry ((seq j).stage.Z 0))
      (Function.uncurry (treeFlow seq)) atTop slab₀ :=
  (uniform_flow_limit (F := fun j => ((seq j).stage.Z 0)) hp hu
    (fun j t ht x => (h.flow_step hT j t ht x).1)).1

theorem flow_continuous :
    ContinuousOn (Function.uncurry (treeFlow seq)) slab₀ := by
  apply (h.flow_uniform hp hu hT).continuousOn
  exact (Eventually.of_forall fun j => ((seq j).stage.result.stage.flow_forward
    (seq j).stage.input.pos (seq j).stage.result.flow).continuousOn.mono
      (Set.prod_mono (Icc_subset_Icc_right (hT j)) Subset.rfl)).frequently

theorem flow_tendsto (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x : Vec3) :
    Tendsto (fun j => (seq j).stage.Z 0 t x) atTop (𝓝 (treeFlow seq t x)) :=
  (h.flow_uniform hp hu hT).tendsto_at (x := (t,x)) ⟨ht,mem_univ _⟩

theorem flow_limit_tail (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x : Vec3) :
    ‖treeFlow seq t x - (seq j).stage.Z 0 t x‖ ≤ 2*(L₀ (j+1))⁻¹ :=
  (uniform_flow_limit (F := fun j => ((seq j).stage.Z 0)) hp hu
    (fun j t ht x => (h.flow_step hT j t ht x).1)).2 j t ht x

theorem inverse_uniform :
    TendstoUniformlyOn (fun j => Function.uncurry (fun t => (seq j).stage.Z t 0))
      (Function.uncurry (treeInverse seq)) atTop slab₀ :=
  (uniform_flow_limit (F := fun j => (fun t => (seq j).stage.Z t 0)) hp hu
    (fun j t ht x => (h.flow_step hT j t ht x).2)).1

theorem inverse_continuous :
    ContinuousOn (Function.uncurry (treeInverse seq)) slab₀ := by
  apply (h.inverse_uniform hp hu hT).continuousOn
  exact (Eventually.of_forall fun j => ((seq j).stage.result.stage.flow_backward
    (seq j).stage.input.pos (seq j).stage.result.flow).continuousOn.mono
      (Set.prod_mono (Icc_subset_Icc_right (hT j)) Subset.rfl)).frequently

theorem inverse_tendsto (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x : Vec3) :
    Tendsto (fun j => (seq j).stage.Z t 0 x) atTop (𝓝 (treeInverse seq t x)) :=
  (h.inverse_uniform hp hu hT).tendsto_at (x := (t,x)) ⟨ht,mem_univ _⟩

theorem inverse_limit_tail (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 tEnd) (x : Vec3) :
    ‖treeInverse seq t x - (seq j).stage.Z t 0 x‖ ≤ 2*(L₀ (j+1))⁻¹ :=
  (uniform_flow_limit (F := fun j => (fun t => (seq j).stage.Z t 0)) hp hu
    (fun j t ht x => (h.flow_step hT j t ht x).2)).2 j t ht x

end Plays
end
end FractalPaper.Handover
