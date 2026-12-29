import FractalPaper.ControlDistance

/-! The parent size B and the reference-wave budget K enter different
parts of the comparison. Keeping them separate saves the powers of K
needed at the packet scale, even with the general flow jet bound. -/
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

open LocalizedAmplitude

/-- All profiles are unchanged when using the smaller background bound. -/
def reset (d : Frame T L K H U X k) (b : Background T L B H U X) :
    Frame T L B H U X k :=
  ⟨b,d.G,d.M,d.κ,d.coframe,d.strain,d.osc⟩

def samePlane (i : Initial d E) (b : Background T L B H U X) :
    Initial (reset d b) E :=
  ⟨i.J,i.R,i.smoothJ,i.smoothR,i.left,i.right⟩

/-- Compare one label with the center of the same packet. The factor
multiplying the relative wave-vector error does not depend on h. -/
structure Pair (i : Initial d E) (x o : Vec3) (B δ : ℝ) : Prop where
  size : 1 ≤ B
  nonneg : 0 ≤ δ
  lift : ∀ t ∈ I(T), ‖i.lift t x‖ ≤ B
  read : ∀ t ∈ I(T), ‖i.read t x‖ ≤ B ∧ ‖i.read t o‖ ≤ B
  liftDiff : ∀ t ∈ I(T), ‖i.lift t x - i.lift t o‖ ≤ δ
  readDiff : ∀ t ∈ I(T), ‖i.read t x - i.read t o‖ ≤ δ+B*(2*B*δ)
  strain : ∀ t ∈ I(T), ‖d.osc.strain t x - d.osc.strain t o‖ ≤ δ
  carrier : ∀ t ∈ I(T), ‖d.osc.covector t x - d.osc.covector t o‖ ≤
    B*δ*‖d.osc.covector t o‖
  gen : ∀ t ∈ I(T), ‖i.generatorAt x t - i.generatorAt o t‖ ≤
    2*B^2*(δ+(δ+B*(2*B*δ))+δ)

theorem compare (i : Initial d E) (b : Background T L B H U X)
    (hJ : ‖i.J o‖ ≤ 1) (hR : ‖i.R o‖ ≤ 1)
    (eJ : i.J x = i.J o) (eR : i.R x = i.R o)
    (eκ : d.osc.covector 0 x = d.osc.covector 0 o)
    (hx : ∃ n, ‖(x+latticeVector n)-o‖ ≤ (L*K^32)⁻¹) :
    Pair i x o B (Distance.baseCost * B^19 / K^32) := by
  let δ := Distance.baseCost * B^19 / K^32
  have hL := zero_lt_one.trans_le b.freq
  have hK := zero_lt_one.trans_le d.bg.size
  have hB := zero_lt_one.trans_le b.size
  have hC := Distance.base_pos
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have close (t) (ht : t ∈ I(T)) : ‖F X t x - F X t o‖ ≤ δ ∧
      ‖G X t x - G X t o‖ ≤ δ ∧ ‖d.osc.strain t x - d.osc.strain t o‖ ≤ δ := by
    have e : flowCost 1 B * L * (B*(L*K^32)⁻¹) = δ := by
      unfold δ
      rw [Distance.flow_coeff]
      field_simp
    rw [← e]
    exact Distance.close_radius (reset d b) (by positivity) ht hx
  have h0 := left_mem_Icc.mpr b.pos.le
  have hc {t} (ht : t ∈ I(T)) :=
    b.flow.labelDerivative_inverse b.pos (b.smooth.of_le (by simp)) b.periodic h0 ht
  have hn := d.osc.initial_nonzero o
  have hr : ‖i.R x‖ ≤ 1 := eR ▸ hR
  refine ⟨b.size,hδ,fun t ht => lift_norm (b.forward t ht x) (eJ ▸ hJ),
    fun t ht => ⟨read_norm (cov_ne d ht x) (b.backward t ht _) hr,
      read_norm (cov_ne d ht o) (b.backward t ht _) hR⟩,?_,?_,
    fun t ht => (close t ht).2.2,?_,?_⟩
  · intro t ht
    unfold Initial.lift
    rw [eJ]
    exact lift_change (close t ht).1 hJ
  · intro t ht
    have hp := projection_change hB.le hn (hc ht x).1 (hc ht o).1
      (b.forward t ht x) (b.forward t ht o) (close t ht).2.1
    unfold Initial.read
    rw [eR]
    refine read_change hB.le (cov_ne d ht x) (b.backward t ht _) hR (close t ht).2.1 ?_
    rw [cov_eq d ht x,cov_eq d ht o,eκ]
    exact hp
  · intro t ht
    rw [cov_eq d ht x,cov_eq d ht o,eκ]
    have he := ((G X t x - G X t o).adjoint).le_opNorm (d.osc.covector 0 o)
    rw [LinearIsometryEquiv.norm_map,map_sub,_root_.sub_apply] at he
    have hu := (coframe_covector_nonzero_and_norm_le _ hn (hc ht o).1 (b.forward t ht o)).2
    exact he.trans ((mul_le_mul (close t ht).2.1 hu (norm_nonneg _) hδ).trans_eq
      (by change δ * (B * ‖(G X t o).adjoint (d.osc.covector 0 o)‖) = B*δ*_; ring))
  · intro t ht
    exact (samePlane i b).generator_close hJ hR eJ eR eκ ht (close t ht)

end
end FractalPaper.Control.Slow
