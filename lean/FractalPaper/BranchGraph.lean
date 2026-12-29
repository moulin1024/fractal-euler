import FractalPaper.StressPhysical
import TorusEuler.PhysicalHierarchyProfileBounds

/-!
# Physical jets on a variable phase graph

Rescale labels by L before composing. ABC's mixed words then bound
the whole joint derivative in label and angle. The phase may have
arbitrary size, since only its positive-order jets enter the graph estimate.
-/

open Filter Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff Topology

namespace FractalPaper.Branch
noncomputable section

open Endpoint

set_option maxHeartbeats 600000

variable {T L K H A D h t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {φ : Vec3 → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def graphCost (m : ℕ) (K D : ℝ) : ℝ :=
  (m.factorial : ℝ) * 4^m * (flowCost m K + D)^m

theorem graphCost_growth (m : ℕ) {d : ℝ → ℝ} (hd : PolyGrowth d) :
    PolyGrowth (fun K => graphCost m K (d K)) := by
  have hr : PolyGrowth (rate m) :=
    (PolyGrowth.const (Bernstein.C (m+1))).mul PolyGrowth.id
  have hf : PolyGrowth (flowCost m) :=
    (PolyGrowth.const (FlowJets.C (m+1))).mul (hr.pow (9*(m+1)))
  exact (PolyGrowth.const ((m.factorial : ℝ) * 4^m)).mul ((hf.add hd).pow m)

theorem graphCost_pos (m : ℕ) (hK : 1 ≤ K) (hD : 0 ≤ D) : 0 < graphCost m K D := by
  have := one_pos.trans_le (flowCost_one m hK)
  unfold graphCost
  positivity

theorem scaled_profile_jet (hT : 0 < T) (ℓ δ : ℝ) (m : ℕ)
    (f : HierarchyTwistedProfile T k E)
    (hf : unweightedSeminorm False ℓ δ m hT f ≤ A) (ht : t ∈ Icc 0 T) :
    PhaseJetBound m (4^m * A)
      (scaledPhaseProfile ℓ δ (fun a θ => f.val.val.val (t,a,θ))) := by
  let g (s : Icc (0 : ℝ) T) (a : Vec3) (θ : ℝ) := f.val.val.val (s,a,θ)
  have hw : HierarchyRelayWordBound ℓ δ m A (fun s => Function.uncurry (g s)) := by
    refine ⟨(apply_nonneg _ f).trans hf, fun w hw s x => ?_⟩
    exact (mixed_word_bound hT ℓ δ f s.property w
      (mem_hierarchyAdmissibleWords.mp hw).1 x).trans hf
  exact scaledPhaseProfile_jetBound_of_hierarchyRelayWordBound (f := g) hw ⟨t,ht⟩
    (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht)

private theorem inner_graph (bg : Background T L K H U X) (m : ℕ)
    (ht : t ∈ Icc 0 T) (hh : 0 < h) (hs : h * L ≤ 1) (hD : 0 ≤ D)
    (hφ : ContDiff ℝ ∞ φ) (x : Vec3)
    (hdφ : ∀ i < m, ‖iteratedFDeriv ℝ i (fderiv ℝ φ) x‖ ≤ D * h⁻¹ * L^i)
    (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun y => (L • X t 0 y, φ y)) x‖ ≤
      ((flowCost m K + D) * h⁻¹)^j := by
  have hc := Stress.inverse_smooth bg ht
  have hL := one_pos.trans_le bg.freq
  have hF := flowCost_one m bg.size
  have hFD : 1 ≤ flowCost m K + D := hF.trans (le_add_of_nonneg_right hD)
  have hscale : L ≤ h⁻¹ := by
    simpa using (le_inv_mul_iff₀ hh).mpr hs
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [iteratedFDeriv_prodMk (hc.const_smul L).contDiffAt hφ.contDiffAt (by simp),
    ContinuousMultilinearMap.opNorm_prod, mul_pow, pow_succ h⁻¹, mul_comm (h⁻¹ ^ i), ← mul_assoc]
  have hw := le_self_pow₀ hFD (Nat.succ_ne_zero i)
  apply max_le
  · have hu := bg.transition m ht (left_mem_Icc.mpr bg.pos.le) (i+1) hj (by omega) x
    rw [iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    refine (mul_le_mul_of_nonneg_left hu hL.le).trans ?_
    rw [Nat.add_sub_cancel, ← mul_assoc, mul_comm L]
    exact mul_le_mul (mul_le_mul ((le_add_of_nonneg_right hD).trans hw) hscale hL.le
      (by positivity)) (pow_le_pow_left₀ hL.le hscale i) (by positivity) (by positivity)
  · rw [← norm_iteratedFDeriv_fderiv]
    refine (hdφ i (by omega)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left
      (zero_le_one.trans hF)).trans hw) (by positivity))
      (pow_le_pow_left₀ hL.le hscale i) (by positivity) (by positivity)

/-- Only the phase derivatives at x are needed. This is also valid for
twisted pressure profiles and other Banach-valued coefficients. -/
theorem profile_graph_at (bg : Background T L K H U X) (m : ℕ)
    (f : HierarchyTwistedProfile T k E)
    (hf : unweightedSeminorm False L⁻¹ 1 m bg.pos f ≤ A) (ht : t ∈ Icc 0 T)
    (hh : 0 < h) (hs : h * L ≤ 1) (hD : 0 ≤ D) (hφ : ContDiff ℝ ∞ φ) (x : Vec3)
    (hdφ : ∀ i < m, ‖iteratedFDeriv ℝ i (fderiv ℝ φ) x‖ ≤ D * h⁻¹ * L^i)
    (d : ℕ) (hd : d ≤ m) :
    ‖iteratedFDeriv ℝ d (fun y => f.val.val.val (t, X t 0 y, φ y)) x‖ ≤
      graphCost m K D * A * (h⁻¹)^d := by
  let g := scaledPhaseProfile L⁻¹ 1 (fun a θ => f.val.val.val (t,a,θ))
  let Y (y : Vec3) := (L • X t 0 y, φ y)
  have hL := one_pos.trans_le bg.freq
  have hc : ContDiff ℝ ∞ g :=
    (HierarchySmoothProfile.contDiff_labelPhase_slice f.val.val ht).comp
      (labelPhaseScale L⁻¹ 1).contDiff
  have hY : ContDiff ℝ ∞ Y := ((Stress.inverse_smooth bg ht).const_smul L).prodMk hφ
  have he : (fun y => f.val.val.val (t, X t 0 y, φ y)) = g ∘ Y := by
    funext y
    simp [g, Y, scaledPhaseProfile, labelPhaseScale_apply, inv_smul_smul₀ hL.ne']
  have hout := scaled_profile_jet bg.pos L⁻¹ 1 m f hf ht
  have hA := (apply_nonneg _ f).trans hf
  have hFD : 1 ≤ flowCost m K + D :=
    (flowCost_one m bg.size).trans (le_add_of_nonneg_right hD)
  rw [he]
  refine (norm_iteratedFDeriv_comp_le hc hY (n := d) (by simp) x
    (fun i hi => hout i (hi.trans hd) _)
    (fun j hj hjd => inner_graph bg m ht hh hs hD hφ x hdφ j hj (hjd.trans hd))).trans ?_
  rw [mul_pow, ← mul_assoc]
  calc
    _ ≤ (m.factorial : ℝ) * (4^m * A) * (flowCost m K + D)^m * (h⁻¹)^d := by
      gcongr
    _ = _ := by unfold graphCost; ring

/-- Global graph estimate at the fast scale. -/
theorem physical_graph (bg : Background T L K H U X) (m : ℕ) (f : VP T k)
    (hf : unweightedSeminorm False L⁻¹ 1 m bg.pos f ≤ A) (ht : t ∈ Icc 0 T)
    (hh : 0 < h) (hs : h * L ≤ 1) (hφ : ContDiff ℝ ∞ φ)
    (hdφ : Weighted m L (D * h⁻¹) (fderiv ℝ φ)) :
    Weighted m h⁻¹ (graphCost m K D * A) (fun x => Stress.phys X f t x (φ x)) := by
  have hD := nonneg_of_mul_nonneg_left hdφ.nonneg (inv_pos.mpr hh)
  exact fun d hd x => profile_graph_at bg m f hf ht hh hs hD hφ x
    (fun i hi => hdφ i hi.le x) d hd

end
end FractalPaper.Branch
