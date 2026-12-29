import FractalPaper.BranchRelay
import TorusEuler.TerminalTransverseTime
import TorusEuler.TerminalHierarchyLinearTime

/-! Label time is material time in the moving frame. We differentiate the
selected transverse profile at the same mixed spatial order. The completion
is estimated by extracting its derivative from the preceding linear relay. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch.Series
noncomputable section

set_option maxHeartbeats 1600000

variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}

variable (s : Series T L K H U X k) (w : Window (T := T))

abbrev dt := HierarchyTwistedProfile.timeDerivative (E := Vec3) (k := k) s.d.bg.pos

def matrixNorm (r : ℕ) : Seminorm ℝ (MP T k) :=
  unweightedSeminorm False L⁻¹ 1 r s.d.bg.pos

def pressureNorm (r : ℕ) : Seminorm ℝ (SP T k) :=
  amplitudeSeminorm False L⁻¹ 1 r s.d.bg.pos w.start w.stop w.β w.cont w.pos

def timeCoeffs := s.d.osc.timeCoefficients 1 one_ne_zero

def timeCost (r : ℕ) (A : MP T k) :=
  terminalApplyFieldCost Vec3 Vec3 r * s.matrixNorm r A

theorem timeCost_nonneg (r : ℕ) (A : MP T k) : 0 ≤ s.timeCost r A :=
  mul_nonneg (terminalApplyFieldCost_nonneg _ _ _) (apply_nonneg _ _)

theorem weighted_action (r : ℕ) (A : MP T k) (V : VP T k) :
    s.W w r (applyField A V) ≤ s.timeCost r A * s.W w r V := by
  rw [timeCost,mul_assoc]
  exact terminalWeighted_applyField_le s.d.bg.pos w.start w.stop w.cont w.pos L⁻¹ 1 r A V

/-- Neither the pressure nor a higher spatial seminorm enters. -/
theorem transverse_time (r : ℕ) {F : VP T k}
    (o : TransverseResult s.d.bg.pos s.d.G s.d.M s.d.κ F) :
    s.W w r (s.dt o.output.V) ≤
      s.timeCost r s.timeCoeffs.velocity * s.W w r o.output.V +
      s.timeCost r s.timeCoeffs.source * s.W w r F := by
  rw [dt,o.projected_profile s.timeCoeffs]
  exact (map_add_le_add _ _ _).trans (add_le_add
    (s.weighted_action w r _ _) (s.weighted_action w r _ _))

theorem dt_material (V : VP T k) :
    s.dt V = s.d.op.material V - applyField s.d.M V := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t,a,θ⟩ hx
  rw [dt,timeDerivative_apply _ _ hx.1]
  change _ = (s.d.op.material V).val.val.val (t,a,θ) - (applyField s.d.M V).val.val.val (t,a,θ)
  rw [applyField_eval _ _ hx]
  have hm := Transverse.material_value s.d.bg.pos s.d.G s.d.M s.d.κ V
    (Transverse.strain_independent s.d.osc) hx.1 a θ
  change (s.d.op.material V).val.val.val (t,a,θ) = _ at hm
  rw [hm, (Transverse.strain_independent s.d.osc) (t,a,0) ⟨hx.1,mem_univ _⟩ θ]
  exact (add_sub_cancel_right _ _).symm

namespace Scheme
variable {s} {c : Cover ι} (p : s.Scheme c τ h D)

theorem time_v (hn : n ∈ Finset.Icc 2 s.N) (l : p.Level n B) (i : ι) :
    let r := order s.N n
    s.W (p.win i) r (s.dt (p.v n i)) ≤
      (s.timeCost r s.timeCoeffs.velocity + s.timeCost r s.timeCoeffs.source) *
        (B * amp L h n) := by
  intro r
  rw [p.eq_wave hn,add_mul]
  refine (s.transverse_time (p.win i) r _).trans (add_le_add ?_ ?_)
  · rw [← p.eq_wave hn]
    exact mul_le_mul_of_nonneg_left (l.osc i) (s.timeCost_nonneg _ _)
  · exact mul_le_mul_of_nonneg_left (l.source hn i) (s.timeCost_nonneg _ _)

end Scheme

private theorem mixed_sum (ℓ : ℝ) (f : Fin 3 → Vec3 × ℝ → Vec3)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (u : List (Fin 4)) (x : Vec3 × ℝ) :
    phaseOperatorWord (hierarchyMixedDirection ℓ 1) u (fun y => ∑ i, f i y) x =
      ∑ i, phaseOperatorWord (hierarchyMixedDirection ℓ 1) u (f i) x := by
  induction u generalizing x with
  | nil => rfl
  | cons j u ih =>
    change fderiv ℝ (phaseOperatorWord (hierarchyMixedDirection ℓ 1) u
      (fun y => ∑ i, f i y)) x (hierarchyMixedDirection ℓ 1 j x) = _
    rw [funext ih, fderiv_fun_sum]
    · simp only [_root_.sum_apply, phaseOperatorWord, phaseDirectionalDerivative]
    · exact fun i _ => (contDiff_phaseOperatorWord (fun _ => contDiff_const) (hf i)
        u).differentiable (by simp) x

abbrev RelayBudget (r : ℕ) (h B : ℝ) :=
  WaveRelayCoefficientBudget L⁻¹ 1 r B
    (fun (t : Icc w.τ T) x => s.d.G.val.val.val (t,x,0))
    (fun (t : Icc w.τ T) x => s.d.M.val.val.val (t,x,0))
    (fun (t : Icc w.τ T) x => h • s.d.κ.val.val.val (t,x,0))

theorem weighted_gradient {r : ℕ} (p : SP T k) (hc : s.RelayBudget w r h B) :
    s.W w r (s.d.op.labelGrad p) ≤ count r * (3 * (2^r * B * s.pressureNorm w (r+1) p)) := by
  let A := Icc w.τ T
  have ha : A ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left w.start
  let b (t : ℝ) := (w.β t)⁻¹
  let f := weightedSlices A b p
  let R (i : Fin 3) (t : A) (x : Vec3 × ℝ) :=
    hierarchyRelayPressureRow L⁻¹ (s.d.G.val.val.val (t,x.1,0)) i
  let z (i : Fin 3) (t : A) (x : Vec3 × ℝ) :=
    R i t x (phaseDirectionalDerivative (hierarchyMixedDirection L⁻¹ 1 i.castSucc) (f t) x)
  have he : weightedSlices A b (s.d.op.labelGrad p) = fun t x => ∑ i, z i t x := by
    funext t x
    have ht := ha t.property
    let P (y : Vec3 × ℝ) := p.val.val.val (t,y)
    have hJ : hierarchyRelayLabelJet (f t) x =
        b t • fderiv ℝ (fun y => p.val.val.val (t,y,x.2)) x.1 := by
      have hd : DifferentiableAt ℝ P x :=
        (HierarchySmoothProfile.contDiff_labelPhase_slice p.val.val ht).differentiable (by simp) x
      have hj : hierarchyRelayLabelJet P x = fderiv ℝ (fun y => p.val.val.val (t,y,x.2)) x.1 := by
        rw [hierarchyRelayLabelJet, (hasFDerivAt_profile_partials hd).fderiv]
        ext v
        simp [P]
      change hierarchyRelayLabelJet (b t • P) x = _
      rw [← hj,hierarchyRelayLabelJet, hierarchyRelayLabelJet, fderiv_const_smul_field]
      rfl
    change b t • (HierarchySmoothProfile.labelGradient s.d.bg.pos s.d.G.val.val p.val.val).val
      (t,x.1,x.2) = _
    rw [HierarchySmoothProfile.labelGradient_eq_adjoint_gradient _ _ _ ht,
      s.d.independent (t,x.1,0) ⟨ht,mem_univ _⟩ x.2, gradient]
    have hL := zero_lt_one.trans_le s.d.bg.freq
    refine Eq.trans ?_ (pulledBackGradient_eq_weightedCoordinateSum (inv_ne_zero hL.ne') 1
      (s.d.G.val.val.val (t,x.1,0)) (f t) x)
    rw [hJ,map_smul,map_smul]
  have hf : ∀ t, ContDiff ℝ ∞ (f t) := weightedSlices_smooth ha b p
  have hz (t : A) (i : Fin 3) : ContDiff ℝ ∞ (z i t) :=
    ((hc.gradient i).1 t).clm_apply (((hf t).fderiv_right (by simp)).clm_apply contDiff_const)
  have hP : HierarchyRelayWordBound L⁻¹ 1 (r+1) (s.pressureNorm w (r+1) p) f :=
    hierarchyRelayWordBound_of_finiteNorm (fun u _ =>
      hierarchyTwistedMixedWord_bddAbove_weighted s.d.bg.pos L⁻¹ 1 False u p ha b
        (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr w.stop) w.cont w.pos).choose_spec)
  have hz' (i : Fin 3) : HierarchyRelayWordBound L⁻¹ 1 r
      (2^r * B * s.pressureNorm w (r+1) p) (z i) :=
    hierarchyRelayWordBound_labelTerm (hc.gradient i).1 hf (hc.gradient i).2 hP i
  have hs : HierarchyRelayWordBound L⁻¹ 1 r (3 * (2^r * B * s.pressureNorm w (r+1) p))
      (weightedSlices A b (s.d.op.labelGrad p)) := by
    rw [he]
    refine ⟨mul_nonneg (by norm_num) (hz' 0).1,fun u hu t x => ?_⟩
    rw [mixed_sum _ (fun i => z i t) (hz t)]
    apply (norm_sum_le _ _).trans
    convert Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hz' i).2 u hu t x) using 1
    simp
  exact hs.finiteNorm_le

theorem time_from_relay {r : ℕ} (C : VP T k) (p : SP T k) (hc : s.RelayBudget w r h B) :
    s.W w r (s.dt C) ≤
      s.W w r (s.d.op.material C + s.d.op.labelGrad p) +
      count r * (3 * (2^r * B * s.pressureNorm w (r+1) p)) +
      s.timeCost r s.d.M * s.W w r C := by
  let W := s.W w r
  have sub (x z : VP T k) : W (x - z) ≤ W x + W z := by
    rw [sub_eq_add_neg]
    simpa only [map_neg_eq_map] using map_add_le_add W x (-z)
  have he : s.dt C = (s.d.op.material C + s.d.op.labelGrad p) -
      s.d.op.labelGrad p - applyField s.d.M C := by rw [dt_material, add_sub_cancel_right]
  rw [he]
  exact (sub _ _).trans (add_le_add ((sub _ _).trans
    (add_le_add le_rfl (s.weighted_gradient w p hc))) (s.weighted_action w r s.d.M C))

namespace Scheme
variable {s} {c : Cover ι} (p : s.Scheme c τ h D)

/-- The material-time derivative of the complete packet at its assigned
order. The relay and pressure terms come from the preceding order. -/
theorem time_y (hn : n ∈ Finset.Icc 2 s.N) (l : p.Level n B) (i : ι) (q : SP T k) :
    let r := order s.N n
    s.W (p.win i) r (s.dt (p.y n i)) ≤
      (s.timeCost r s.timeCoeffs.velocity + s.timeCost r s.timeCoeffs.source) *
        (B * amp L h n) +
      (s.W (p.win i) r (s.d.op.material (p.curl n i) + s.d.op.labelGrad q) +
        count r * (3 * (2^r * (D*L) * p.P i (r+1) q)) +
        s.timeCost r s.d.M * s.W (p.win i) r (p.curl n i)) := by
  intro r
  have he : p.y n i = p.v n i + p.curl n i :=
    (p.yp n i).unique ((p.vp n i).add (p.curl_piece hn i))
  have hl := (Finset.mem_Icc.mp hn).1
  have hr : r ≤ order s.N 1 := by unfold r order; omega
  rw [he,map_add]
  exact (map_add_le_add _ _ _).trans (add_le_add (p.time_v hn l i)
    (s.time_from_relay (p.win i) (p.curl n i) q (h := h) (B := D*L) (p.coeff r hr)))

end Scheme
end
end FractalPaper.Branch.Series
