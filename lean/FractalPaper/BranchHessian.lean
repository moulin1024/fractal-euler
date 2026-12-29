import FractalPaper.BranchAllowance

/-!
# Pressure curvature after removing the leading oscillation

The mean pressure retains the slow scale L. Every oscillatory pressure
above the first level gains a factor h L⁴. Both bounds fit the existing
pressure allowance, which is polynomial in the coefficient budgets.
-/

open Filter Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Branch.Series.Scheme
noncomputable section

open Endpoint

set_option maxHeartbeats 1300000

variable {T L K H τ h D A t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {ι : Type*} [Fintype ι] {s : Series T L K H U X k} {c : Cover ι}
  {p : s.Scheme c τ h D}

private theorem hess_sum {f : ℕ → Vec3 → ℝ} {I : Finset ℕ}
    (hf : ∀ j ∈ I, ContDiff ℝ ∞ (f j)) (x : Vec3) :
    fderiv ℝ (gradient (fun y => ∑ j ∈ I, f j y)) x =
      ∑ j ∈ I, fderiv ℝ (gradient (f j)) x := by
  have he : gradient (fun y => ∑ j ∈ I, f j y) = ∑ j ∈ I, gradient (f j) := by
    funext y
    unfold gradient
    rw [fderiv_fun_sum (fun j hj => (hf j hj).differentiable (by simp) y),
      map_sum,Finset.sum_apply]
  rw [he, fderiv_sum (fun j hj => (grad_smooth (hf j hj)).differentiable (by simp) x)]

namespace Graph
variable (g : p.Graph)

/-- First oscillatory pressure read on the same phase graph as the full series. -/
def leadingPressure : Pressure := readout X g.φ (s.u.p 1)

variable [Nonempty ι]

include g in
theorem mean_hessian (ht : t ∈ Icc 0 T) (hr : h * L^4 ≤ 1) (x : Vec3) :
    ‖fderiv ℝ (gradient (qMean s t)) x‖ ≤
      (Finset.Icc 1 s.N).card * p.budget * (h * L^4) := by
  have hw := p.q_level g.active ht (m := 1) (by unfold order; omega) hr
  unfold qMean
  rw [hess_sum (f := fun j => field X (s.u.q j) t) (fun j hj => (hw j hj).1)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => p.budget * (h * L^4)) ?_).trans ?_)
  · intro j hj
    have hu := (hw j hj).2 1 le_rfl x
    rw [norm_iteratedFDeriv_one, pow_one, mul_assoc] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_self_pow₀ s.d.bg.freq (by decide : 4 ≠ 0)) p.parent.pos.le) p.budget_nonneg)
  · simp [mul_assoc]

/- Above level one the pressure comes from the transverse solve.
The leading pressure bound is not needed for this estimate. -/
include g in
private theorem higher_plain {j : ℕ} (hj : j ∈ Finset.Icc 2 s.N) :
    unweightedSeminorm False L⁻¹ 1 (s.N+5) s.d.bg.pos (s.u.p j) ≤
      count (s.N+5) * K * p.budget * (h * amp L h j) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have hh := p.parent.pos
  have hk := zero_le_one.trans s.d.bg.size
  have hb := p.budget_nonneg
  have ha := amp_nonneg s.d.bg.freq hh j
  let d := fun i => hierarchyMixedDirection L⁻¹ 1 i 0
  change hierarchyFiniteWordNorm False (hierarchyMixedDirection L⁻¹ 1) (s.N+5)
    (fun r : Icc (0:ℝ) T => fun y => (1:ℝ) • (s.u.p j).val.val.val (r,y)) ≤ _
  rw [show count (s.N+5) * K * p.budget * (h * amp L h j) =
    count (s.N+5) * (K * (h * (p.budget * amp L h j))) by ring]
  simp only [one_smul, count]
  refine hierarchyFiniteWordNorm_sup_le (by positivity) ?_
  intro w hw r x
  have hs (q : SP T k) := HierarchySmoothProfile.contDiff_labelPhase_slice q.val.val r.property
  have he (q : SP T k) :
      phaseOperatorWord (hierarchyMixedDirection L⁻¹ 1) w (fun z => q.val.val.val (r,z)) x =
      iteratedFDeriv ℝ w.length (fun z => q.val.val.val (r,z)) x (fun i => d (w.get i)) :=
    phaseOperatorWord_constant_eq_iteratedFDeriv d (hs q) w x
  rw [he]
  rcases lt_or_ge (r : ℝ) τ with ht | ht
  · have ez : (fun z => (s.u.p j).val.val.val (r,z)) = (0 : Vec3 × ℝ → ℝ) :=
      funext fun z => ((s.support_and_tail (isClosed_iUnion_of_finite c.closed)
        p.active.seedV p.active.seedP).1 j).2.2 (x := (r,z))
          ⟨⟨r.property,mem_univ _⟩,.inl ht⟩
    rw [ez, iteratedFDeriv_zero]
    simp only [Pi.zero_apply, _root_.zero_apply,norm_zero]
    positivity
  have ht' : (r : ℝ) ∈ Icc τ T := ⟨ht,r.property.2⟩
  obtain ⟨i,hi⟩ := c.exists_exclusive x.1
  let hf := s.supported c p.active hj
  let q := (s.wave c hj hf i).output.p
  have hg : (fun z => (s.u.p j).val.val.val (r,z)) =ᶠ[𝓝 x]
      (fun z => q.val.val.val (r,z)) := by
    filter_upwards [(continuous_fst.tendsto x).eventually
      ((c.closed_others i).isOpen_compl.eventually_mem hi)] with y hy
    rw [(s.wave_sum c hj hf r.property y.1 y.2).2,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun u _ hu' => (s.wave_zero c hj hf
          (fun h => hy (mem_iUnion.mpr ⟨⟨u,Ne.symm hu'⟩,h⟩)) r.property y.2).2)]
  rw [(hg.iteratedFDeriv ℝ _).eq_of_nhds, ← he q]
  have hq := (p.uniform_level g.active (n := j)
    (Finset.mem_Icc.mpr ⟨by omega,hu⟩)).pressure hj i
  have hm : s.N+5 ≤ order s.N j := by unfold order; omega
  have hq' := (amplitudeSeminorm_mono_order False L⁻¹ 1 hm s.d.bg.pos p.active.start
    p.active.stop.le (p.β i) (p.cont i) (p.pos i) q).trans ((inv_mul_le_iff₀ hh).mp hq)
  exact (norm_mixedWord_le_amplitudeSeminorm False L⁻¹ 1 s.d.bg.pos p.active.start
    p.active.stop.le (p.β i) (p.cont i) (p.pos i) q hw ht' x).trans
      (mul_le_mul (p.peak i r ht') hq' (apply_nonneg _ _) hk)

theorem higher_hessian (ht : t ∈ Icc 0 T) (hr : h * L^4 ≤ 1)
    {j : ℕ} (hj : j ∈ Finset.Icc 2 s.N) (x : Vec3) :
    ‖fderiv ℝ (gradient (readout X g.φ (s.u.p j) t)) x‖ ≤
      graphCost (s.N+5) K D * (count (s.N+5) * K * p.budget) * (h * L^4) := by
  have hh := p.parent.pos
  have hL := s.d.bg.freq
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  have hw := g.higher_plain hj
  have hs : h * L ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_self_pow₀ hL (by decide : 4 ≠ 0)) hh.le).trans hr
  have hb := profile_graph_at s.d.bg (s.N+5) _ hw ht hh hs p.nonneg
    (g.smooth.comp (Stress.inverse_smooth s.d.bg ht)) x (fun i hi => g.bound t ht i hi.le x)
    2 (by omega)
  let q := readout X g.φ (s.u.p j) t
  change ‖fderiv ℝ ((InnerProductSpace.toDual ℝ Vec3).symm ∘ fderiv ℝ q) x‖ ≤ _
  rw [← norm_iteratedFDeriv_one, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
    norm_iteratedFDeriv_fderiv]
  refine hb.trans ?_
  have hA := amp_le hL hh hr (by decide : 1 ≤ 2) hl
  change amp L h j ≤ h^2 * L^4 at hA
  have hc := (graphCost_pos (s.N+5) s.d.bg.size p.nonneg).le
  have ht' := mul_nonneg (mul_nonneg (count_nonneg (s.N+5))
    (zero_le_one.trans s.d.bg.size)) p.budget_nonneg
  calc
    _ ≤ graphCost (s.N+5) K D * (count (s.N+5) * K * p.budget * (h * (h^2 * L^4))) *
        (h⁻¹)^2 := by gcongr
    _ = _ := by field_simp

theorem oscillatory_hessian (ht : t ∈ Icc 0 T)
    (hr : h * L^4 ≤ 1) (x : Vec3) :
    ‖fderiv ℝ (gradient (g.qOsc t)) x - fderiv ℝ (gradient (g.leadingPressure t)) x‖ ≤
      oscPressureCost s.N (s.N+4) K D p.budget * (h * L^4) := by
  let f (i : ℕ) := readout X g.φ (s.u.p i) t
  let B := graphCost (s.N+5) K D * (count (s.N+5) * K * p.budget) * (h * L^4)
  have hc (i : ℕ) : ContDiff ℝ ∞ (f i) := atTime (readout_smooth s.d.bg g.smooth _) ht
  have hn := s.depth
  change ‖fderiv ℝ (gradient (fun y => ∑ i ∈ Finset.Icc 1 s.N, f i y)) x -
    fderiv ℝ (gradient (f 1)) x‖ ≤ _
  rw [hess_sum (f := f) (fun i _ => hc i) x, Finset.Icc_eq_cons_Ioc (by omega : 1 ≤ s.N),
    Finset.sum_cons, add_sub_cancel_left]
  change ‖∑ i ∈ Finset.Icc 2 s.N, fderiv ℝ (gradient (f i)) x‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => B) (fun _ hi => g.higher_hessian ht hr hi x)).trans ?_)
  have hB : 0 ≤ B := (norm_nonneg _).trans
    (g.higher_hessian ht hr (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) x)
  rw [Finset.sum_const,nsmul_eq_mul]
  have sub : Finset.Icc 2 s.N ⊆ Finset.Icc 1 s.N := by
    intro i hi
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,hu⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub)) hB).trans_eq ?_
  unfold B oscPressureCost
  ring

/-- The same polynomial allowance as for the full gradient controls
the smaller Hessian remainder, without increasing the growth gate. -/
theorem hessian_remainder (ht : t ∈ Icc 0 T) (hr : h * L^4 ≤ 1)
    (hw : Allowance s.N K D p.budget A) (x : Vec3) :
    ‖fderiv ℝ (gradient (g.π t)) x - fderiv ℝ (gradient (g.leadingPressure t)) x‖ ≤
      A * (h * L^4) := by
  have co : ContDiff ℝ ∞ (g.qOsc t) :=
    ContDiff.sum (fun j _ => atTime (readout_smooth s.d.bg g.smooth (s.u.p j)) ht)
  have cm : ContDiff ℝ ∞ (qMean s t) :=
    (p.q_mean g.active ht (m := 1) (by unfold order; omega) hr).1
  rw [g.q_split ht, grad_add co cm, fderiv_add ((grad_smooth co).differentiable (by simp) x)
    ((grad_smooth cm).differentiable (by simp) x), add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add (g.oscillatory_hessian ht hr x)
    (g.mean_hessian ht hr x)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hw.pressure (mul_nonneg p.parent.pos.le (by positivity))

theorem hessian_upper {B C : ℝ} (ht : t ∈ Icc 0 T)
    (hr : h * L^4 ≤ 1) (hw : Allowance s.N K D p.budget A)
    (x w : Vec3)
    (hP : ⟪fderiv ℝ (gradient (g.P t)) x w, w⟫_ℝ ≤ B * ‖w‖^2)
    (h₁ : ⟪fderiv ℝ (gradient (g.leadingPressure t)) x w, w⟫_ℝ ≤ C * ‖w‖^2) :
    ⟪fderiv ℝ (gradient (g.q t)) x w, w⟫_ℝ ≤ (B + C + A * (h * L^4)) * ‖w‖^2 := by
  have cp := atTime g.regular ht
  have cq : ContDiff ℝ ∞ (g.π t) := atTime (readout_smooth s.d.bg g.smooth _) ht
  have he := StepTail.operator_upper (g.hessian_remainder ht hr hw x) w
  rw [_root_.sub_apply,inner_sub_left] at he
  change ⟪fderiv ℝ (gradient (g.P t + g.π t)) x w, w⟫_ℝ ≤ _
  rw [grad_add cp cq, fderiv_add ((grad_smooth cp).differentiable (by simp) x)
    ((grad_smooth cq).differentiable (by simp) x), _root_.add_apply, inner_add_left,
    add_mul, add_mul]
  linarith only [hP,h₁,he]

/-- Add the pressure error from the cutoff. The leading pressure
may include the mixed slow and fast derivatives of the first packet. -/
theorem hessian_cutoff_upper {B C M Λ : ℝ} {d r : ℕ}
    (ht : t ∈ Icc 0 T) (a : StepTail.Scale L Λ h d r)
    (hw : Allowance s.N K D p.budget A) (ha : 5*A ≤ L^(1/10:ℝ))
    (hm : 64 ≤ M) (hsmall : Λ^(-(1/3:ℝ)) ≤ M^(-100:ℝ))
    (hc : 12*C ≤ M^(49/100:ℝ)) (x w : Vec3)
    (hP : ⟪fderiv ℝ (gradient (g.P t)) x w, w⟫_ℝ ≤ B * ‖w‖^2)
    (h₁ : ⟪fderiv ℝ (gradient (g.leadingPressure t)) x w, w⟫_ℝ ≤
      (12*C*M^(-(299/100:ℝ)) + A*(h*L + h^2*L^2)) * ‖w‖^2)
    {W : Vec3 →L[ℝ] Vec3}
    (he : ‖W - fderiv ℝ (gradient (g.q t)) x‖ ≤ Λ^(-3*(r:ℝ))) :
    ⟪W w, w⟫_ℝ ≤ (B + M^(-2:ℝ)/2) * ‖w‖^2 := by
  have hh := a.hpos
  have hl := a.one_le
  have hA := hw.nonneg
  have hu := g.hessian_upper ht (a.ratio.trans (by norm_num)) hw x w hP h₁
  have h2 : h^2 ≤ h := by simpa using pow_le_pow_of_le_one hh.le a.h_le (show 1 ≤ 2 by decide)
  have h18 : h*L ≤ h*L^8 := mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) hh.le
  have h28 : h^2*L^2 ≤ h*L^8 :=
    mul_le_mul h2 (pow_le_pow_right₀ hl (by decide)) (by positivity) hh.le
  have h48 : h*L^4 ≤ h*L^8 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) hh.le
  have he' := StepTail.operator_upper he w
  rw [_root_.sub_apply,inner_sub_left] at he'
  have hb : A*(h*L + h^2*L^2) + A*(h*L^4) ≤ 5*A*(h*L^8) := by
    linarith only [mul_le_mul_of_nonneg_left h18 hA, mul_le_mul_of_nonneg_left h28 hA,
      mul_le_mul_of_nonneg_left h48 hA, show 0 ≤ A*(h*L^8) by positivity]
  linarith only [hu, he', mul_le_mul_of_nonneg_right hb (sq_nonneg ‖w‖),
    mul_le_mul_of_nonneg_right (a.pressure_budget hm hsmall hc ha) (sq_nonneg ‖w‖)]

end Graph
end
end FractalPaper.Branch.Series.Scheme
