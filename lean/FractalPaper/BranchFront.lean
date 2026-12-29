import FractalPaper.BranchAllowance

/-! The leading gradient on the actual finite packet graph, before and
after the Fourier truncation. No new constant is needed in the F2 gate. -/

open Set Filter TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 450000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U R : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {ι : Type*} [Fintype ι] {τ h D : ℝ} {n : ℕ}

private theorem readout_sub (φ : Vec3 → ℝ) (X : ℝ → Velocity)
    (f g : VP T k) (t : ℝ) :
    readout X φ f t - readout X φ g t =
      fun x => Stress.phys X (f-g) t x ((φ ∘ X t 0) x) := rfl

namespace Series

/-- Order one is exactly the prescribed seed. Order N+1 contains the
completion of order N, which must be retained in the sum. -/
theorem remove_seed (s : Series T L K H U X k) :
    s.u.velocity s.N - s.seed.V = ∑ j ∈ Finset.Icc 2 (s.N+1), s.u.Z j := by
  have hn := s.depth
  have hz := s.zero (i := s.N+1) (.inr (by omega))
  have h₀ := (s.zero (i := 0) (.inl rfl)).2.1
  have h₁ : s.u.Z 1 = s.seed.V := by
    change s.u.V 1 + s.u.C 0 + s.u.B 1 = _
    rw [s.leading.1,h₀,s.leading.2.2.1,add_zero,add_zero]
  have hlast : s.u.Z (s.N+1) = s.u.C s.N := by
    rw [HierarchyProfiles.Z,HierarchyProfiles.Y,hz.1,hz.2.2.1,Nat.add_sub_cancel,zero_add,add_zero]
  rw [HierarchyProfiles.velocity_eq_sum_Z_add_completion _ (by omega) h₀,
    ← hlast, ← Finset.sum_Icc_succ_top (by omega : 1 ≤ s.N+1),
    Finset.Icc_eq_cons_Ioc (by omega : 1 ≤ s.N+1), Finset.sum_cons, h₁, add_sub_cancel_left]
  rfl

namespace Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)
open StepTail
variable {t Λ A M : ℝ} {d r m : ℕ} {ψ : Vec3 → ℝ}

theorem after_seed [Nonempty ι] (b : p.Seed)
    (hm : m+1 ≤ order s.N s.N) (hr : h*L^4 ≤ 1) :
    s.plain m (s.u.velocity s.N - s.seed.V) ≤ velCost s.N m K D p.budget * (h^2 * L^4) := by
  let P := s.plain m
  have hs : P (∑ j ∈ Finset.Icc 2 (s.N+1), s.u.Z j) ≤
      ∑ j ∈ Finset.Icc 2 (s.N+1), P (s.u.Z j) := by
    let := P.toAddGroupSeminorm.toSeminormedAddCommGroup
    exact norm_sum_le (Finset.Icc 2 (s.N+1)) s.u.Z
  have sub : Finset.Icc 2 (s.N+1) ⊆ Finset.Icc 1 (s.N+1) :=
    Finset.Icc_subset_Icc (by decide) le_rfl
  have ht := add_nonneg (add_nonneg p.budget_nonneg p.budget_nonneg)
    (last_nonneg (D := D) m s.d.bg.size p.budget_nonneg)
  have hc : 0 ≤ total m K D p.budget := ht
  rw [s.remove_seed]
  refine hs.trans ((Finset.sum_le_sum (g := fun _ => total m K D p.budget * (h^2*L^4))
    ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans_eq ?_))
  · intro j hj
    have hu := (p.extended b hm (sub hj)).2.2.2
    exact hu.trans (mul_le_mul_of_nonneg_left (amp_le s.d.bg.freq p.parent.pos hr
      (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1) hc)
  · simp [velCost,mul_assoc]

namespace Graph
variable {p} (g : p.Graph)

def seedField := readout X g.φ s.seed.V

theorem smooth_seed : Regular T g.seedField := readout_smooth s.d.bg g.smooth s.seed.V

theorem seed_eq_zero (ht : t ∈ I(T)) {x : Vec3} (hx : X t 0 x ∉ ⋃ i, c.S i) :
    g.seedField t x = 0 :=
  p.active.seedV (x := (t,X t 0 x,g.φ (X t 0 x))) ⟨⟨ht,mem_univ _⟩,.inr hx⟩

theorem seed_gradient_zero (ht : t ∈ I(T)) {x : Vec3} (hx : X t 0 x ∉ ⋃ i, c.S i) :
    fderiv ℝ (g.seedField t) x = 0 := by
  have hc := isClosed_iUnion_of_finite c.closed
  have he : g.seedField t =ᶠ[𝓝 x] fun _ => (0 : Vec3) := by
    filter_upwards [((Stress.inverse_smooth s.d.bg ht).continuous.tendsto x).eventually
      (hc.isOpen_compl.eventually_mem hx)] with y hy
    exact g.seed_eq_zero ht hy
  rw [he.fderiv_eq, fderiv_const_apply]

variable [Nonempty ι]

/-- The extra factor hL⁴ after subtracting the first wave holds for all
spatial orders through N+5. -/
theorem front_jet (ht : t ∈ I(T)) (hr : h*L^4 ≤ 1) :
    Weighted (s.N+5) h⁻¹
      (graphCost (s.N+5) K D * velCost s.N (s.N+5) K D p.budget * (h^2*L^4))
      (g.V t - U t - g.seedField t) := by
  have hh := p.parent.pos
  have hs : h*L ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ s.d.bg.freq (by decide : 4 ≠ 0)) hh.le).trans hr
  rw [V, Pi.add_apply, add_sub_cancel_left, seedField, readout_sub, mul_assoc]
  exact physical_graph s.d.bg (s.N+5) (s.u.velocity s.N - s.seed.V)
    (p.after_seed g.active (by unfold order; omega) hr)
    ht hh hs (g.smooth.comp (Stress.inverse_smooth s.d.bg ht)) (g.bound t ht)

/-- The spatial truncation alone needs no quantitative assumption about
time derivatives or the pressure. -/
theorem front_cut (v : Stage T Λ ψ g.V R) (a : Scale L Λ h d r)
    (σ : Symbol ψ) (ht : t ∈ I(T)) (w : Allowance s.N K D p.budget A) :
    Weighted 3 h⁻¹ ((1 + tailCost σ (s.N+4)) * A * (h^2*L^4))
      (v.velocity t - U t - g.seedField t) := by
  have hh := a.hpos
  have hl := a.one_le
  have hi := inv_nonneg.mpr hh.le
  have hn := s.depth
  have ha := w.nonneg
  have hw := tailCost_nonneg σ (s.N+4)
  have hr : h*L^4 ≤ 1 := a.ratio.trans (by norm_num)
  have hv := (g.velocity_jet ht hr).mono hi (mul_le_mul_of_nonneg_right w.velocity hh.le)
  have hd := increment_tail (j := 3) (N := s.N) (M := s.N+4) v a σ s.d.bg.pos
    s.d.bg.smooth s.d.bg.periodic (band s.d) g.regularV g.periodicV 0 ht rfl
    (A := A*h) (by rw [slabTimeJet_zero,slabTimeJet_zero]; exact hv)
  rw [slabTimeJet_zero,slabTimeJet_zero] at hd
  have hf := ((g.front_jet ht hr).lower_order (by omega : 3 ≤ s.N+5)).mono hi
    (mul_le_mul_of_nonneg_right w.velocity (by positivity))
  have cv := atTime g.regularV ht
  have cs := atTime g.smooth_seed ht
  have cu := atTime s.d.bg.smooth ht
  have cw := atTime (u := v.velocity) v.smooth_velocity ht
  rw [show v.velocity t - U t - g.seedField t =
    g.V t - U t - g.seedField t - (g.V t - v.velocity t) by abel]
  refine (hf.sub hd ((cv.sub cu).sub cs) (cv.sub cw)).mono hi ?_
  have hpow : h^(s.N+1) ≤ h^2*L^4 :=
    (pow_le_pow_of_le_one hh.le a.h_le (by omega : 2 ≤ s.N+1)).trans
      (le_mul_of_one_le_right (sq_nonneg h) (one_le_pow₀ hl))
  have hb := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg hw ha)
  rw [pow_succ] at hb
  linarith only [hb]

theorem front_gradient (v : Stage T Λ ψ g.V R) (a : Scale L Λ h d r)
    (σ : Symbol ψ) (ht : t ∈ I(T)) (w : Allowance s.N K D p.budget A) (x : Vec3) :
    ‖fderiv ℝ (v.velocity t - U t) x - fderiv ℝ (g.seedField t) x‖ ≤
      (1 + tailCost σ (s.N+4)) * A * (h*L^4) := by
  have cv : ContDiff ℝ ∞ (v.velocity t - U t) :=
    (atTime (u := v.velocity) v.smooth_velocity ht).sub (atTime s.d.bg.smooth ht)
  have he := g.front_cut v a σ ht w 1 (by decide) x
  rw [norm_iteratedFDeriv_one, fderiv_sub (cv.differentiable (by simp) x)
    ((atTime g.smooth_seed ht).differentiable (by simp) x),pow_one] at he
  have hh := a.hpos
  exact he.trans_eq (by field_simp)

/-- The gate for the Leray defect also pays for one slow derivative
of the seed and the entire differentiated velocity remainder. -/
theorem front_cost_le (σ : Symbol ψ) (N : ℕ) (ha : 0 ≤ A) :
    (1 + tailCost σ (N+4)) * A + A ≤ finalCost σ N (4*cutoffCost N A) := by
  let B := cutoffCost N A
  have hb : A ≤ B := cutoff_ge N ha
  have hb' := ha.trans hb
  have ht := tailCost_nonneg σ (N+4)
  have ht' := tailCost_nonneg σ (N+3)
  have hc : 0 ≤ StepTail.cost σ N (4*B) := by unfold StepTail.cost; positivity
  have hl := lerayCost_nonneg
  apply le_trans (b := StepTail.cost σ N (4*B))
  · unfold StepTail.cost
    linarith only [ha,hb,mul_le_mul_of_nonneg_left hb ht,
      mul_nonneg ht hb',mul_nonneg ht' hb']
  · refine le_trans (b := defectCost (StepTail.cost σ N (4*B))) ?_ ?_
    · unfold defectCost
      linarith only [hc,sq_nonneg (StepTail.cost σ N (4*B))]
    · exact le_mul_of_one_le_left (by unfold defectCost; positivity) (by linarith)

/-- A bound only on the active seed suffices. Outside the transported
packets the seed derivative is zero. At an active point the leading
coefficient 6M does not incur any multiplier or packet-count factor. -/
theorem gradient_branch (v : Stage T Λ ψ g.V R) (a : Scale L Λ h d r)
    (σ : Symbol ψ) (ht : t ∈ I(T)) (w : Allowance s.N K D p.budget A)
    (hc : finalCost σ s.N (4*cutoffCost s.N A) ≤ L^(1/10:ℝ)) (hm : 0 ≤ M)
    (x : Vec3) (hs : X t 0 x ∈ ⋃ i, c.S i →
      ‖fderiv ℝ (g.seedField t) x‖ ≤ 6*M + A*(h*L^4)) :
    ‖fderiv ℝ (v.velocity t - U t) x‖ ≤
      6*M*(∑ i, (c.S i).indicator (fun _ => (1:ℝ)) (X t 0 x)) + Λ^(-(1/3:ℝ)) := by
  have ha := w.nonneg
  have hh := a.hpos
  have hl := a.one_le
  have he := g.front_gradient v a σ ht w x
  have hb := a.small ((front_cost_le σ s.N ha).trans hc) (by decide : 4 ≤ 8)
  have hu := (norm_le_norm_sub_add (fderiv ℝ (v.velocity t - U t) x)
    (fderiv ℝ (g.seedField t) x)).trans (add_le_add he le_rfl)
  let J (i : ι) := (c.S i).indicator (fun _ => (1:ℝ)) (X t 0 x)
  have hj (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ J i :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases hx : X t 0 x ∈ ⋃ i, c.S i
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have h₁ : 1 ≤ ∑ j, J j := (Set.indicator_of_mem hi (fun _ => (1:ℝ))).symm.le.trans
      (Finset.single_le_sum hj (Finset.mem_univ i))
    have h₂ := le_mul_of_one_le_right (show 0 ≤ 6*M by positivity) h₁
    change _ ≤ 6*M*(∑ i, J i) + _
    linarith only [hu, hb, hs hx, h₂]
  · rw [g.seed_gradient_zero ht hx,norm_zero,add_zero] at hu
    have h₁ := Finset.sum_nonneg hj
    change _ ≤ 6*M*(∑ i, J i) + _
    linarith only [hu,hb,show 0 ≤ A*(h*L^4) by positivity,show 0 ≤ 6*M*(∑ i, J i) by positivity]

/-- Direct use with the joint polynomial gate of the cutoff theorem. -/
theorem gradient_joint (v : Stage T Λ ψ g.V R) (a : Scale L Λ h d r)
    (σ : Symbol ψ) (ht : t ∈ I(T))
    (hc : joint ψ σ (fun _ => D) s.N K ≤ L^(1/10:ℝ)) (hm : 0 ≤ M)
    (x : Vec3) (hs : X t 0 x ∈ ⋃ i, c.S i →
      ‖fderiv ℝ (g.seedField t) x‖ ≤ 6*M + allowance s.N K D p.budget*(h*L^4)) :
    ‖fderiv ℝ (v.velocity t - U t) x‖ ≤
      6*M*(∑ i, (c.S i).indicator (fun _ => (1:ℝ)) (X t 0 x)) + Λ^(-(1/3:ℝ)) := by
  have w := allowance_ok s.N K D p.budget
  apply g.gradient_branch v a σ ht w _ hm x hs
  let B := cutoffCost s.N (allowance s.N K D p.budget)
  have hB : 0 ≤ B := w.nonneg.trans (cutoff_ge _ w.nonneg)
  change p.budget + 5*B + finalCost σ s.N (4*B) ≤ _ at hc
  exact (le_add_of_nonneg_left (add_nonneg p.budget_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hB))).trans hc

end Graph
end Scheme
end Series
end
end FractalPaper.Branch
