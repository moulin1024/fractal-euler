import FractalPaper.BranchNonlinear
import FractalPaper.TransverseRelay

/-! Locality of the relay including the derivatives at packet boundaries.
The potential is formed on every phase circle. Its derivative in label space
is local because the other packets form a closed set. -/

open Set Filter TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Branch
noncomputable section

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {ι : Type*} [Fintype ι] {τ h : ℝ} {j : ℕ}

namespace Cover
variable {c : Cover ι} {i : ι} (d : Frame T L K H U X k)

theorem Piece.completion {v w : VP T k} (p : c.Piece i v w)
    (hv : d.op.average v = 0) (hw : d.op.average w = 0) :
    c.Piece i (d.solvers.complete v) (d.solvers.complete w) := by
  have he (f : VP T k) (hf : d.op.average f = 0) :
      (d.solvers.complete f).val.val = HierarchySmoothProfile.profileCompletion d.bg.pos
        d.G.val.val d.κ.val.val d.osc.covector_ne_zero f.val.val :=
    complete_val_val_of_phaseMean_zero d.bg.pos d.G d.κ d.osc.covector_independent
      d.osc.covector_ne_zero f hf
  constructor
  · rw [mem_inactiveSubmodule, he w hw]
    exact HierarchySmoothProfile.profileCompletion_eq_zero_on_inactive d.bg.pos (c.closed i)
      d.G.val.val d.κ.val.val w.val.val d.osc.covector_ne_zero p.1
  · rintro ⟨t,a,θ⟩ hx
    have ht : t ∈ I(T) := hx.1.1
    have ha : a ∉ c.others i := hx.2.resolve_left (not_lt.mpr ht.1)
    let Q (f : VP T k) := HierarchySmoothProfile.profileWavePotential d.bg.pos
      d.κ.val.val d.osc.covector_ne_zero f.val.val
    have hq : (fun b => (Q v).val (t,b,θ)) =ᶠ[𝓝 a] (fun b => (Q w).val (t,b,θ)) := by
      filter_upwards [(c.closed_others i).isOpen_compl.mem_nhds ha] with b hb
      have hh : (fun z => v.val.val.val (t,b,z)) = (fun z => w.val.val.val (t,b,z)) := by
        funext z
        exact sub_eq_zero.mp ((mem_inactiveSubmodule.mp p.2) (x := (t,b,z))
          ⟨⟨ht,mem_univ _⟩,.inr hb⟩)
      unfold Q
      rw [HierarchySmoothProfile.profileWavePotential_apply _ _ _ _ ht,
          HierarchySmoothProfile.profileWavePotential_apply _ _ _ _ ht,hh]
    change (d.solvers.complete v).val.val.val (t,a,θ) -
      (d.solvers.complete w).val.val.val (t,a,θ) = 0
    rw [he v hv,he w hw,HierarchySmoothProfile.profileCompletion,
      HierarchySmoothProfile.profileCompletion,HierarchySmoothProfile.profileSlowCurl_apply _ _ _ ht,
      HierarchySmoothProfile.profileSlowCurl_apply _ _ _ ht,hq.fderiv_eq,sub_self]

theorem Piece.material {v w : VP T k} (p : c.Piece i v w) :
    c.Piece i (d.op.material v) (d.op.material w) :=
  p.map _ (fun _ hc _ hu => (inactiveLaws d.bg.pos hc d.G d.M d.κ d.independent).material hu)

theorem gradient_piece {p q : SP T k}
    (h : q ∈ inactiveSubmodule T k ℝ 0 (c.S i))
    (h' : p - q ∈ inactiveSubmodule T k ℝ 0 (c.others i)) :
    c.Piece i (d.op.labelGrad p) (d.op.labelGrad q) := by
  refine ⟨(inactiveLaws d.bg.pos (c.closed i) d.G d.M d.κ d.independent).labelGrad h,?_⟩
  rw [← map_sub]
  exact (inactiveLaws d.bg.pos (c.closed_others i) d.G d.M d.κ d.independent).labelGrad h'

end Cover

namespace Series
variable (s : Series T L K H U X k) (c : Cover ι)
  (a : s.Active c τ) (hj : j ∈ Finset.Icc 2 s.N) (i : ι)

theorem wave_piece :
    c.Piece i (s.u.V j) (s.wave c hj (s.supported c a hj) i).output.V := by
  let hf := s.supported c a hj
  constructor
  · rintro ⟨t,x,θ⟩ hx
    exact (s.wave_zero c hj hf (hx.2.resolve_left (not_lt.mpr hx.1.1.1)) hx.1.1 θ).1
  · rintro ⟨t,x,θ⟩ hx
    have hn : x ∉ c.others i := hx.2.resolve_left (not_lt.mpr hx.1.1.1)
    change (s.u.V j).val.val.val (t,x,θ) - (s.wave c hj hf i).output.V.val.val.val (t,x,θ) = 0
    rw [(s.wave_sum c hj hf hx.1.1 x θ).1,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun b _ hb => (s.wave_zero c hj hf (fun h => hn
           (mem_iUnion.mpr ⟨⟨b,Ne.symm hb⟩,h⟩)) hx.1.1 θ).1), sub_self]

theorem completion_piece :
    c.Piece i (s.u.C j) (s.d.solvers.complete (s.wave c hj (s.supported c a hj) i).output.V) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  rw [s.completion (Finset.mem_Icc.mpr ⟨by omega,hu⟩)]
  exact (s.wave_piece c a hj i).completion s.d (s.phase j).2.1
    (s.wave c hj (s.supported c a hj) i).output.average_V

theorem relay_piece :
    c.Piece i (s.relay (j+1))
      (s.d.op.material (s.d.solvers.complete (s.wave c hj (s.supported c a hj) i).output.V) +
        s.d.op.labelGrad (s.wave c hj (s.supported c a hj) i).output.p) := by
  let hf := s.supported c a hj
  refine ((s.completion_piece c a hj i).material s.d).add (Cover.gradient_piece s.d ?_ ?_)
  · rintro ⟨t,x,θ⟩ hx
    exact (s.wave_zero c hj hf (hx.2.resolve_left (not_lt.mpr hx.1.1.1)) hx.1.1 θ).2
  · rintro ⟨t,x,θ⟩ hx
    have hn : x ∉ c.others i := hx.2.resolve_left (not_lt.mpr hx.1.1.1)
    change (s.u.p j).val.val.val (t,x,θ) - (s.wave c hj hf i).output.p.val.val.val (t,x,θ) = 0
    rw [(s.wave_sum c hj hf hx.1.1 x θ).2,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun b _ hb => (s.wave_zero c hj hf (fun h => hn
           (mem_iUnion.mpr ⟨⟨b,Ne.symm hb⟩,h⟩)) hx.1.1 θ).2), sub_self]

theorem wave_relay_bound (hh : 0 < h) (n : ℕ)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Icc τ T)) (hpos : ∀ t ∈ Icc τ T, 0 < β t)
    {B : ℝ} (hCoeff : WaveRelayCoefficientBudget L⁻¹ 1 n B
      (fun (t : Icc τ T) x => s.d.G.val.val.val (t,x,0))
      (fun (t : Icc τ T) x => s.d.M.val.val.val (t,x,0))
      (fun (t : Icc τ T) x => h • s.d.κ.val.val.val (t,x,0))) :
    let W := fun r => amplitudeSeminorm (k := k) (E := Vec3) False L⁻¹ 1 r
      s.d.bg.pos a.start a.stop.le β hβ hpos
    let o := (s.wave c hj (s.supported c a hj) i).output
    W n (s.d.op.material (s.d.solvers.complete o.V) + s.d.op.labelGrad o.p) ≤
      waveRelayOrderConstant n * B^2 * h * (W (n+1) o.V + W (n+1) (s.piece c (s.supported c a hj) i)) := by
  let hf := s.supported c a hj
  let w := s.wave c hj hf i
  exact Transverse.linear_relay s.d w.output.V (s.piece c hf i) w.output.p
    w.output.average_V (c.split_centered i s.d _ hf (s.centered_transverse hj))
    (fun t ht x θ => by
      have hk : s.d.κ.val.val.val (t,x,θ) = s.d.κ.val.val.val (t,x,0) :=
        s.d.osc.covector_independent (t,x,0) ⟨ht,mem_univ _⟩ θ
      rw [← hk]
      exact w.transverse t ht x θ)
    w.pressure_mean w.momentum hh n a.start a.stop.le β hβ hpos hCoeff

end Series

namespace Cover
variable (c : Cover ι) (i : ι)
def SupportedP (f : SP T k) := ∀ t ∈ I(T), ∀ a θ, a ∉ ⋃ i, c.S i → f.val.val.val (t,a,θ) = 0

def pressurePart (f : SP T k) (x : HierarchyProfilePoint) :=
  (c.S i).indicator (fun a => f.val.val.val (x.1,a,x.2.2)) x.2.1

omit [Fintype ι] in
theorem on_pressure {a : Vec3} (ha : a ∈ c.S i) (f : SP T k) (t θ : ℝ) :
    c.pressurePart i f (t,a,θ) = f.val.val.val (t,a,θ) :=
  indicator_of_mem ha _

omit [Fintype ι] in
theorem off_pressure {a : Vec3} (ha : a ∉ c.S i) (f : SP T k) (t θ : ℝ) :
    c.pressurePart i f (t,a,θ) = 0 := indicator_of_notMem ha _

theorem pressure_local_eq (f : SP T k) (hf : c.SupportedP f) (x : HierarchyProfilePoint) :
    (c.pressurePart i f =ᶠ[𝓝 x] f.val.val.val) ∨ (c.pressurePart i f =ᶠ[𝓝 x] 0) := by
  have hc : Continuous (fun y : HierarchyProfilePoint => y.2.1) :=
    continuous_fst.comp continuous_snd
  by_cases hx : x.2.1 ∈ c.S i
  · left
    let B := ⋃ j : {j // i ≠ j}, c.S j
    have hB : IsClosed B := isClosed_iUnion_of_finite fun j => c.closed j
    have hnx : x.2.1 ∉ B := by
      intro hm
      obtain ⟨j,hj⟩ := mem_iUnion.mp hm
      exact Set.disjoint_left.mp (c.disjoint j.property) hx hj
    filter_upwards [hc.continuousAt (hB.isOpen_compl.mem_nhds hnx)] with y hy
    by_cases h : y.2.1 ∈ c.S i
    · exact c.on_pressure i h f _ _
    rw [show c.pressurePart i f y = 0 from c.off_pressure i h f _ _]
    symm
    by_cases hm : y ∈ hierarchyProfileSlab T
    · apply hf y.1 hm.1
      intro mem
      obtain ⟨j,hj⟩ := mem_iUnion.mp mem
      by_cases he : i = j
      · exact h (he.symm ▸ hj)
      exact hy (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
    exact HierarchySmoothProfile.eq_zero_outside f.val.val hm
  · right
    filter_upwards [hc.continuousAt ((c.closed i).isOpen_compl.mem_nhds hx)] with y hy
    exact c.off_pressure i hy f _ _

def splitP (f : SP T k) (hf : c.SupportedP f) : SP T k := by
  refine ⟨⟨⟨c.pressurePart i f, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    rcases c.pressure_local_eq i f hf x with h|h
    · exact (HierarchySmoothProfile.smooth f.val.val x hx).congr_of_eventuallyEq
        (h.filter_mono nhdsWithin_le_nhds) h.eq_of_nhds
    · exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (h.filter_mono nhdsWithin_le_nhds) h.eq_of_nhds
  · intro x hx
    by_cases h : x.2.1 ∈ c.S i
    · exact (c.on_pressure i h f _ _).trans (HierarchySmoothProfile.eq_zero_outside f.val.val hx)
    exact c.off_pressure i h f _ _
  · intro x
    have e : (x + hierarchyPhasePeriod).2.1 = x.2.1 := by simp [hierarchyPhasePeriod]
    by_cases h : x.2.1 ∈ c.S i
    · exact (c.on_pressure i (a := (x + hierarchyPhasePeriod).2.1) (by rw [e]; exact h) f _ _).trans
        ((f.val.property x).trans (c.on_pressure i h f _ _).symm)
    exact (c.off_pressure i (a := (x + hierarchyPhasePeriod).2.1) (by rw [e]; exact h) f _ _).trans (c.off_pressure i h f _ _).symm
  · intro n x
    have e : (x + hierarchyLatticeShift k n).2.1 ∈ c.S i ↔ x.2.1 ∈ c.S i :=
      c.lattice i x.2.1 n
    by_cases h : x.2.1 ∈ c.S i
    · exact (c.on_pressure i (e.mpr h) f _ _).trans
        ((twistedPeriodic f n x).trans (c.on_pressure i h f _ _).symm)
    exact (c.off_pressure i (mt e.mp h) f _ _).trans (c.off_pressure i h f _ _).symm

end Cover

namespace Series
variable (s : Series T L K H U X k) (c : Cover ι)
  (a : s.Active c τ) (i : ι)

omit [Fintype ι] in
include a in
theorem supported_leading : c.Supported s.seed.V :=
  fun t ht x θ hx => a.seedV (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inr hx⟩

omit [Fintype ι] in
include a in
theorem supported_pressure : c.SupportedP s.seed.p :=
  fun t ht x θ hx => a.seedP (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inr hx⟩

def leadV := c.split i s.seed.V (s.supported_leading c a)
def leadP := c.splitP i s.seed.p (s.supported_pressure c a)

theorem leading_piece : c.Piece i (s.u.V 1) (s.leadV c a i) := by
  rw [s.leading.1]
  exact c.part_piece i _ _

theorem leading_centered : s.d.op.average (s.leadV c a i) = 0 :=
  c.split_centered i s.d _ _ s.seed.average_V

theorem leading_completion_piece :
    c.Piece i (s.u.C 1) (s.d.solvers.complete (s.leadV c a i)) := by
  rw [s.completion (Finset.mem_Icc.mpr ⟨le_rfl, le_trans (by decide : 1 ≤ 2) s.depth⟩)]
  exact (s.leading_piece c a i).completion s.d (s.phase 1).2.1 (s.leading_centered c a i)

theorem leading_relay_piece :
    c.Piece i (s.relay 2)
      (s.d.op.material (s.d.solvers.complete (s.leadV c a i)) + s.d.op.labelGrad (s.leadP c a i)) := by
  refine ((s.leading_completion_piece c a i).material s.d).add (Cover.gradient_piece s.d ?_ ?_)
  · rintro ⟨t,x,θ⟩ hx
    exact c.off_pressure i (hx.2.resolve_left (not_lt.mpr hx.1.1.1)) _ t θ
  · rintro ⟨t,x,θ⟩ hx
    have hn : x ∉ c.others i := hx.2.resolve_left (not_lt.mpr hx.1.1.1)
    change (s.u.p 1).val.val.val (t,x,θ) - c.pressurePart i s.seed.p (t,x,θ) = 0
    rw [s.leading.2.1]
    by_cases h : x ∈ c.S i
    · rw [c.on_pressure i h,sub_self]
    have hu : x ∉ ⋃ j, c.S j := by
      intro hx'
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx'
      by_cases he : i = b
      · exact h (he.symm ▸ hb)
      exact hn (mem_iUnion.mpr ⟨⟨b,he⟩,hb⟩)
    rw [c.off_pressure i h,s.supported_pressure c a t hx.1.1 x θ hu,sub_zero]

theorem phase_gradient_centered (d : Frame T L K H U X k) (p : SP T k) :
    d.op.average (d.op.phaseGrad p) = 0 := by
  apply HierarchyTwistedProfile.ext
  rintro ⟨t,x,θ⟩ hx
  have ht : t ∈ I(T) := hx.1
  let G := d.op.phaseGrad p
  let b := d.κ.val.val.val (t,x,0)
  let f (z : ℝ) := p.val.val.val (t,x,z) • b
  have hd (z : ℝ) : HasDerivAt f (G.val.val.val (t,x,z)) z := by
    have hz : (t,x,z) ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
    have hF := ((HierarchySmoothProfile.smooth p.val.val).differentiableOn
      (by simp) _ hz).hasFDerivWithinAt
    have hline : HasDerivAt (fun r : ℝ => (t,x,r)) hierarchyPhasePeriod z :=
      (hasDerivAt_const (c := t) z).prodMk ((hasDerivAt_const (c := x) z).prodMk (hasDerivAt_id z))
    change HasDerivAt f ((HierarchySmoothProfile.phaseGradient d.bg.pos d.κ.val.val p.val.val).val
      (t,x,z)) z
    rw [HierarchySmoothProfile.phaseGradient_apply _ _ _ hz,
      d.osc.covector_independent (t,x,0) ⟨ht,mem_univ _⟩ z]
    have ha (r : ℝ) : (t,x,r) ∈ hierarchyProfileSlab T := ⟨ht,mem_univ _⟩
    exact (hF.comp_hasDerivAt z hline (Eventually.of_forall ha)).smul_const b
  change ((twistedHierarchyOperators d.bg.pos d.G d.M d.κ).average G).val.val.val (t,x,θ) = 0
  rw [average_apply_phaseMean _ _ _ _ _ ht]
  apply phaseMean_deriv hd (Transverse.phaseContinuous G ht x)
  intro z
  exact congrArg (fun r : ℝ => r • b) (HierarchyPeriodicProfile.phasePeriodic p.val t x z)

def leadF := s.d.op.material (s.leadV c a i) + s.d.op.phaseGrad (s.leadP c a i)

theorem leading_force_centered :
    s.d.op.average (s.leadF c a i) = 0 := by
  rw [leadF,map_add,phase_gradient_centered,add_zero]
  exact average_material_centered s.d.bg.pos s.d.G s.d.M s.d.κ _
    (Transverse.strain_independent s.d.osc) (s.leading_centered c a i)

theorem leading_relay_bound
    (ht : ∀ t ∈ I(T), ∀ x θ, ⟪s.d.κ.val.val.val (t,x,0),s.seed.V.val.val.val (t,x,θ)⟫_ℝ = 0)
    (hp : ∀ t ∈ I(T), ∀ x, phaseMean (fun θ => s.seed.p.val.val.val (t,x,θ)) = 0)
    (hh : 0 < h) (n : ℕ)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Icc τ T)) (hpos : ∀ t ∈ Icc τ T, 0 < β t)
    {B : ℝ} (hCoeff : WaveRelayCoefficientBudget L⁻¹ 1 n B
      (fun (t : Icc τ T) x => s.d.G.val.val.val (t,x,0))
      (fun (t : Icc τ T) x => s.d.M.val.val.val (t,x,0))
      (fun (t : Icc τ T) x => h • s.d.κ.val.val.val (t,x,0))) :
    let W := fun r => amplitudeSeminorm (k := k) (E := Vec3) False L⁻¹ 1 r
      s.d.bg.pos a.start a.stop.le β hβ hpos
    W n (s.d.op.material (s.d.solvers.complete (s.leadV c a i)) +
      s.d.op.labelGrad (s.leadP c a i)) ≤
      waveRelayOrderConstant n * B^2 * h * (W (n+1) (s.leadV c a i) + W (n+1) (s.leadF c a i)) := by
  refine Transverse.linear_relay s.d _ _ _ (s.leading_centered c a i)
    (s.leading_force_centered c a i) ?_ ?_ rfl hh n a.start a.stop.le β hβ hpos hCoeff
  · intro t hu x θ
    change ⟪_, c.part i s.seed.V (t,x,θ)⟫_ℝ = 0
    by_cases h : x ∈ c.S i
    · rw [c.on_label i h,ht t hu]
    rw [c.off_label i h,inner_zero_right]
  · intro t hu x
    change phaseMean (fun θ => c.pressurePart i s.seed.p (t,x,θ)) = 0
    by_cases h : x ∈ c.S i
    · rw [funext (c.on_pressure i h s.seed.p t)]
      exact hp t hu x
    rw [funext (c.off_pressure i h s.seed.p t)]
    simp [phaseMean]

end Series
end
end FractalPaper.Branch
