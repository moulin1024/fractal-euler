import FractalPaper.BranchEstimates
import FractalPaper.BranchGraph
import FractalPaper.BranchDivergence
import FractalPaper.BranchTail
import FractalPaper.BranchGrowth

/-!
# Oscillatory pressure on a phase graph

The extra h in the transverse pressure norm pays for one spatial
derivative after readout. At a fixed label only one packet profile
is needed for the entire derivative germ. The cost counts levels
and mixed words, independently of the size of the cover.
-/

open Filter Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff Topology

namespace FractalPaper.Branch.Series.Scheme
noncomputable section

open Endpoint

set_option maxHeartbeats 900000

variable {T L K H τ h D t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {ι : Type*} [Fintype ι] {s : Series T L K H U X k} {c : Cover ι}
  {m j : ℕ} {φ : Vec3 → ℝ}
variable (p : s.Scheme c τ h D)

/-- The only additional datum beyond the selected seed velocity and
activation bounds is the pressure bound at the leading order. -/
def SeedPressure : Prop :=
  ∀ i, h⁻¹ * p.P i (order s.N 1) (s.leadP c p.active i) ≤ D * h

def oscPressureCost (N m : ℕ) (K D B : ℝ) : ℝ :=
  graphCost (m+1) K D * ((Finset.Icc 1 N).card * (count (m+1) * K * B))

theorem oscPressureCost_growth (N m : ℕ) {d f : ℝ → ℝ} (hd : PolyGrowth d)
    (hf : PolyGrowth f) : PolyGrowth (fun K => oscPressureCost N m K (d K) (f K)) :=
  (graphCost_growth (m+1) hd).mul ((PolyGrowth.const (Finset.Icc 1 N).card).mul
    (((PolyGrowth.const (count (m+1))).mul PolyGrowth.id).mul hf))

private theorem pressure_germ_word {f g : Vec3 × ℝ → ℝ} {x : Vec3 × ℝ}
    (h : f =ᶠ[𝓝 x] g) (w : List (Fin 4)) :
    phaseOperatorWord (hierarchyMixedDirection L⁻¹ 1) w f =ᶠ[𝓝 x]
      phaseOperatorWord (hierarchyMixedDirection L⁻¹ 1) w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact DFunLike.congr_fun hy (hierarchyMixedDirection L⁻¹ 1 i y)

variable [Nonempty ι]

theorem pressure_piece (b : p.Seed) (hp : p.SeedPressure)
    (hj : j ∈ Finset.Icc 1 s.N) (i : ι) :
    ∃ q : SP T k, h⁻¹ * p.P i (order s.N j) q ≤ p.budget * amp L h j ∧
      ∀ r ∈ Icc 0 T, ∀ a ∉ c.others i, ∀ θ,
        (s.u.p j).val.val.val (r,a,θ) = q.val.val.val (r,a,θ) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  by_cases he : j = 1
  · subst j
    refine ⟨s.leadP c p.active i,(hp i).trans ?_,?_⟩
    · have hD : D ≤ p.budget :=
        (price_mono s.N s.d.bg.size p.nonneg).1 (Nat.zero_le s.N)
      simpa only [amp,weight,Nat.sub_self,mul_zero,pow_zero,pow_one,mul_one] using
        mul_le_mul_of_nonneg_right hD p.parent.pos.le
    intro r hr a ha θ
    rw [s.leading.2.1]
    change s.seed.p.val.val.val (r,a,θ) = c.pressurePart i s.seed.p (r,a,θ)
    by_cases h : a ∈ c.S i
    · exact (c.on_pressure i h _ _ _).symm
    rw [c.off_pressure i h]
    refine s.supported_pressure c p.active r hr a θ ?_
    intro h'
    obtain ⟨u,hu'⟩ := mem_iUnion.mp h'
    by_cases e : i = u
    · exact h (e.symm ▸ hu')
    exact ha (mem_iUnion.mpr ⟨⟨u,e⟩,hu'⟩)
  have hj' : j ∈ Finset.Icc 2 s.N := Finset.mem_Icc.mpr ⟨by omega,hu⟩
  let hf := s.supported c p.active hj'
  refine ⟨(s.wave c hj' hf i).output.p,(p.uniform_level b hj).pressure hj' i,?_⟩
  intro r hr a ha θ
  rw [(s.wave_sum c hj' hf hr a θ).2,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun u _ hu' => (s.wave_zero c hj' hf
      (fun hh => ha (mem_iUnion.mpr ⟨⟨u,Ne.symm hu'⟩,hh⟩)) hr θ).2)]

theorem pressure_plain (b : p.Seed) (hp : p.SeedPressure)
    (hj : j ∈ Finset.Icc 1 s.N) (hm : m ≤ order s.N j) :
    unweightedSeminorm False L⁻¹ 1 m s.d.bg.pos (s.u.p j) ≤
      count m * K * p.budget * (h * amp L h j) := by
  have hh := p.parent.pos
  have hk := zero_le_one.trans s.d.bg.size
  have hb := p.budget_nonneg
  have ha := amp_nonneg s.d.bg.freq hh j
  change hierarchyFiniteWordNorm False (hierarchyMixedDirection L⁻¹ 1) m
    (fun r : Icc (0:ℝ) T => fun y => (1:ℝ) • (s.u.p j).val.val.val (r,y)) ≤ _
  rw [show count m * K * p.budget * (h * amp L h j) =
    count m * (K * (h * (p.budget * amp L h j))) by ring]
  simp only [one_smul, count]
  refine hierarchyFiniteWordNorm_sup_le (by positivity) ?_
  intro w hw r x
  rcases lt_or_ge (r : ℝ) τ with ht | ht
  · have he : (fun z => (s.u.p j).val.val.val (r,z)) = (0 : Vec3 × ℝ → ℝ) :=
      funext fun z => ((s.support_and_tail (isClosed_iUnion_of_finite c.closed)
        p.active.seedV p.active.seedP).1 j).2.2 (x := (r,z))
          ⟨⟨r.property,mem_univ _⟩,.inl ht⟩
    have hz (v : List (Fin 4)) : phaseOperatorWord (hierarchyMixedDirection L⁻¹ 1) v
        (0 : Vec3 × ℝ → ℝ) = 0 := by
      induction v with
      | nil => rfl
      | cons i v ih =>
        funext y
        simp [phaseOperatorWord, ih, phaseDirectionalDerivative]
    rw [he,hz, Pi.zero_apply,norm_zero]
    positivity
  have ht' : (r : ℝ) ∈ Icc τ T := ⟨ht,r.property.2⟩
  obtain ⟨i,hi⟩ := c.exists_exclusive x.1
  obtain ⟨q,hq,he⟩ := p.pressure_piece b hp hj i
  have hg : (fun z => (s.u.p j).val.val.val (r,z)) =ᶠ[𝓝 x]
      (fun z => q.val.val.val (r,z)) := by
    filter_upwards [(continuous_fst.tendsto x).eventually
      ((c.closed_others i).isOpen_compl.eventually_mem hi)] with y hy
    exact he r r.property y.1 hy y.2
  rw [(pressure_germ_word (L := L) hg w).eq_of_nhds]
  have hq' := (amplitudeSeminorm_mono_order False L⁻¹ 1 hm s.d.bg.pos p.active.start
    p.active.stop.le (p.β i) (p.cont i) (p.pos i) q).trans ((inv_mul_le_iff₀ hh).mp hq)
  exact (norm_mixedWord_le_amplitudeSeminorm False L⁻¹ 1 s.d.bg.pos p.active.start
    p.active.stop.le (p.β i) (p.cont i) (p.pos i) q hw ht' x).trans
      (mul_le_mul (p.peak i r ht') hq' (apply_nonneg _ _) hk)

theorem pressure_sum_plain (b : p.Seed) (hp : p.SeedPressure)
    (hm : m ≤ order s.N s.N) (hr : h * L^4 ≤ 1) :
    unweightedSeminorm False L⁻¹ 1 m s.d.bg.pos
      (∑ j ∈ Finset.Icc 1 s.N, s.u.p j) ≤
        (Finset.Icc 1 s.N).card * (count m * K * p.budget) * (h * h) := by
  let P : Seminorm ℝ (SP T k) := unweightedSeminorm False L⁻¹ 1 m s.d.bg.pos
  have hs : P (∑ j ∈ Finset.Icc 1 s.N, s.u.p j) ≤ ∑ j ∈ Finset.Icc 1 s.N, P (s.u.p j) := by
    let := P.toAddGroupSeminorm.toSeminormedAddCommGroup
    exact norm_sum_le (Finset.Icc 1 s.N) s.u.p
  refine hs.trans ((Finset.sum_le_sum
    (g := fun _ => count m * K * p.budget * (h * h)) ?_).trans ?_)
  · intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    have hu' : m ≤ order s.N j := by unfold order at *; omega
    refine (p.pressure_plain b hp hj hu').trans ?_
    have ha := amp_le s.d.bg.freq p.parent.pos hr (le_refl 1) hl
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ha.trans (by simp [amp,weight])) p.parent.pos.le) (mul_nonneg
        (mul_nonneg (count_nonneg m) (zero_le_one.trans s.d.bg.size)) p.budget_nonneg)
  · simp [mul_assoc]

/-- Passing from the oscillatory scalar to its gradient costs a single h⁻¹. -/
theorem osc_pressure_profile_lower (b : p.Seed) (hp : p.SeedPressure)
    (hm : m+1 ≤ order s.N s.N) (hr : h * L^4 ≤ 1) (ht : t ∈ Icc 0 T)
    (hφ : ContDiff ℝ ∞ φ) (hdφ : Weighted m L (D * h⁻¹) (fderiv ℝ φ)) :
    Weighted m h⁻¹ (oscPressureCost s.N m K D p.budget * h)
      (gradient (fun x => (∑ j ∈ Finset.Icc 1 s.N, s.u.p j).val.val.val
        (t, X t 0 x, φ x))) := by
  have hh := p.parent.pos
  have hs : h * L ≤ 1 := (mul_le_mul_of_nonneg_left
    (le_self_pow₀ s.d.bg.freq (by decide : 4 ≠ 0)) hh.le).trans hr
  have hw := p.pressure_sum_plain b hp hm hr
  let q := fun x => (∑ j ∈ Finset.Icc 1 s.N, s.u.p j).val.val.val (t, X t 0 x, φ x)
  intro d hd x
  change ‖iteratedFDeriv ℝ d ((InnerProductSpace.toDual ℝ Vec3).symm ∘ fderiv ℝ q) x‖ ≤ _
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]
  refine (profile_graph_at s.d.bg (m+1) _ hw ht hh hs p.nonneg hφ x
    (fun i hi => hdφ i (by omega) x) (d+1) (by omega)).trans_eq ?_
  unfold oscPressureCost
  rw [pow_succ]
  field_simp

/-- The sum bound for all actual oscillatory pressure coefficients. -/
theorem osc_pressure_lower (b : p.Seed) (hp : p.SeedPressure)
    (hm : m+1 ≤ order s.N s.N) (hr : h * L^4 ≤ 1) (ht : t ∈ Icc 0 T)
    (hφ : ContDiff ℝ ∞ φ) (hdφ : Weighted m L (D * h⁻¹) (fderiv ℝ φ)) :
    Weighted m h⁻¹ (oscPressureCost s.N m K D p.budget * h)
      (gradient (fun x => ∑ j ∈ Finset.Icc 1 s.N, (s.u.p j).val.val.val (t, X t 0 x, φ x))) := by
  have he (z : HierarchyProfilePoint) :
      (∑ j ∈ Finset.Icc 1 s.N, s.u.p j).val.val.val z =
        ∑ j ∈ Finset.Icc 1 s.N, (s.u.p j).val.val.val z := by
    let ev : SP T k →ₗ[ℝ] ℝ := ⟨⟨fun f => f.val.val.val z, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact map_sum ev s.u.p _
  simp_rw [← he]
  exact p.osc_pressure_profile_lower b hp hm hr ht hφ hdφ

theorem osc_pressure (b : p.Seed) (hp : p.SeedPressure)
    (hm : m+1 ≤ order s.N s.N) (hr : h * L^4 ≤ 1) (ht : t ∈ Icc 0 T)
    (hφ : ContDiff ℝ ∞ φ) (hdφ : Weighted (m+1) L (D * h⁻¹) (fderiv ℝ φ)) :
    Weighted m h⁻¹ (oscPressureCost s.N m K D p.budget * h)
      (gradient (fun x => ∑ j ∈ Finset.Icc 1 s.N, (s.u.p j).val.val.val (t, X t 0 x, φ x))) :=
  p.osc_pressure_lower b hp hm hr ht hφ (hdφ.lower_order (Nat.le_succ m))

end
end FractalPaper.Branch.Series.Scheme
