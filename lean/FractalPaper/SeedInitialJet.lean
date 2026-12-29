import FractalPaper.SlowPacketCoordinates

/-! Initial jets of the actual polarization, read on the common plane.
Disjoint closed supports reduce the entire germ to one envelope.
The weight cancels against the single constant amplitude at activation. -/
open Set Filter TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 850000

variable {ι : Type*} {L K H T τ h ρ : ℝ} {U : Velocity} {X : ℝ → Velocity}
variable {o : ι → Vec3} {κ a : ι → ℝ → Vec3}

def initialPrice (m : ℕ) (K : ℝ) :=
  2^m * (BumpCost m * K^(32*m) * 4^m) * (2^m * |readCost m K (initialCost m K)|)

theorem initialPrice_nonneg (m : ℕ) {K : ℝ} (hk : 1 ≤ K) : 0 ≤ initialPrice m K := by
  have hc := BumpCost_nonneg m
  have hp := zero_lt_one.trans_le hk
  unfold initialPrice
  positivity

theorem initialPrice_growth (m : ℕ) : PolyGrowth (initialPrice m) :=
  ((PolyGrowth.const (2^m)).mul (((PolyGrowth.const (BumpCost m)).mul
    (PolyGrowth.id.pow (32*m))).mul (PolyGrowth.const (4^m)))).mul
    ((PolyGrowth.const (2^m)).mul (absolute_growth (read_growth m (initial_growth m))))

variable (u : Launch L K H T U X 0 o τ h ρ κ a)

def coords (V : Velocity) (t : ℝ) (x : Vec3) := u.i.read t x (V t x)

variable [Fintype ι] {V : Velocity} (orb : Polarization.Orbit u.d u.seed u.b.c τ V)
include orb

theorem smooth :
    ContDiffOn ℝ ∞ (Function.uncurry (coords u V)) (Icc τ T ×ˢ univ) := by
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left u.start.1
  exact (u.i.smooth_read.mono (prod_mono sub Subset.rfl)).clm_apply orb.smooth

private theorem solution (x : Vec3) :
    (∀ t ∈ Icc τ T, HasDerivWithinAt (fun z => coords u V z x)
      (u.i.generatorAt x t (coords u V t x)) (Icc τ T) t) ∧
    ∀ t ∈ Icc τ T, u.i.lift t x (coords u V t x) = V t x := by
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left u.start.1
  exact u.i.read_solution (x := x) (b := fun z => V z x) u.start
    (fun t ht => (orb.ode t (sub ht) x).mono sub) (orb.normal τ u.start x)

theorem ode (x : Vec3) (t : ℝ) (ht : t ∈ Icc τ T) :
    HasDerivWithinAt (fun z => coords u V z x)
      (u.i.generatorAt x t (coords u V t x)) (Icc τ T) t :=
  (solution u orb x).1 t ht

theorem lift (x : Vec3) (t : ℝ) (ht : t ∈ Icc τ T) :
    u.i.lift t x (coords u V t x) = V t x :=
  (solution u orb x).2 t ht

theorem initial_germ (hr : 0 < ρ) (hs : ρ ≤ 1/16) (j : ι) {x : Vec3}
    (hx : x ∈ u.b.c.S j) :
    coords u V τ =ᶠ[𝓝 x] fun y =>
      Bumps.envelope ρ (o j) y • u.i.read τ y (h • a j τ) := by
  classical
  have he : ∀ᶠ y in 𝓝 x, ∀ l, l ≠ j → Bumps.envelope ρ (o l) y = 0 := by
    refine eventually_all.mpr fun l => ?_
    by_cases hl : l = j
    · exact Eventually.of_forall fun _ h => absurd hl h
    · have hnot : x ∉ u.b.c.S l :=
        fun hx' => Set.disjoint_left.mp (u.b.c.disjoint hl) hx' hx
      filter_upwards [(u.b.c.closed l).isOpen_compl.mem_nhds hnot] with y hy _
      exact (u.b.envelope_spec hr hs l).2.2.2 y hy
  filter_upwards [he] with y hy
  rw [coords,orb.initial,Launch.seed,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
    ← u.i.lift_read u.start,ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (u.i.read τ y),u.i.read_lift u.start,
    ContinuousLinearMap.id_apply,map_smul]
  intro l _ hl
  rw [hy l hl,zero_smul]

theorem initial (hr : 0 < ρ) (hs : ρ ≤ 1/16) (hi : ρ⁻¹ ≤ 8*(L*K^32)) (m : ℕ) (j : ι) :
    ∀ n ≤ m, ∀ x ∈ u.b.c.S j,
      ‖iteratedFDeriv ℝ n (coords u V τ) x‖ / ‖a j τ‖ ≤ (initialPrice m K * h)*L^n := by
  have hl := zero_le_one.trans u.d.bg.freq
  have wp := (u.prepared.budget m).read u.positive u.start
  have wr := wp.mono hl (le_abs_self _)
  have cp := atTime u.i.smooth_read u.start
  have he : ‖h • a j τ‖ ≤ h*‖a j τ‖ :=
    (norm_smul h (a j τ)).trans_le (by rw [Real.norm_of_nonneg u.positive.le])
  have wa := wr.apply (wconst m hl he) hl cp contDiff_const
  have ca := cp.clm_apply (contDiff_const (c := h • a j τ))
  have we := Bumps.envelope_jet m (o j) u.d.bg.freq u.d.bg.size hr hs hi
  have w := wsmul we wa hl (u.b.envelope_spec hr hs j).1 ca
  intro n hn x hx
  rw [((initial_germ u orb hr hs j hx).iteratedFDeriv ℝ n).eq_of_nhds,
    div_le_iff₀ (u.waves.pos j τ (left_mem_Icc.mpr u.start.2))]
  exact (w n hn x).trans_eq (by unfold initialPrice; ring)

end
end FractalPaper.Control.Seed
