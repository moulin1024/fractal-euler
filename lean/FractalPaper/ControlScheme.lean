import FractalPaper.BranchTime

/-! A packet family has a common order-dependent solver cost. Only
the finitely many orders used by the recursion are charged. The
number of packets does not enter the growth gate. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped Topology

namespace FractalPaper.Control
noncomputable section
open Endpoint Branch StepTail

set_option maxHeartbeats 1000000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {ι : Type*} {τ h : ℝ}

structure Family (s : Branch.Series T L K H U X k) (c : Branch.Cover ι)
    (τ h : ℝ) (β : ι → ℝ → ℝ) (A : ℕ → ℝ → ℝ) where
  cont : ∀ i, ContinuousOn (β i) (Icc τ T)
  pos : ∀ i t, t ∈ Icc τ T → 0 < β i t
  peak : ∀ i t, t ∈ Icc τ T → β i t ≤ K
  control : ∀ i n, n ∈ Finset.Icc 2 s.N → s.Control Series.Plane (c.S i) τ h (order s.N n)
  same : ∀ i n hn, (control i n hn).β = β i
  cost : ∀ i n hn, let d := control i n hn
    transverseSolveNormConstant (order s.N n) (T-τ) d.B (d.B*(T-τ)*d.C)
      d.CJ d.CR d.CA d.CB ≤ A (order s.N n) K

def total (A D : ℕ → ℝ → ℝ) (N : ℕ) (K : ℝ) :=
  |D N K| + ∑ n ∈ Finset.Icc 2 N, |A (order N n) K|

variable {A D : ℕ → ℝ → ℝ} {N n : ℕ}

theorem total_nonneg : 0 ≤ total A D N K :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem base_le_total : D N K ≤ total A D N K :=
  (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem cost_le_total (hn : n ∈ Finset.Icc 2 N) : A (order N n) K ≤ total A D N K := by
  have hn' := Finset.single_le_sum (f := fun j => |A (order N j) K|)
    (fun _ _ => abs_nonneg _) hn
  exact (le_abs_self _).trans (hn'.trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem absolute_growth {f : ℝ → ℝ} (hf : PolyGrowth f) :
    PolyGrowth (fun K => |f K|) := by
  obtain ⟨C,m,hC,h⟩ := hf
  exact ⟨C,m,hC,fun K hK => by rw [abs_abs]; exact h K hK⟩

theorem total_growth (hA : ∀ r, PolyGrowth (A r)) (hD : ∀ m, PolyGrowth (D m))
    (N : ℕ) : PolyGrowth (total A D N) := by
  unfold total
  apply (absolute_growth (hD N)).add
  generalize Finset.Icc 2 N = I
  induction I using Finset.induction_on with
  | empty => simpa using PolyGrowth.const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (absolute_growth (hA (order N i))).add ih

namespace Family
variable {s : Branch.Series T L K H U X k} {c : Branch.Cover ι} {β : ι → ℝ → ℝ}
variable (q : Family s c τ h β A) (D : ℕ → ℝ → ℝ)
variable (active : s.Active c τ) (parent : s.Parent h) (centered : s.Centered)
    (frame : ∀ t ∈ I(T), ∀ x, X t 0 x ∈ ⋃ i, c.S i → ∃ ν : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ν)
    (coframe : ∀ r ≤ order s.N 1, ∀ j, unweightedSeminorm False L⁻¹ 1 r s.d.bg.pos
      (scaledCoframeRowProfile L⁻¹ s.d.G j) ≤ total A D s.N K * L)
    (phase : ∀ r ≤ order s.N 1, unweightedSeminorm False L⁻¹ 1 r s.d.bg.pos
      (scaledPhaseCoefficientProfile 1 s.d.κ) ≤ total A D s.N K * h⁻¹)
    (coeff : ∀ r ≤ order s.N 1, WaveRelayCoefficientBudget L⁻¹ 1 r (total A D s.N K * L)
      (fun (t : Icc τ T) x => s.d.G.val.val.val (t,x,0))
      (fun (t : Icc τ T) x => s.d.M.val.val.val (t,x,0))
      (fun (t : Icc τ T) x => h • s.d.κ.val.val.val (t,x,0)))

/-- Insert the packet solves without changing the profiles or their weights. -/
def scheme : s.Scheme c τ h (total A D s.N K) where
  active := active
  parent := parent
  centered := centered
  nonneg := total_nonneg
  frame := frame
  β := β
  cont := q.cont
  pos := q.pos
  peak := q.peak
  coframe := coframe
  phase := phase
  coeff := coeff
  control := q.control
  same := q.same
  cost := fun i n hn => (q.cost i n hn).trans (cost_le_total hn)

end Family

open Branch.Series.Scheme

variable {ψ : Vec3 → ℝ} (σ : Symbol ψ)

theorem total_gate (hA : ∀ r, PolyGrowth (A r)) (hD : ∀ m, PolyGrowth (D m)) :
    Nonempty (GrowthGate (jointTime σ (total A D))) :=
  time_gate σ (total A D) (total_growth hA hD)

/-- The first material estimate also controls the joint input budget.
No separate choice of scale for the packet solver is necessary. -/
theorem total_gate_apply (G : GrowthGate (jointTime σ (total A D))) {Q z : ℝ} {d r : ℕ}
    (hd : 400^3 ≤ d) (hr : r = d ∨ r = d+1) (hq : G.W d ≤ Q)
    (hz : 0 ≤ z) (hz' : z ≤ ((d:ℝ)*Q)^(1/3:ℝ)) :
    let L := Real.exp Q
    let Λ := Real.exp ((d:ℝ)*Q)
    let K := Real.exp (10*z)
    let N := 24*r
    let B := total A D N K
    Scale L Λ (Λ^(-(1/2:ℝ))) d r ∧
    totalCostAt σ N K B ≤ L^(1/10:ℝ) ∧
    Λ^(-(1/3:ℝ)) ≤ (Real.exp z)^(-100:ℝ) ∧
    (∀ n ∈ Finset.Icc 1 N, atOrder N n B (price N K B N) ≤ L^(1/10:ℝ)) ∧
    B ≤ L^(1/10:ℝ) ∧
    ∀ n ∈ Finset.Icc 2 N, A (order N n) K ≤ L^(1/10:ℝ) := by
  intro L Λ K N B
  obtain ⟨hs,hc,hp,ht⟩ := time_gate_apply σ (total A D) G hd hr hq hz hz'
  have hn : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,by unfold N; omega⟩
  have h₁ : B*B+B ≤ L^(1/10:ℝ) := by simpa only [atOrder, ite_true] using ht 1 hn
  have hb : B ≤ L^(1/10:ℝ) := (le_add_of_nonneg_left (mul_self_nonneg B)).trans h₁
  exact ⟨hs,hc,hp,ht,hb,fun n hn => (cost_le_total hn).trans hb⟩

end
end FractalPaper.Control
