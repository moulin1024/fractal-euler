import FractalPaper.StrainPhysical
import FractalPaper.TreeUnit
import FractalPaper.Program

/-! The actual schedule of a constructed solution: the velocities, labels and
wave axes of all stages. Its observables are the parameters of the
synchronized recursion. -/

open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Metric Handover Strain InnerProductSpace Parameters
open NormedSpace (normalize)
variable {p₀ : ℕ} {u Hv t l : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)

namespace Realization
variable (h : Realization a Hv f t c)

/-- The number of packets of one stage, less one. -/
def number (j : ℕ) := Fintype.card (h.seq j).labels.Index - 1

theorem number_eq (j : ℕ) : h.number j + 1 = Fintype.card (h.seq j).labels.Index :=
  Nat.sub_add_cancel Fintype.card_pos

def item (j : ℕ) : Fin (h.number j + 1) ≃ (h.seq j).labels.Index :=
  (finCongr (h.number_eq j)).trans (Fintype.equivFin _).symm

theorem frame (j : ℕ) (i : (h.seq j).labels.Index) :
    Orthonormal ℝ (axes ((h.seq j).stage.a i (s q₀ j)) ((h.seq j).stage.k i (s q₀ j))) := by
  have hq := h.large j
  exact ((h.seq j).stage.node i).pair.orthonormal ⟨(times hq j).2.1,(times hq j).2.2.le⟩

/-- The bookkeeping of the construction, in the unit chart. -/
def schedule (hl : 0 < l) : FractalPaper.Schedule where
  q := q₀
  scale := l
  large := h.large 0
  scale_pos := hl
  count := h.number
  U j := Endpoint.Period.unit (2*π) (h.seq j).stage.U
  X j := Endpoint.Period.unit (2*π) ((h.seq j).stage.X 0)
  label j i := (2*π)⁻¹ • (h.seq j).labels.z (h.item j i)
  e j i := normalize ((h.seq j).stage.a (h.item j i) (s q₀ j))
  k j i := normalize ((h.seq j).stage.k (h.item j i) (s q₀ j))
  orthogonal j i := by
    have o := h.frame j (h.item j i)
    exact ⟨o.1 0,o.1 1,o.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide)⟩

variable (clock : Clock p₀ u t) (hl : 0 < l)

theorem schedule_image (j : ℕ) (i : Fin (h.number j + 1)) :
    (h.schedule hl).image j i = (h.seq j).stage.matrix (h.item j i) (s q₀ j)
      (normalize ((h.seq j).stage.a (h.item j i) (s q₀ j))) := by
  have hc : 2*π ≠ 0 := by positivity
  change fderiv ℝ (Endpoint.Period.unit (2*π) (h.seq j).stage.U (s q₀ j))
    ((2*π)⁻¹ • (h.seq j).stage.X 0 (s q₀ j) ((2*π) • (2*π)⁻¹ •
      (h.seq j).labels.z (h.item j i))) _ = _
  rw [Endpoint.Period.unit_deriv (by positivity),smul_inv_smul₀ hc,smul_inv_smul₀ hc]
  rfl

theorem schedule_coupling (j : ℕ) (i : Fin (h.number j + 1)) :
    (h.schedule hl).coupling j i = (h.seq j).stage.primary (h.item j i) := by
  unfold FractalPaper.Schedule.coupling
  rw [schedule_image]
  rfl

theorem schedule_ratio (j : ℕ) (i : Fin (h.number j + 1)) :
    (h.schedule hl).ratio j i = (h.seq j).stage.relative (h.item j i) := by
  unfold FractalPaper.Schedule.ratio
  rw [schedule_coupling,schedule_image]
  rfl

include clock in
/-- The bookkeeping describes the solution in physical units. -/
theorem schedule_compatible : (h.schedule hl).Compatible (h.body l) (l*t) := by
  have endT := fun i => (clock.bracket i).2.le
  have hu : 10 ≤ u := by linarith only [a.hundred]
  have fl (j : ℕ) := Endpoint.Period.unit_flow (show 0 < 2*π by positivity)
    (h.seq j).stage.input.flow
  have start (j : ℕ) : (0:ℝ) ∈ Icc 0 (T q₀ j) :=
    left_mem_Icc.mpr (h.seq j).stage.input.pos.le
  refine ⟨fun j i => ?_,fun j x => (fl j).initial 0 (start j) x,fun j x r hr => ?_,
    clock.left.const_mul l,fun r hr => ?_⟩
  · rw [show (h.schedule hl).coupling j i = _ from h.schedule_coupling hl j i,
      show (h.schedule hl).ratio j i = _ from h.schedule_ratio hl j i]
    have b := ((h.seq j).stage.synced (h.item j i)).bounds
    exact ⟨⟨b.1,b.2.1⟩,(relative_small (h.seq j) _).1⟩
  · have sub : Icc 0 (s q₀ j) ⊆ Icc 0 (T q₀ j) := Icc_subset_Icc_right (times (h.large j) j).2.2.le
    exact ((fl j).trajectory 0 (start j) x r (sub hr)).mono sub
  · have mem : r/l ∈ Icc 0 t := ⟨div_nonneg hr.1 hl.le,by
      rw [div_le_iff₀ hl]
      linarith only [hr.2]⟩
    have uni := Endpoint.Period.unit_uniform (h.play.velocity_uniform a.degree_two hu endT)
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp uni (l*ε) (mul_pos hl he)] with j hj x
    have := hj (r/l,x) ⟨mem,mem_univ _⟩
    change dist (l⁻¹ • h.velocity (r/l) x)
      (l⁻¹ • Endpoint.Period.unit (2*π) (h.seq j).stage.U (r/l) x) < ε
    rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr hl).le,inv_mul_lt_iff₀ hl]
    exact this

omit clock in
/-- Every packet has a daughter, so the minimal width over the parents is
the minimal width over all daughters. -/
theorem parent_surjective (clock : Clock p₀ u t) {j : ℕ} (L : h.Lineage j) :
    Function.Surjective L.par := by
  intro p
  let k : (grids a c j).Site := ⟨0,(grids a c j).pos⟩
  let v := (h.built.edge j).e (p,k)
  refine ⟨v,?_⟩
  let B := (h.seq j).stage
  have t₀ : (0:ℝ) ∈ Icc 0 t := left_mem_Icc.mpr clock.pos.le
  have t₁ : (0:ℝ) ∈ Icc 0 (T q₀ j) := left_mem_Icc.mpr B.input.pos.le
  let y := (2*π) • h.centre (j+1) v 0
  have hy : y ∈ (h.seq (j+1)).stage.packetAt v 0 :=
    (h.seq (j+1)).stage.packet_of_peak v (left_mem_Icc.mpr (h.seq (j+1)).stage.input.pos.le)
      (h.centre_peak clock (j+1) v t₀)
  have in₁ := (L.inside v 0 t₁ y hy).1
  have endT := fun i => (clock.bracket i).2.le
  have eq : treeInverse h.seq 0 y = (h.seq (j+1)).labels.z v := by
    dsimp only [y,centre,flow,Endpoint.Period.unit]
    rw [smul_inv_smul₀ (by positivity : 2*π ≠ 0),smul_inv_smul₀ (by positivity : 2*π ≠ 0)]
    exact (h.play.flow_inverse a.degree_two (by linarith only [a.hundred]) endT 0 t₀).1 _
  have near := h.inverse_tube_tail clock j 0 t₀ y
  rw [eq] at near
  have peak : B.peakAt p 0 y := by
    refine ⟨0,?_⟩
    have zero : (2*π) • latticeVector 0 = 0 := by
      have : latticeVector 0 = 0 := by ext; simp [latticeVector]
      rw [this,smul_zero]
    rw [zero,add_zero]
    refine h.child_peak j p k (mem_closedBall.mpr ?_)
    linarith only [near,radius_pos p₀ u W (j+1),a.inverse_tail_radius (j+1)]
  exact B.packet_unique t₁ in₁ (B.packet_of_peak p t₁ peak)

include clock in
/-- The width of the schedule is the minimal width over all daughters. -/
theorem schedule_least {j : ℕ} (L : h.Lineage j) :
    Least q₀ j L.b L.κ ((h.schedule hl).width j*gain q₀ j) := by
  have hH : 0 < gain q₀ j := by linarith only [gain_large (h.large j) j]
  have e : (h.schedule hl).width j*gain q₀ j = Stretching.minimumWidth
      (fun i => (h.schedule hl).ratio j i)
      (fun i => Real.sqrt (2*(h.schedule hl).coupling j i*M q₀ j)) :=
    div_mul_cancel₀ _ hH.ne'
  have width (i : Fin (h.number j + 1)) (v : (h.seq (j+1)).labels.Index)
      (hv : L.par v = h.item j i) : 2/((h.schedule hl).ratio j i*
        Real.sqrt (2*(h.schedule hl).coupling j i*M q₀ j)) = breadth q₀ j (L.b v) (L.κ v) := by
    rw [show (h.schedule hl).coupling j i = _ from h.schedule_coupling hl j i,
      show (h.schedule hl).ratio j i = _ from h.schedule_ratio hl j i,← hv]
    unfold breadth
    rw [show transferSpeed (M q₀ j) (L.b v) = _ from transferSpeed_eq (Real.exp_pos _)
      ((h.seq j).stage.synced (L.par v)).primary_pos]
    rfl
  rw [e]
  constructor
  · intro v
    obtain ⟨i,hi⟩ := (h.item j).surjective (L.par v)
    rw [← width i v hi.symm]
    exact Finset.inf'_le (f := fun i => 2/((h.schedule hl).ratio j i*
      Real.sqrt (2*(h.schedule hl).coupling j i*M q₀ j))) (Finset.mem_univ i)
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (h.number j + 1)))
      (fun i => 2/((h.schedule hl).ratio j i*Real.sqrt (2*(h.schedule hl).coupling j i*M q₀ j)))
    obtain ⟨v,hv⟩ := h.parent_surjective clock L (h.item j i)
    exact ⟨v,(width i v hv).symm.trans hi.symm⟩

end Realization
end
end FractalPaper.Bands
