import FractalPaper.BranchLocal
import TorusEuler.WaveDivergence
import TorusEuler.SeedDerivativeBudgets

/-! Periodic packet balls and disjoint smooth collars. -/
open Set Filter TorusEuler
open scoped ContDiff Topology

namespace FractalPaper.Control
noncomputable section

set_option maxHeartbeats 600000

variable {ι : Type*} {L K ρ : ℝ}

/-- The factor 8 accommodates the change of spatial period from 2π to 1. -/
def BumpCost (r : ℕ) := (8:ℝ)^r * ∑ m ∈ Finset.range (r+1),
  (exists_norm_iteratedFDeriv_radialEnvelope_le m).choose

structure Bumps (L K ρ : ℝ) (o : ι → Vec3) where
  c : Branch.Cover ι
  χ : ι → Vec3 → ℝ
  center : ∀ i, o i ∈ c.S i
  ball : ∀ i x, x ∈ c.S i ↔ ∃ n, ‖(x + latticeVector n) - o i‖ ≤ ρ
  smooth : ∀ i, ContDiff ℝ ∞ (χ i)
  periodic : ∀ i, SpatiallyPeriodic (χ i)
  unit : ∀ i x, χ i x ∈ Icc (0:ℝ) 1
  core : ∀ i x, x ∈ c.S i → χ i =ᶠ[𝓝 x] fun _ => 1
  localize : ∀ x, ∃ i, ∀ j, j ≠ i → χ j =ᶠ[𝓝 x] 0
  weighted : ∀ r i, Endpoint.Weighted r L (BumpCost r * K^(32*r)) (χ i)

theorem BumpCost_nonneg (r : ℕ) : 0 ≤ BumpCost r :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
    (exists_norm_iteratedFDeriv_radialEnvelope_le m).choose_spec.1.le)

namespace Bumps

def S (o : Vec3) (r : ℝ) : Set Vec3 :=
  toUnitTorus ⁻¹' (toUnitTorus '' Metric.closedBall o r)

theorem closed (o : Vec3) (r : ℝ) : IsClosed (S o r) := by
  have hc := isOpenQuotientMap_toUnitTorus.continuous
  exact ((isCompact_closedBall o r).image hc).isClosed.preimage hc

theorem mem {x o : Vec3} {r : ℝ} : x ∈ S o r ↔ ∃ n, ‖(x + latticeVector n) - o‖ ≤ r := by
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨n,rfl⟩ := (toUnitTorus_eq_iff y x).mp he
    exact ⟨n,by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy⟩
  · rintro ⟨n,hn⟩
    exact ⟨_, by simpa only [Metric.mem_closedBall,dist_eq_norm] using hn,
      (toUnitTorus_eq_iff _ _).mpr ⟨n,rfl⟩⟩

private theorem shift (o x : Vec3) (r : ℝ) (n : Fin 3 → ℤ) :
    x + latticeVector n ∈ S o r ↔ x ∈ S o r := by
  unfold S
  rw [mem_preimage,mem_preimage,(toUnitTorus_eq_iff (x+latticeVector n) x).mpr ⟨n,rfl⟩]

theorem disjoint {x y : Vec3} {r : ℝ} (hr : 0 < ρ) (hr' : r ≤ 5*ρ)
    (sep : ∀ n, 12*ρ ≤ ‖x - y + latticeVector n‖) : Disjoint (S x r) (S y r) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  obtain ⟨m,hm⟩ := mem.mp hx
  obtain ⟨n,hn⟩ := mem.mp hy
  have he : x - y + latticeVector (n-m) =
      (z + latticeVector n - y) - (z + latticeVector m - x) := by
    have e : latticeVector (n-m) = latticeVector n - latticeVector m := by
      apply PiLp.ext
      intro i
      change ((n i-m i : ℤ) : ℝ) = (n i : ℝ) - (m i : ℝ)
      exact Int.cast_sub _ _
    rw [e]
    abel
  have h := sep (n-m)
  rw [he] at h
  linarith only [hr,hr',h.trans ((norm_sub_le _ _).trans (add_le_add hn hm))]

private def bump (ρ : ℝ) (o x : Vec3) := periodizeCentered (radialEnvelope (2*ρ)) (x-o)

theorem scalar_le (x : Vec3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem collar (hr : 0 < ρ) (hs : ρ ≤ 1/16) (x : Vec3)
    (hx : ∃ i, 1/2 - (1/4:ℝ) < |x i|) : radialEnvelope (2*ρ) x = 0 := by
  obtain ⟨i,hi⟩ := hx
  exact radialEnvelope_eq_zero (by positivity) (by linarith [scalar_le x i])

private theorem smooth_bump (hr : 0 < ρ) (hs : ρ ≤ 1/16) (o : Vec3) :
    ContDiff ℝ ∞ (bump ρ o) :=
  (contDiff_periodizeCentered (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    (contDiff_radialEnvelope (by positivity)) (collar hr hs)).comp (contDiff_id.sub contDiff_const)

private theorem periodic_bump (o : Vec3) : SpatiallyPeriodic (bump ρ o) := by
  intro n x
  unfold bump
  rw [show x + latticeVector n - o = x - o + latticeVector n by abel,
    spatiallyPeriodic_periodizeCentered _ n]

private theorem near {o x : Vec3} (hr : 0 < ρ) (hs : ρ ≤ 1/16) (n : Fin 3 → ℤ)
    (hx : ‖x + latticeVector n - o‖ < 1/2) :
    bump ρ o x = radialEnvelope (2*ρ) (x + latticeVector n - o) := by
  rw [← periodic_bump o n x]
  apply periodizeCentered_eq_on_centeredCell (by norm_num : (0:ℝ) < 1/4) (collar hr hs)
  intro i
  exact abs_le.mp ((scalar_le _ i).trans hx.le)

theorem centered_shift (y o : Vec3) : centeredLabel (y-o) =
    y + latticeVector (fun i => -⌊(y-o) i + 1/2⌋) - o := by
  apply PiLp.ext
  intro i
  change Int.fract (y i-o i+1/2) - 1/2 = y i + ((-⌊y i-o i+1/2⌋ : ℤ) : ℝ) - o i
  rw [Int.fract,Int.cast_neg]
  ring

private theorem far {o x : Vec3} (hr : 0 < ρ) (hx : x ∉ S o (4*ρ)) :
    bump ρ o =ᶠ[𝓝 x] 0 := by
  filter_upwards [(closed _ _).isOpen_compl.mem_nhds hx] with y hy
  change radialEnvelope (2*ρ) (centeredLabel (y-o)) = 0
  apply radialEnvelope_eq_zero (by positivity)
  rw [centered_shift]
  by_contra hh
  exact hy (mem.mpr ⟨_,by linarith⟩)

private theorem on_core {o x : Vec3} (hr : 0 < ρ) (hs : ρ ≤ 1/16)
    (hx : x ∈ S o ρ) : bump ρ o =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨n,hn⟩ := mem.mp hx
  have hc : Continuous (fun z => ‖z + latticeVector n - o‖) :=
    ((continuous_id.add continuous_const).sub continuous_const).norm
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
    (show ‖x + latticeVector n - o‖ < 2 * ρ by linarith)] with y hy
  change ‖y + latticeVector n - o‖ < 2 * ρ at hy
  rw [near hr hs n (by linarith),radialEnvelope_eq_one (by positivity) hy.le]

private theorem weighted_bump (o : Vec3) (hL : 0 < L) (hK : 1 ≤ K) (hr : 0 < ρ)
    (hs : ρ ≤ 1/16) (he : ρ⁻¹ ≤ 8*(L*K^32)) (r : ℕ) :
    Endpoint.Weighted r L (BumpCost r * K^(32*r)) (bump ρ o) := by
  intro m hm x
  have hk := zero_lt_one.trans_le hK
  have hC := BumpCost_nonneg r
  by_cases hx : x ∈ S o (4*ρ)
  · obtain ⟨n,hn⟩ := mem.mp hx
    have hc : Continuous (fun z => ‖z + latticeVector n - o‖) :=
      ((continuous_id.add continuous_const).sub continuous_const).norm
    have hne : bump ρ o =ᶠ[𝓝 x] fun z => radialEnvelope (2*ρ) (z + latticeVector n - o) := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
        (show ‖x + latticeVector n - o‖ < 1 / 2 by linarith)] with y hy
      exact near hr hs n hy
    rw [(hne.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds,
      iteratedFDeriv_comp_add_right (f := fun z => radialEnvelope (2*ρ) (z-o)) m
        (latticeVector n) x,iteratedFDeriv_comp_sub]
    let C (j) := (exists_norm_iteratedFDeriv_radialEnvelope_le j).choose
    have hC₀ (j) (_ : j ∈ Finset.range (r+1)) : 0 ≤ C j :=
      (exists_norm_iteratedFDeriv_radialEnvelope_le j).choose_spec.1.le
    have hcm := hC₀ m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have hC₁ : 8^m * C m ≤ BumpCost r :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hm)
        (Finset.single_le_sum hC₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
        hcm (by positivity)
    have hr' : (2 * ρ)⁻¹ ≤ 8*(L * K^32) := by
      calc
        _ ≤ ρ⁻¹ := by simpa only [one_div] using
          one_div_le_one_div_of_le hr (by linarith : ρ ≤ 2*ρ)
        _ ≤ _ := he
    refine ((exists_norm_iteratedFDeriv_radialEnvelope_le m).choose_spec.2
      (2*ρ) (by positivity) _).trans ?_
    calc
      _ ≤ C m * (8*(L*K^32))^m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr' _) hcm
      _ = 8^m * C m * (L*K^32)^m := by rw [mul_pow]; ring
      _ ≤ BumpCost r * (L*K^32)^m := mul_le_mul_of_nonneg_right hC₁ (by positivity)
      _ = BumpCost r * K^(32*m) * L^m := by rw [mul_pow,pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hK (Nat.mul_le_mul_left 32 hm)) hC) (by positivity)
  · rw [((far hr hx).iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds,iteratedFDeriv_zero]
    simp only [Pi.zero_apply,norm_zero]
    positivity

/-- The amplitude cutoff has its whole support inside the packet ball.
The wider collar used by the frame is identically one there. -/
def envelope (ρ : ℝ) (o : Vec3) := bump (ρ/4) o

theorem envelope_spec {o : ι → Vec3} (b : Bumps L K ρ o)
    (hr : 0 < ρ) (hs : ρ ≤ 1/16) (j : ι) :
    ContDiff ℝ ∞ (envelope ρ (o j)) ∧ SpatiallyPeriodic (envelope ρ (o j)) ∧
    envelope ρ (o j) (o j) = 1 ∧ ∀ x, x ∉ b.c.S j → envelope ρ (o j) x = 0 := by
  have hp : 0 < ρ/4 := by positivity
  have hq : ρ/4 ≤ 1/16 := by linarith
  refine ⟨smooth_bump hp hq _,periodic_bump _,?_,?_⟩
  · exact (on_core hp hq ⟨o j,Metric.mem_closedBall_self hp.le,rfl⟩).self_of_nhds
  · intro x hx
    have out : x ∉ S (o j) (4*(ρ/4)) := by
      rwa [show 4*(ρ/4) = ρ by ring, mem, ← b.ball]
    exact (far hp out).self_of_nhds

theorem envelope_jet (m : ℕ) (o : Vec3) (hl : 1 ≤ L) (hk : 1 ≤ K) (hr : 0 < ρ)
    (hs : ρ ≤ 1/16) (hi : ρ⁻¹ ≤ 8*(L*K^32)) :
    Endpoint.Weighted m L (BumpCost m * K^(32*m) * 4^m) (envelope ρ o) := by
  have hw := weighted_bump (L := 4*L) (ρ := ρ/4) o (by linarith) hk (by positivity)
    (by linarith) (by rw [inv_div,div_eq_mul_inv]; linarith) m
  have hc := BumpCost_nonneg m
  intro j hj x
  refine (hw j hj x).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj)
      (by positivity)) (by positivity)

end Bumps

open Bumps

variable [Nonempty ι]

/-- The supports of the radius-ρ packet family lift to closed disjoint
periodic sets. Their cutoff collars are locally disjoint as well. -/
theorem exists_bumps (o : ι → Vec3) (hL : 0 < L) (hK : 1 ≤ K) (hr : 0 < ρ)
    (hsmall : ρ ≤ 1/16) (he : ρ⁻¹ ≤ 8*(L*K^32))
    (sep : ∀ i j, i ≠ j → ∀ n, 12*ρ ≤ ‖o i - o j + latticeVector n‖) :
    Nonempty (Bumps L K ρ o) := by
  let c : Branch.Cover ι :=
    { S := fun i => S (o i) ρ
      closed := fun i => closed _ _
      disjoint := fun _ _ h => disjoint hr (by linarith) (sep _ _ h)
      lattice := fun i x n => shift _ _ _ _ }
  refine ⟨⟨c,fun i => bump ρ (o i),?_,fun _ _ => mem,
    fun _ => smooth_bump hr hsmall _,fun _ => periodic_bump _,
    fun _ _ => radialEnvelope_mem_Icc _ _,fun _ _ => on_core hr hsmall,
    ?_,fun r i => weighted_bump (o i) hL hK hr hsmall he r⟩⟩
  · intro i
    exact ⟨o i,Metric.mem_closedBall_self hr.le,rfl⟩
  · intro x
    by_cases h : ∃ i, x ∈ S (o i) (4*ρ)
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j hj => far hr (fun h' =>
        Set.disjoint_left.mp (disjoint hr (by linarith) (sep j i hj)) h' hi)⟩
    · exact ⟨Classical.arbitrary ι,fun j _ => far hr (fun h' => h ⟨j,h'⟩)⟩

end
end FractalPaper.Control
