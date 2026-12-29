import FractalPaper.PhaseJet

/-! A single periodic phase for the whole family. Local equality to
one lattice translate avoids a factor counting the packet centers. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Phase
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}

open Bumps

def packet (ρ : ℝ) (o ν x : Vec3) := periodizeCentered (kernel ρ ν) (x-o)

private theorem collar (ν : Vec3) (hr : 0 < ρ) (hs : ρ ≤ 1/16) (x : Vec3)
    (hx : ∃ i, 1/2 - (1/8:ℝ) < |x i|) : kernel ρ ν x = 0 := by
  obtain ⟨i,hi⟩ := hx
  exact kernel_zero _ hr (by linarith [scalar_le x i])

theorem smooth (o ν : Vec3) (hr : 0 < ρ) (hs : ρ ≤ 1/16) :
    ContDiff ℝ ∞ (packet ρ o ν) :=
  (contDiff_periodizeCentered (by norm_num : (0:ℝ) < 1/8) (by norm_num)
    (kernel_smooth ν hr) (collar ν hr hs)).comp (contDiff_id.sub contDiff_const)

theorem periodic (ρ : ℝ) (o ν : Vec3) : SpatiallyPeriodic (packet ρ o ν) := by
  intro n x
  unfold packet
  rw [show x + latticeVector n - o = x - o + latticeVector n by abel,
    spatiallyPeriodic_periodizeCentered _ n]

theorem near (ν : Vec3) (hr : 0 < ρ) (hs : ρ ≤ 1/16) (n : Fin 3 → ℤ)
    (hx : ‖x + latticeVector n - o‖ ≤ 5*ρ) :
    packet ρ o ν =ᶠ[𝓝 x] fun y => kernel ρ ν (y + latticeVector n - o) := by
  have hc : Continuous (fun z => ‖z + latticeVector n - o‖) :=
    ((continuous_id.add continuous_const).sub continuous_const).norm
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
    (by linarith : ‖x + latticeVector n - o‖ < 1/2)] with y hy
  rw [← periodic ρ o ν n y]
  apply periodizeCentered_eq_on_centeredCell (by norm_num : (0:ℝ) < 1/8) (collar ν hr hs)
  intro j
  exact abs_le.mp ((scalar_le _ j).trans (le_of_lt hy))

theorem far (ν : Vec3) (hr : 0 < ρ) (hx : x ∉ S o (5*ρ)) : packet ρ o ν =ᶠ[𝓝 x] 0 := by
  filter_upwards [(Bumps.closed _ _).isOpen_compl.mem_nhds hx] with y hy
  change kernel ρ ν (centeredLabel (y-o)) = 0
  rw [centered_shift]
  exact kernel_zero _ hr (le_of_not_gt (fun he => hy (Bumps.mem.mpr ⟨_,he.le⟩)))

variable {ι : Type*} [Fintype ι] {z : ι → Vec3}

def total (ρ : ℝ) (z v : ι → Vec3) (x : Vec3) := ∑ j, packet ρ (z j) (v j) x

theorem smooth_total (z v : ι → Vec3) (hr : 0 < ρ) (hs : ρ ≤ 1/16) :
    ContDiff ℝ ∞ (total ρ z v) :=
  ContDiff.sum fun _ _ => smooth _ _ hr hs

theorem periodic_total (ρ : ℝ) (z v : ι → Vec3) : SpatiallyPeriodic (total ρ z v) := by
  intro n x
  exact Finset.sum_congr rfl fun _ _ => periodic ρ _ _ n x

variable (v : ι → Vec3) (hr : 0 < ρ) (hs : ρ ≤ 1/16)
    (sep : ∀ i j, i ≠ j → ∀ n, 12*ρ ≤ ‖z i - z j + latticeVector n‖)

include hr hs sep

theorem near_total (j : ι) (n : Fin 3 → ℤ) (hx : ‖x+latticeVector n-z j‖ ≤ 5*ρ) :
    total ρ z v =ᶠ[𝓝 x] fun y => kernel ρ (v j) (y+latticeVector n-z j) := by
  classical
  have hz : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ j → packet ρ (z i) (v i) y = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => absurd h h'
    have ho : x ∉ S (z i) (5*ρ) :=
      fun hi => Set.disjoint_left.mp (Bumps.disjoint hr le_rfl (sep i j h)) hi
        (Bumps.mem.mpr ⟨n,hx⟩)
    exact (far (v i) hr ho).mono fun _ he _ => he
  filter_upwards [hz,near (v j) hr hs n hx] with y hy he
  rw [total,Finset.sum_eq_single j (fun i _ h => hy i h) (by simp)]
  exact he

theorem affine (j : ι) (n : Fin 3 → ℤ) (hx : ‖x+latticeVector n-z j‖ ≤ 4*ρ) :
    total ρ z v x = ⟪v j,x+latticeVector n-z j⟫_ℝ :=
  (near_total v hr hs sep j n (x := x) (by linarith)).eq_of_nhds.trans (kernel_one _ hr hx)

theorem normal (j : ι) (n : Fin 3 → ℤ) (hx : ‖x+latticeVector n-z j‖ ≤ ρ) :
    gradient (total ρ z v) x = v j := by
  have hc : Continuous (fun y => ‖y+latticeVector n-z j‖) :=
    ((continuous_id.add continuous_const).sub continuous_const).norm
  have he : total ρ z v =ᶠ[𝓝 x] fun y => innerSL ℝ (v j) (y+(latticeVector n-z j)) := by
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
      (by linarith : ‖x+latticeVector n-z j‖ < 4*ρ)] with y hy
    rw [affine v hr hs sep j n (le_of_lt hy),add_sub_assoc]
    rfl
  apply ext_inner_right ℝ
  intro u
  rw [inner_gradient_left,he.fderiv_eq,fderiv_comp_add_right,(innerSL ℝ (v j)).fderiv]
  rfl

theorem total_jet (m : ℕ) (hl : 1 ≤ L) (hk : 1 ≤ K)
    (hi : ρ⁻¹ ≤ 8*(L*K^32)) (hv : ∀ j, ‖v j‖ ≤ K^2) :
    Weighted m L (jetCost m K) (fderiv ℝ (total ρ z v)) := by
  intro l le x
  rw [norm_iteratedFDeriv_fderiv]
  by_cases hx : ∃ j, x ∈ S (z j) (5*ρ)
  · obtain ⟨j,hj⟩ := hx
    obtain ⟨n,hn⟩ := Bumps.mem.mp hj
    have e := near_total v hr hs sep j n hn
    rw [(e.iteratedFDeriv ℝ (l+1)).eq_of_nhds,
      iteratedFDeriv_comp_add_right (f := fun y => kernel ρ (v j) (y-z j)) (l+1)
        (latticeVector n) x,iteratedFDeriv_comp_sub,← norm_iteratedFDeriv_fderiv]
    exact weighted m hl hk hr hi (hv j) l le _
  · have he : total ρ z v =ᶠ[𝓝 x] 0 := by
      have hz := eventually_all.mpr fun i => far (v i) hr (show x ∉ S (z i) (5*ρ)
        from fun h => hx ⟨i,h⟩)
      filter_upwards [hz] with y hy
      exact Finset.sum_eq_zero fun j _ => hy j
    rw [(he.iteratedFDeriv ℝ (l+1)).eq_of_nhds,iteratedFDeriv_zero]
    exact (norm_zero.le).trans (mul_nonneg (jet_nonneg _ _) (pow_nonneg (zero_le_one.trans hl) _))

end
end FractalPaper.Control.Phase
