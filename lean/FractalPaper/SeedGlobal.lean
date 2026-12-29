import FractalPaper.SeedScalar

/-! Uniform spatial bounds for the switched seed. The argument uses the
packet estimates at every boundary point and vanishing germs elsewhere,
so the cost is independent of the number of packets. -/

open Set Filter TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 1000000

variable {ι : Type*} {L K H T τ h ρ : ℝ} {U V : Velocity} {X : ℝ → Velocity}
variable {o : ι → Vec3} {κ a : ι → ℝ → Vec3}

def globalPrice (K : ℝ) := (velocityPrice 2 K + scalarPrice 2 K) * K

theorem globalPrice_nonneg (hk : 1 ≤ K) : 0 ≤ globalPrice K :=
  mul_nonneg (add_nonneg (velocityPrice_nonneg 2 hk) (scalarPrice_nonneg 2 hk))
    (zero_le_one.trans hk)

theorem globalPrice_growth : PolyGrowth globalPrice :=
  ((velocityPrice_growth 2).add (scalarPrice_growth 2)).mul PolyGrowth.id

variable (u : Launch L K H T U X 0 o τ h ρ κ a) [Fintype ι]
variable (orb : Polarization.Orbit u.d u.seed u.b.c τ V)
include orb

theorem globalJets (ht : τ < T) (hr : 0 < ρ) (hs : ρ ≤ 1/16)
    (hi : ρ⁻¹ ≤ 8*(L*K^32)) {χ : ℝ → ℝ} (sw : Polarization.Switch τ χ)
    (hχ : ∀ t ∈ Icc τ T, |χ t| ≤ 1) (t : ℝ) (ht' : t ∈ Icc 0 T) :
    Weighted 2 L (globalPrice K * h) (fun x => χ t • V t x) ∧
    Weighted 2 L (globalPrice K * h^2) (Polarization.scalar u.d (fun t x => χ t • V t x) t) := by
  let A : Velocity := fun s x => χ s • V s x
  suffices both : ∀ n ≤ 2, ∀ x : Vec3,
      ‖iteratedFDeriv ℝ n (A t) x‖ ≤ globalPrice K * h * L^n ∧
      ‖iteratedFDeriv ℝ n (Polarization.scalar u.d A t) x‖ ≤ globalPrice K * h^2 * L^n from
    ⟨fun n hn x => (both n hn x).1, fun n hn x => (both n hn x).2⟩
  intro n hn x
  have hh := u.positive
  have hl := zero_le_one.trans u.d.bg.freq
  have hk := u.d.bg.size
  by_cases hx : τ ≤ t ∧ x ∈ ⋃ j, u.b.c.S j
  · have ha : t ∈ Icc τ T := ⟨hx.1,ht'.2⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx.2
    have hv := velocityPrice_nonneg 2 hk
    have hp := scalarPrice_nonneg 2 hk
    have price {b c : ℝ} (hb : b ≤ velocityPrice 2 K + scalarPrice 2 K) (hc : 0 ≤ c) :
        b * c * ‖a j t‖ * L^n ≤ globalPrice K * c * L^n := by
      rw [mul_right_comm b, globalPrice]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hb (u.peak j t ha) (norm_nonneg _) (add_nonneg hv hp)) hc) (pow_nonneg hl n)
    constructor
    · have cv := contDiff_slice_on_closedSlab orb.smooth ha
      change ‖iteratedFDeriv ℝ n (χ t • V t) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (cv.contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ t ha)).trans
        ((velocity u orb ht hr hs hi 2 j t ha n hn x hj).trans
          (price (le_add_of_nonneg_right hp) hh.le))
    · exact (scalarJet u orb ht hr hs hi hχ 2 j t ha n hn x hj).trans
        (price (le_add_of_nonneg_left hv) (sq_nonneg _))
  have hz : A t =ᶠ[𝓝 x] 0 := by
    by_cases hτ : τ ≤ t
    · have ho := (isClosed_iUnion_of_finite u.b.c.closed).isOpen_compl
      filter_upwards [ho.mem_nhds (fun hy => hx ⟨hτ,hy⟩)] with y hy
      simp only [A, orb.support t ht' y hy, smul_zero, Pi.zero_apply]
    · have hf := sw.flat.resolve_left (fun e => hτ (e ▸ ht'.1))
      exact Eventually.of_forall fun y => by simp [A,hf t (le_of_not_ge hτ)]
  have hq : Polarization.scalar u.d A t =ᶠ[𝓝 x] 0 := by
    filter_upwards [hz] with y hy
    simp [Polarization.scalar,hy]
  have hg := globalPrice_nonneg hk
  rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds, (hq.iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_zero, iteratedFDeriv_zero, Pi.zero_apply, Pi.zero_apply, norm_zero, norm_zero]
  constructor <;> positivity

end
end FractalPaper.Control.Seed
