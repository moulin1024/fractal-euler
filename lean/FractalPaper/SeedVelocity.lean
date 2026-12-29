import FractalPaper.SeedInitialJet
import FractalPaper.SeedPropagation
import TorusEuler.CoframeDerivativeBounds

/-! Propagate the label jets of the seed in the fixed plane, then
lift them back to physical space. Stability and the initial jet bound
are both localized to the closed support of the same packet. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace Topology

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch

set_option maxHeartbeats 1500000

variable {ι : Type*} {L K H T τ h ρ : ℝ} {U V : Velocity} {X : ℝ → Velocity}
variable {o : ι → Vec3} {κ a : ι → ℝ → Vec3}

def coordPrice (m : ℕ) (K : ℝ) :=
  linearODEWordFactor (propCost K * |genCost m K (initialCost m K)|) m *
    (propCost K * initialPrice m K)

def velocityPrice (m : ℕ) (K : ℝ) :=
  2^m * |liftCost m K (initialCost m K)| * coordPrice m K

private theorem prop_nonneg (hk : 1 ≤ K) : 0 ≤ propCost K := by
  have := zero_lt_one.trans_le hk
  unfold propCost
  positivity

theorem coordPrice_nonneg (m : ℕ) (hk : 1 ≤ K) : 0 ≤ coordPrice m K :=
  mul_nonneg (linearODEWordFactor_nonneg (mul_nonneg (prop_nonneg hk) (abs_nonneg _)) m)
    (mul_nonneg (prop_nonneg hk) (initialPrice_nonneg m hk))

theorem velocityPrice_nonneg (m : ℕ) (hk : 1 ≤ K) : 0 ≤ velocityPrice m K :=
  mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (coordPrice_nonneg m hk)

theorem coordPrice_growth (m : ℕ) : PolyGrowth (coordPrice m) := by
  have hp : PolyGrowth propCost := (PolyGrowth.const (Real.exp 1)).mul
    ((PolyGrowth.id.mul ((PolyGrowth.const 4).mul (PolyGrowth.id.pow 5))).mul PolyGrowth.id)
  exact (factor_growth m (hp.mul (absolute_growth (gen_growth m (initial_growth m))))).mul
    (hp.mul (initialPrice_growth m))

theorem velocityPrice_growth (m : ℕ) : PolyGrowth (velocityPrice m) :=
  ((PolyGrowth.const (2^m)).mul (absolute_growth (lift_growth m (initial_growth m)))).mul
    (coordPrice_growth m)

variable (u : Launch L K H T U X 0 o τ h ρ κ a) [Fintype ι]
variable (orb : Polarization.Orbit u.d u.seed u.b.c τ V)
include orb

theorem coordinate (ht : τ < T) (hr : 0 < ρ) (hs : ρ ≤ 1/16)
    (hi : ρ⁻¹ ≤ 8*(L*K^32)) (m : ℕ) (j : ι) :
    ∀ t ∈ Icc τ T, ∀ n ≤ m, ∀ x ∈ u.b.c.S j,
    ‖iteratedFDeriv ℝ n (coords u V t) x‖ ≤ (coordPrice m K * h)*‖a j t‖*L^n := by
  have ref := reference_of_background u.d (o j) u.start.1 (u.waves.covector j)
    (u.waves.wave j) (u.waves.orthogonal j) (u.waves.lower j) (u.waves.upper j)
    (u.waves.pos j) (u.waves.ratio j)
  obtain ⟨δ,cont,der⟩ := beta_derivative u.start.1 ref
  have he := (u.prepared.germ j _ (u.b.center j)).self_of_nhds
  have hi₀ : h • u.d.osc.covector 0 (o j) = (F X τ (o j)).adjoint (κ j τ) := by
    rw [he,smul_inv_smul₀ u.positive.ne']
    rfl
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left u.start.1
  let A := Initial.Budget.generator u.i
  have cg : Regular T A :=
    (u.i.smooth_read.clm_comp (u.d.osc.strain_smooth.clm_comp u.i.smooth_lift)).const_smul (-2)
  have ca : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc τ T ×ˢ univ) :=
    cg.mono (prod_mono sub Subset.rfl)
  let C := genCost m K (initialCost m K)
  have hc : 0 ≤ C := ((u.prepared.budget m).gen u.positive u.start).nonneg
  have hk := prop_nonneg u.d.bg.size
  have hb := mul_nonneg (initialPrice_nonneg m u.d.bg.size) u.positive.le
  have hw := propagate m (S := u.b.c.S j) (g := fun t => ‖a j t‖)
    ht u.d.bg.freq hk hc hb ca (smooth u orb) (ode u orb) (u.waves.pos j) der cont
    (fun x hx =>
      u.i.near_packet u.start.1 u.positive (u.prepared.J _) (u.prepared.R _) ref hi₀
        u.threshold (u.prepared.equal j x hx).1 (u.prepared.equal j x hx).2
        (((u.prepared.germ j x hx).self_of_nhds).trans he.symm) (by
          obtain ⟨n,hn⟩ := (u.b.ball j x).mp hx
          exact ⟨n,hn.trans u.small⟩))
    (initial u orb hr hs hi m j)
    (fun n hn _ x _ _ ht' => ((u.prepared.budget m).gen u.positive (sub ht')) n hn x)
  have hf := linearODEWordFactor_mono (mul_nonneg (mul_nonneg hk (sub_nonneg.mpr ht.le)) hc)
    (mul_le_mul (mul_le_of_le_one_right hk ref.duration) (le_abs_self C) hc hk) m
  have hl := zero_le_one.trans u.d.bg.freq
  intro t ht' n hn x hx
  refine (hw n hn x hx t ht').trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf (mul_nonneg hk hb)) (norm_nonneg _)) (pow_nonneg hl n)).trans_eq ?_
  unfold coordPrice C
  ring

theorem velocity (ht : τ < T) (hr : 0 < ρ) (hs : ρ ≤ 1/16)
    (hi : ρ⁻¹ ≤ 8*(L*K^32)) (m : ℕ) (j : ι) :
    ∀ t ∈ Icc τ T, ∀ n ≤ m, ∀ x ∈ u.b.c.S j,
    ‖iteratedFDeriv ℝ n (V t) x‖ ≤ (velocityPrice m K * h)*‖a j t‖*L^n := by
  intro t ht' n hn x hx
  have sub : Icc τ T ⊆ Icc 0 T := Icc_subset_Icc_left u.start.1
  have hl := zero_le_one.trans u.d.bg.freq
  have w := ((u.prepared.budget m).lift (sub ht')).mono hl (le_abs_self _)
  have cw := atTime u.i.smooth_lift (sub ht')
  have cv := contDiff_slice_on_closedSlab (smooth u orb) ht'
  have hv := coordinate u orb ht hr hs hi m j t ht'
  have hp := norm_iteratedFDeriv_bilinear_scaled_le
    (ContinuousLinearMap.id ℝ (Two →L[ℝ] Vec3))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp)
    (n := n) (p := 1) (q := 0) (r := 0) (D := L)
    (C₁ := |liftCost m K (initialCost m K)|) (C₂ := coordPrice m K * h * ‖a j t‖)
    (cw.of_le (by simp)) (cv.of_le (by simp)) x
    (fun i hi => by simpa using w i (hi.trans hn) x)
    (fun i hi => by simpa using hv i (hi.trans hn) x hx)
  rw [show V t = (fun y => u.i.lift t y (coords u V t y)) from
    funext fun y => (lift u orb y t ht').symm]
  have hc := coordPrice_nonneg m u.d.bg.size
  have hh := u.positive
  refine hp.trans ?_
  simp only [one_mul,add_zero]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (by positivity)) (pow_nonneg hl n)).trans_eq ?_
  unfold velocityPrice
  ring

end
end FractalPaper.Control.Seed
