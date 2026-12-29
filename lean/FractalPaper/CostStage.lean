import FractalPaper.CostSlice
import FractalPaper.SliceSupport
import FractalPaper.BandLoss
import FractalPaper.CarrierWave

/-!
# The increment of one generation on a time slice

The hypotheses of the abstract slice estimate hold for every stage of the construction: the packets
are the transported label balls, the coefficients come from the signed step, the cutoffs are the
packet bumps composed with the inverse flow, and the truncation error is global. The frequency gap
between consecutive generations absorbs the pairing and all powers of the amplitude.
-/

open MeasureTheory Set TorusEuler InnerProductSpace
open scoped InnerProductSpace Real ContDiff ENNReal

namespace FractalPaper.Cost

open Bands Handover Control Control.Seed Endpoint Endpoint.Period

noncomputable section

set_option maxHeartbeats 750000

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

local notation "q₀" => Real.log (p₀ * u)
local notation "M₀" => Parameters.M q₀

/-- The volume number `V_j = N_j ρ_j³` of a stage. -/
def stageVolume (_S : Stage p₀ u Hv W j I) : ℝ := Fintype.card I.Index * ρ p₀ u W j ^ 3

/-- The increment `U_j - U_{j-1}` in the unit chart. -/
def chartIncrement (S : Stage p₀ u Hv W j I) (t : ℝ) (x : Vec3) : Vec3 :=
  unit (2 * π) S.Y t x - unit (2 * π) S.U t x

theorem chartIncrement_data (S : Stage p₀ u Hv W j I) (ht : t ∈ Icc 0 (Parameters.T q₀ j)) :
    ContDiff ℝ ∞ (chartIncrement S t) ∧ SpatiallyPeriodic (chartIncrement S t) ∧
    (∀ x, fderiv ℝ (chartIncrement S t) x =
      fderiv ℝ (S.Y t) ((2 * π) • x) - fderiv ℝ (S.U t) ((2 * π) • x)) ∧
    ∀ x, ‖chartIncrement S t x‖ ≤ Real.exp (scaleQ p₀ u W (j + 1)) ^ (-(49 / 100 : ℝ)) := by
  have hc : 0 < 2 * π := by positivity
  have cy := atTime (unit_regular (2 * π) S.result.stage.smooth_velocity) ht
  have cu := atTime (unit_regular (2 * π) S.input.smooth) ht
  refine ⟨cy.sub cu, fun n x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [chartIncrement, unit_periodic (S.result.stage.periodic_velocity t ht) n x,
      unit_periodic (S.input.periodic t ht) n x, chartIncrement]
  · rw [show chartIncrement S t = fun x => unit (2 * π) S.Y t x - unit (2 * π) S.U t x from rfl,
      fderiv_fun_sub (cy.differentiable (by simp) x) (cu.differentiable (by simp) x),
      unit_deriv hc, unit_deriv hc]
  · change ‖(2 * π)⁻¹ • S.Y t ((2 * π) • x) - (2 * π)⁻¹ • S.U t ((2 * π) • x)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans
      (S.result.increment t ht _)
    linarith [Real.pi_gt_three]

private theorem chart_flow_data (S : Stage p₀ u Hv W j I) (ht : t ∈ Icc 0 (Parameters.T q₀ j)) :
    ContDiff ℝ ∞ (chartFlow (2 * π) S.X t 0) ∧
    ∀ x, ‖fderiv ℝ (chartFlow (2 * π) S.X t 0) x‖ ≤ M₀ j ^ (1 / 100 : ℝ) := by
  have hc : 0 < 2 * π := by positivity
  have h₀ := left_mem_Icc.mpr S.input.pos.le
  refine ⟨((unit_flow hc S.input.flow).contDiffOn_inverseLabelFlow S.input.pos
    (unit_regular (2 * π) S.input.smooth) (fun s hs => unit_periodic (S.input.periodic s hs))
      ).comp_contDiff ((contDiff_const (c := t)).prodMk contDiff_id) (fun x => ⟨ht, mem_univ x⟩),
    fun x => ?_⟩
  rw [chartFlow, unit_deriv hc]
  exact S.input.backward t ht _

theorem scale_absorb (a : Schedule p₀ u W) (j : ℕ) :
    let M := M₀ j
    let L := Real.exp (scaleQ p₀ u W j)
    let Λ := Real.exp (scaleQ p₀ u W (j + 1))
    M ^ 3 * ((M ^ 10) ^ 32 * L * M ^ (1 / 100 : ℝ) * Λ ^ (-(49 / 100 : ℝ))) ≤ ρ p₀ u W j ^ 3 ∧
    M ^ 3 * Λ ^ (-(1 / 3 : ℝ)) ≤ ρ p₀ u W j ^ 3 := by
  have hσ := a.sigma_one j
  have hcap := a.cap j
  have hQ : (400 : ℝ) ^ 3 * scaleQ p₀ u W j ≤ scaleQ p₀ u W (j + 1) := by
    rw [scaleQ_succ]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast a.degree.trans (le_scaleDeg p₀ u W j)) (zero_le_one.trans (a.q_ge j))
  dsimp only
  change Real.exp (scaleσ p₀ u j) ^ 3 * ((Real.exp (scaleσ p₀ u j) ^ 10) ^ 32 *
    Real.exp (scaleQ p₀ u W j) * Real.exp (scaleσ p₀ u j) ^ (1 / 100 : ℝ) *
      Real.exp (scaleQ p₀ u W (j + 1)) ^ (-(49 / 100 : ℝ))) ≤
      Real.exp (-(scaleQ p₀ u W j) - 320 * scaleσ p₀ u j) ^ 3 ∧
    Real.exp (scaleσ p₀ u j) ^ 3 * Real.exp (scaleQ p₀ u W (j + 1)) ^ (-(1 / 3 : ℝ)) ≤
      Real.exp (-(scaleQ p₀ u W j) - 320 * scaleσ p₀ u j) ^ 3
  simp only [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  constructor <;> linarith

/-- **Frozen model (ii) on a time slice.** One absolute constant works for every stage. -/
theorem stage_slice : ∃ C : ℝ, 0 < C ∧ ∀ {p₀ j : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels},
    Schedule p₀ u W → ∀ (S : Stage p₀ u Hv W j I) (t : ℝ),
      t ∈ Icc (Parameters.s (Real.log (p₀ * u)) (j - 1)) (Parameters.T (Real.log (p₀ * u)) j) →
      ∫ x, ‖fderiv ℝ (chartIncrement S t) x‖ ^ 2 ∂torusMeasure ≤
        C * (stageVolume S * (Carrier.width (Parameters.M (Real.log (p₀ * u)) j) *
          Parameters.M (Real.log (p₀ * u)) j ^ 2) +
            Real.exp (scaleQ p₀ u W (j + 1)) ^ (-(2 / 3 : ℝ))) := by
  classical
  refine ⟨4 * BumpCost 1 + 18, by have := BumpCost_nonneg 1; positivity, ?_⟩
  intro p₀ j u Hv W I a S t ht
  set M := Parameters.M (Real.log (p₀ * u)) j with hMdef
  set L := Real.exp (scaleQ p₀ u W j)
  set Λ := Real.exp (scaleQ p₀ u W (j + 1))
  have hb := BumpCost_nonneg 1
  have hc : 0 < 2 * π := by positivity
  have hM : Real.exp 1 ≤ M := Real.exp_le_exp.mpr (a.sigma_one j)
  have hM2 : 2 ≤ M := by linarith [Real.add_one_le_exp 1]
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hL : 1 ≤ L := Real.one_le_exp (zero_le_one.trans (a.q_ge j))
  have hΛ : 0 < Λ := Real.exp_pos _
  have ht0 : t ∈ Icc 0 (Parameters.T (Real.log (p₀ * u)) j) := ⟨S.packets.start.trans ht.1, ht.2⟩
  let z := centers (2 * π) I.z
  let r := radius (2 * π) L (M ^ 10)
  have hr : r = (2 * π)⁻¹ * ρ p₀ u W j := by rw [radius_eq]; rfl
  have hr0 : 0 < r := by rw [hr]; exact mul_pos (inv_pos.mpr hc) (radius_pos _ _ _ _)
  have hK : 1 ≤ M ^ 10 := one_le_pow₀ hM1
  have hbig : 16 ≤ L * (M ^ 10) ^ 32 := by
    have h1 : (16 : ℝ) ≤ (M ^ 10) ^ 32 := by
      rw [← pow_mul]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ M ^ 4 := by gcongr
        _ ≤ _ := pow_le_pow_right₀ hM1 (by norm_num)
    exact h1.trans (le_mul_of_one_le_left (by positivity) hL)
  have hsmall : r ≤ 1 / 16 := by
    refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀
      (by linarith [Real.pi_gt_three]))).trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) hbig
  have hinv : r⁻¹ ≤ 8 * (L * (M ^ 10) ^ 32) := by
    change ((2 * π)⁻¹ * (L * (M ^ 10) ^ 32)⁻¹)⁻¹ ≤ _
    rw [mul_inv, inv_inv, inv_inv]
    gcongr
    linarith [Real.pi_lt_four]
  have sep := chart_sep hc S.packets.sep
  obtain ⟨b⟩ := exists_bumps z (zero_lt_one.trans_le hL) hK hr0 hsmall hinv sep
  let F := chartFlow (2 * π) S.X t 0
  obtain ⟨cF, dF⟩ := chart_flow_data S ht0
  obtain ⟨hf, he, hl, hi⟩ := slice_flow S ht0
  obtain ⟨cf, pf, Df, sf⟩ := chartIncrement_data S ht0
  have ball (i : I.Index) : b.c.S i = Bumps.S (z i) r := by
    ext x; rw [b.ball, Bumps.mem]
  have hit (i : I.Index) (x : Vec3) : x ∈ F ⁻¹' Bumps.S (z i) r ↔
      (2 * π) • x ∈ S.X 0 t '' packetSet L (M ^ 10) (I.z i) :=
    (slice_packet_image hl hi (I.z i) x).symm
  have disj : Pairwise fun i k => Disjoint (Bumps.S (z i) r) (Bumps.S (z k) r) := fun i k ne =>
    Bumps.disjoint hr0 (by linarith) (sep i k ne)
  have core (i : I.Index) (x : Vec3) (hx : x ∈ F ⁻¹' Bumps.S (z i) r) : b.χ i (F x) = 1 :=
    (b.core i (F x) (by rw [ball]; exact hx)).self_of_nhds
  have other (i k : I.Index) (hk : k ≠ i) (x : Vec3) (hx : x ∈ F ⁻¹' Bumps.S (z i) r) :
      b.χ k (F x) = 0 := by
    obtain ⟨l, hl⟩ := b.localize (F x)
    have h1 : i = l := by
      by_contra hne
      have := (hl i hne).self_of_nhds
      rw [core i x hx] at this
      exact one_ne_zero this
    exact (hl k (h1 ▸ hk)).self_of_nhds
  have hχ (i : I.Index) (x : Vec3) : ‖fderiv ℝ (b.χ i ∘ F) x‖ ≤
      BumpCost 1 * (M ^ 10) ^ 32 * L * M ^ (1 / 100 : ℝ) := by
    rw [fderiv_comp x ((b.smooth i).differentiable (by simp) _) (cF.differentiable (by simp) x)]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := b.weighted 1 i 1 le_rfl (F x)
    rw [norm_iteratedFDeriv_one, mul_one, pow_one] at h1
    exact mul_le_mul h1 (dF x) (norm_nonneg _) (by positivity)
  have mass (i : I.Index) : torusMeasure (F ⁻¹' Bumps.S (z i) r) ≤
      ENNReal.ofReal (ρ p₀ u W j ^ 3) := by
    have inv (n : Fin 3 → ℤ) (x : Vec3) :
        x + latticeVector n ∈ Bumps.S (z i) r ↔ x ∈ Bumps.S (z i) r := by
      have e : toUnitTorus (x + latticeVector n) = toUnitTorus x :=
        (toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩
      simp only [Bumps.S, mem_preimage, e]
    rw [FractalPaper.Domain.periodic_preimage_measurable hf he (Bumps.closed _ _).measurableSet inv,
      hr]
    exact slice_ball_mass (z i) (radius_pos p₀ u W j)
  have main := slice_energy (ι := I.Index) (f := chartIncrement S t) (cf.of_le (by simp)) pf
    (E := fun i => F ⁻¹' Bumps.S (z i) r)
    (fun i => (Bumps.closed _ _).measurableSet.preimage hf.measurable)
    (η := fun i => b.χ i ∘ F) (fun i => ((b.smooth i).comp cF).of_le (by simp))
    (fun i n x => by simp only [Function.comp_apply]; rw [show F (x + latticeVector n) = _ from
      he n x, b.periodic i n]) (fun i x => b.unit i _) core other
    (a := fun i => S.a i t) (k := fun i => S.k i t) (m := 2 * M)
    (β := Λ ^ (-(49 / 100 : ℝ))) (G := BumpCost 1 * (M ^ 10) ^ 32 * L * M ^ (1 / 100 : ℝ))
    (r := Λ ^ (-(1 / 3 : ℝ))) (ε := M ^ (-100 : ℝ)) (δ := 1 / 2 * M ^ (-4 : ℝ))
    (v := ρ p₀ u W j ^ 3) (by positivity) (by positivity)
    (by have := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num : (-4 : ℝ) ≤ 0); linarith)
    (by positivity) (pow_nonneg (radius_pos p₀ u W j).le 3) (by positivity) sf hχ
    (fun i => S.packets.coupled.product i t ht) ?_ ?_ mass
  · have hw : Carrier.width M = M ^ (-4 : ℝ) := rfl
    obtain ⟨h1, h2⟩ := scale_absorb a j
    change M ^ 3 * ((M ^ 10) ^ 32 * L * M ^ (1 / 100 : ℝ) * Λ ^ (-(49 / 100 : ℝ))) ≤ _ at h1
    change M ^ 3 * Λ ^ (-(1 / 3 : ℝ)) ≤ _ at h2
    have hv : 0 ≤ ρ p₀ u W j ^ 3 := pow_nonneg (radius_pos p₀ u W j).le 3
    have p4 : M ^ (-4 : ℝ) = (M ^ 4)⁻¹ := by rw [Real.rpow_neg hM0.le]; norm_num
    have p100 : M ^ (-100 : ℝ) ≤ (M ^ 4)⁻¹ := by
      rw [← p4]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have p100' : 0 < M ^ (-100 : ℝ) := by positivity
    have e2 : (Λ ^ (-(1 / 3 : ℝ))) ^ 2 = Λ ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hΛ.le]; norm_num
    have pair : 2 * (2 * M) * (BumpCost 1 * (M ^ 10) ^ 32 * L * M ^ (1 / 100 : ℝ) *
        Λ ^ (-(49 / 100 : ℝ)) + Λ ^ (-(1 / 3 : ℝ))) ≤
          4 * (BumpCost 1 + 1) * (ρ p₀ u W j ^ 3 * (M ^ 2)⁻¹) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hb
      calc _ = 4 * (BumpCost 1 * (M ^ 3 * ((M ^ 10) ^ 32 * L * M ^ (1 / 100 : ℝ) *
              Λ ^ (-(49 / 100 : ℝ)))) + M ^ 3 * Λ ^ (-(1 / 3 : ℝ))) * (M ^ 2)⁻¹ := by
            field_simp
            norm_num
        _ ≤ 4 * (BumpCost 1 * ρ p₀ u W j ^ 3 + ρ p₀ u W j ^ 3) * (M ^ 2)⁻¹ := by gcongr
        _ = _ := by ring
    have rest : 2 * (2 * M) * M ^ (-100 : ℝ) + 4 * (2 * M) ^ 2 * (1 / 2 * M ^ (-4 : ℝ)) +
        2 * (M ^ (-100 : ℝ)) ^ 2 ≤ 14 * (M ^ 2)⁻¹ := by
      have h3 : M * M ^ (-100 : ℝ) ≤ (M ^ 2)⁻¹ := by
        calc _ ≤ M * (M ^ 4)⁻¹ := by gcongr
          _ = (M ^ 3)⁻¹ := by field_simp
          _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hM1 (by norm_num))
      have h4 : (M ^ (-100 : ℝ)) ^ 2 ≤ (M ^ 2)⁻¹ := by
        rw [sq]
        refine (mul_le_mul_of_nonneg_right ?_ p100'.le).trans h3
        exact p100.trans ((inv_le_one_of_one_le₀ (one_le_pow₀ hM1)).trans hM1)
      have h5 : 4 * (2 * M) ^ 2 * (1 / 2 * M ^ (-4 : ℝ)) = 8 * (M ^ 2)⁻¹ := by
        rw [p4]; field_simp; ring
      linarith
    rw [e2] at main
    refine main.trans ?_
    have hwid : Carrier.width M * M ^ 2 = (M ^ 2)⁻¹ := by rw [hw, p4]; field_simp
    rw [hwid, stageVolume]
    have hn : (0 : ℝ) ≤ Fintype.card I.Index := Nat.cast_nonneg _
    have packet := add_le_add pair (mul_le_mul_of_nonneg_right rest hv)
    have hR : 0 ≤ Λ ^ (-(2 / 3 : ℝ)) := by positivity
    calc _ ≤ Fintype.card I.Index * (4 * (BumpCost 1 + 1) * (ρ p₀ u W j ^ 3 * (M ^ 2)⁻¹) +
            14 * (M ^ 2)⁻¹ * ρ p₀ u W j ^ 3) + Λ ^ (-(2 / 3 : ℝ)) := by gcongr
      _ = (4 * BumpCost 1 + 18) * (Fintype.card I.Index * ρ p₀ u W j ^ 3 * (M ^ 2)⁻¹) +
            Λ ^ (-(2 / 3 : ℝ)) := by ring
      _ ≤ _ := by
        rw [mul_add]
        gcongr
        exact le_mul_of_one_le_left hR (by linarith)
  · intro i x hx
    rw [Df x]
    rcases S.lock.signed t ht0 ((2 * π) • x) with h | ⟨k, c, _, hk, hc', err⟩
    · exact Or.inl h
    · have hik : k = i := by
        by_contra hne
        exact disjoint_left.mp (disj hne) ((hit k x).mpr hk) hx
      subst hik
      exact Or.inr ⟨c, by rwa [← neg_mul], err⟩
  · intro x hx
    have cy := atTime S.result.stage.smooth_velocity ht0
    have cu := atTime S.input.smooth ht0
    have h := S.grad t ht0 ((2 * π) • x)
    rw [fderiv_sub (cy.differentiable (by simp) _) (cu.differentiable (by simp) _), ← Df x] at h
    refine h.trans (add_le_of_nonpos_left (le_of_eq ?_))
    refine mul_eq_zero_of_right _ ?_
    split
    · rfl
    · exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hk => hx i ((hit i x).mpr hk)) _

end

end FractalPaper.Cost
