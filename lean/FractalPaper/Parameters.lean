import FractalPaper.PrefixHandover
import FractalPaper.CantorTower
import FractalPaper.DecoupledTower

/-!
# Finite handover prefixes and the common time schedule

The tower is indexed as in CantorTower, so scaleQ 0 is Q_{-1} and
scaleQ (j+3) is the paper's Q_{j+2}.
-/

open Filter Topology

namespace FractalPaper.Parameters
noncomputable section

/-- Only indices through j are inspected. Positivity follows from the
initial value and the lower bound on each ratio. -/
theorem finite_cubic {q : ℝ} {κ : ℕ → ℝ} {j : ℕ}
    (h0 : κ 0 = Real.exp (-(q^2)))
    (hs : ∀ i < j, (delayD i) ^ (-(2:ℤ)) ≤ κ (i+1) / κ i ∧
        κ (i+1) / κ i ≤ 3 * (delayD i) ^ (-(2:ℤ))) :
    0 < κ j ∧ q^2 + 1/3 * (j:ℝ)^3 ≤ Real.log (κ j)⁻¹ ∧
      Real.log (κ j)⁻¹ ≤ q^2 + 2 * (j:ℝ) * ((j+3:ℕ):ℝ)^2 := by
  let r := fun i => if i < j then κ (i+1) / κ i else (delayD i) ^ (-(2:ℤ))
  let x : ℕ → ℝ := Nat.rec (κ 0) (fun i y => y * r i)
  have hr : ∀ i, (delayD i) ^ (-(2:ℤ)) ≤ r i ∧ r i ≤ 3 * (delayD i) ^ (-(2:ℤ)) := by
    intro i
    unfold r
    split_ifs with h
    · exact hs i h
    · have hD := delayD_pos i
      exact ⟨le_rfl, by linarith [show 0 < (delayD i) ^ (-(2:ℤ)) by positivity]⟩
  have hx : ∀ i, 0 < x i := by
    intro i
    induction i with
    | zero => exact (Real.exp_pos _).trans_eq h0.symm
    | succ i ih =>
      have hD := delayD_pos i
      exact mul_pos ih (lt_of_lt_of_le (by positivity) (hr i).1)
  have hxstep : ∀ i, x (i+1) / x i = r i := fun i => mul_div_cancel_left₀ _ (hx i).ne'
  have he : ∀ i ≤ j, x i = κ i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := ih (by omega)
      change x i * r i = κ (i+1)
      unfold r
      rw [ite_eq_left (by omega), ← he, mul_div_cancel₀ _ (hx i).ne']
  have hb := prefix_kappa_cubic_bounds hx h0
    (fun i => (hxstep i).symm ▸ (hr i).1) (fun i => (hxstep i).symm ▸ (hr i).2) j
  rw [← he j le_rfl]
  exact ⟨hx j, hb⟩

def sigma (q : ℝ) (j : ℕ) := q^3 * (400:ℝ)^j
def M (q : ℝ) (j : ℕ) := Real.exp (sigma q j)
def c₁ := 2 * Real.exp (-(1/8)) / Real.sqrt 13

/-- The extra factor two in the revised first inequality of F3. -/
lemma doubled_delay {q k : ℝ} {j : ℕ} (hq : 1000000 ≤ q) (hk : 0 < k)
    (hl : q^2 + 1/3 * (j:ℝ)^3 ≤ Real.log k⁻¹)
    (hu : Real.log k⁻¹ ≤ q^2 + 2 * (j:ℝ) * ((j+3:ℕ):ℝ)^2) :
    2 + 2 * delayD j / k ≤ M q j ^ (1/10000 : ℝ) := by
  have hki : 1 ≤ k⁻¹ := (Real.log_nonneg_iff (by positivity)).mp
    (le_trans (by positivity) hl)
  have hd : 1 ≤ delayD j := Real.one_le_exp (by positivity)
  have hbase := one_le_mul_of_one_le_of_one_le hd hki
  calc
    _ ≤ 4 * (delayD j * k⁻¹) := by rw [div_eq_mul_inv]; linarith
    _ = Real.exp (Real.log 4 + ((j+3:ℕ):ℝ)^2 + Real.log k⁻¹) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by positivity)]
      unfold delayD
      ring
    _ ≤ _ := by
      unfold M sigma
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.exp_le_exp]
      have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      have hc := cube_le_27_mul_400_pow j
      have h400 : (1:ℝ) ≤ 400^j := one_le_pow₀ (by norm_num)
      have hj : ((j+3:ℕ):ℝ)^2 + 2*(j:ℝ)*((j+3:ℕ):ℝ)^2 ≤ 3*((j+3:ℕ):ℝ)^3 := by
        push_cast
        nlinarith [show 0 ≤ (j:ℝ)^3 by positivity]
      have h1 : q^2 ≤ q^3 * 400^j / 20000 := by
        have h : q^2 ≤ q^3 / 20000 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h400 (show 0 ≤ q^3 by positivity)]
      have h2 : 3 + 81 * (400:ℝ)^j ≤ q^3 * 400^j / 20000 := by
        have h : 84 * 20000 ≤ q^3 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (400:ℝ)^j)]
      linarith

/-- Logarithmic comparison with the two-generation look-ahead. -/
lemma entrance {q k Q : ℝ} {j : ℕ} (hq : 1000000 ≤ q) (hk : 0 < k) (hQ : 0 < Q)
    (hl : q^2 + 1/3 * (j:ℝ)^3 ≤ Real.log k⁻¹)
    (hlog : Real.log Q ≤ q + (j+2:ℝ) * (q + j + 2)) :
    100 * Q ≤ c₁ / Real.sqrt k := by
  have hc : 0 < c₁ := by unfold c₁; positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by norm_num) hQ.ne', Real.log_div hc.ne' (by positivity), Real.log_sqrt hk.le]
  unfold c₁
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)]
  rw [Real.log_inv] at hl
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 13)
  have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h4 : 0 ≤ ((j:ℝ)+12)*((j:ℝ)-18)^2 := by positivity
  have h5 : 0 ≤ q * (q-1000000) := mul_nonneg (by linarith) (by linarith)
  linarith [sq_nonneg (q-4*(j:ℝ)), sq_nonneg (j:ℝ), Nat.cast_nonneg (α := ℝ) j]

/-- Each increment of the degree is at most one. A quadratic envelope
for log Q suffices since the reciprocal kappa has a cubic logarithm. -/
theorem log_scaleQ_bound {p₀ : ℕ} {Qi : ℝ} (W : ℕ → ℝ)
    (hp : 2 ≤ p₀) (hQi : 1 ≤ Qi) (j : ℕ) :
    let q := Real.log (p₀ * Qi)
    Real.log (scaleQ p₀ Qi W (j+1)) ≤ q + (j:ℝ) * (q+j) := by
  let q := Real.log (p₀ * Qi)
  have hQi0 := one_pos.trans_le hQi
  have hp0 : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have hd : ∀ i, (1:ℝ) ≤ scaleDeg p₀ Qi W i := fun i =>
    by exact_mod_cast (show 1 ≤ scaleDeg p₀ Qi W i from
      (show 1 ≤ p₀ by omega).trans (le_scaleDeg p₀ Qi W i))
  have hl : ∀ i, Real.log (scaleDeg p₀ Qi W i) ≤ q + i := by
    intro i
    induction i with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact Real.log_le_log hp0 (le_mul_of_one_le_right hp0.le hQi)
    | succ i ih =>
      have hd' := one_pos.trans_le (hd i)
      have hs : (scaleDeg p₀ Qi W (i+1) : ℝ) ≤ 2 * scaleDeg p₀ Qi W i := by
        rw [scaleDeg_succ]
        split_ifs <;> push_cast <;> linarith [hd i]
      have h := Real.log_le_log (one_pos.trans_le (hd _)) hs
      rw [Real.log_mul (by norm_num) hd'.ne'] at h
      push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change Real.log (scaleQ p₀ Qi W (j+1)) ≤ q + (j:ℝ) * (q+j)
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact le_rfl
  | succ j ih =>
    have hpos := hQi0.trans_le (le_scaleQ' (W := W) hp hQi0 (j+1))
    rw [scaleQ_succ, Real.log_mul (one_pos.trans_le (hd _)).ne' hpos.ne']
    have h := hl (j+1)
    push_cast at h ⊢
    linarith

/-- Both estimates of F3 for every finite handover prefix. -/
theorem F3 {p₀ : ℕ} {Qi q : ℝ} (W : ℕ → ℝ) (hp : 2 ≤ p₀) (hQi : 1 ≤ Qi)
    (hqdef : q = Real.log (p₀ * Qi)) (hq : 1000000 ≤ q) {κ : ℕ → ℝ} {j : ℕ}
    (h0 : κ 0 = Real.exp (-(q^2)))
    (hs : ∀ i < j, (delayD i) ^ (-(2:ℤ)) ≤ κ (i+1) / κ i ∧
        κ (i+1) / κ i ≤ 3 * (delayD i) ^ (-(2:ℤ))) :
    2 + 2 * delayD j / κ j ≤ M q j ^ (1/10000 : ℝ) ∧
      100 * scaleQ p₀ Qi W (j+3) ≤ c₁ / Real.sqrt (κ j) := by
  obtain ⟨hk, hl, hu⟩ := finite_cubic h0 hs
  have hi := one_pos.trans_le hQi
  refine ⟨doubled_delay hq hk hl hu,
    entrance hq hk (hi.trans_le (le_scaleQ' hp hi _)) hl ?_⟩
  have h := log_scaleQ_bound W hp hQi (j+2)
  dsimp only at h
  rw [← hqdef] at h
  push_cast at h
  simpa only [add_assoc] using h

/-! The common reference schedule. -/

def refK (q : ℝ) : ℕ → ℝ
  | 0 => Real.exp (-(q^2))
  | j+1 => 2 * refK q j / delayD j ^ 2

def Ω (q : ℝ) (j : ℕ) := Real.sqrt (2 * M q j)

def s (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => s q j + delayD j / (refK q j * Ω q j)

def T (q : ℝ) (j : ℕ) := s q j + M q j ^ (-(1/4) : ℝ)

lemma refK_pos (q : ℝ) (j : ℕ) : 0 < refK q j := by
  induction j with
  | zero => exact Real.exp_pos _
  | succ j ih =>
    rw [refK]
    have := delayD_pos j
    positivity

lemma refK_step (q : ℝ) (i : ℕ) :
    (delayD i) ^ (-(2:ℤ)) ≤ refK q (i+1) / refK q i ∧
      refK q (i+1) / refK q i ≤ 3 * (delayD i) ^ (-(2:ℤ)) := by
  have hd := delayD_pos i
  have hk := refK_pos q i
  have he : refK q (i+1) / refK q i = 2 * (delayD i) ^ (-(2:ℤ)) := by
    rw [refK, zpow_neg, show (2:ℤ) = (2:ℕ) from rfl, zpow_natCast]
    field_simp
  rw [he]
  have h : 0 < (delayD i) ^ (-(2:ℤ)) := by positivity
  constructor <;> linarith

lemma Ω_pos (q : ℝ) (j : ℕ) : 0 < Ω q j := by unfold Ω M; positivity

lemma T_eq (q : ℝ) (j : ℕ) : T q j = s q j + Real.exp (-(sigma q j / 4)) := by
  unfold T M
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  ring_nf

theorem increment {q : ℝ} (hq : 1000000 ≤ q) (j : ℕ) :
    (Ω q j)⁻¹ < s q (j+1) - s q j ∧
    s q (j+1) - s q j ≤ Real.exp (sigma q j / 10000 - sigma q j / 2) := by
  obtain ⟨hk, hl, hu⟩ := finite_cubic (κ := refK q) (j := j) (q := q) rfl
    (fun i _ => refK_step q i)
  have hfirst := doubled_delay hq hk hl hu
  unfold M at hfirst
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at hfirst
  have hki : 1 ≤ (refK q j)⁻¹ := (Real.log_nonneg_iff (by positivity)).mp
    (le_trans (by positivity) hl)
  have hd : 1 < delayD j := Real.one_lt_exp_iff.mpr (by positivity)
  have hbase : 1 < delayD j / refK q j := by
    rw [div_eq_mul_inv]
    exact hd.trans_le (le_mul_of_one_le_right (delayD_pos _).le hki)
  have hΩ : Real.exp (sigma q j / 2) ≤ Ω q j := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (by unfold M; linarith [Real.exp_pos (sigma q j)])
  rw [s, add_sub_cancel_left, ← div_div]
  constructor
  · rw [← one_div]
    exact div_lt_div_of_pos_right hbase (Ω_pos q j)
  · rw [Real.exp_sub]
    refine div_le_div₀ (Real.exp_pos _).le ?_ (Real.exp_pos _) hΩ
    rw [mul_div_assoc, show sigma q j * (1/10000) = sigma q j / 10000 by ring] at hfirst
    linarith

theorem nested {q : ℝ} (hq : 1000000 ≤ q) (j : ℕ) :
    s q j + (Ω q j)⁻¹ < s q (j+1) ∧ s q (j+1) < T q (j+1) ∧ T q (j+1) < T q j := by
  obtain ⟨h1, h2⟩ := increment hq j
  have hσ : 100 ≤ sigma q j := by
    have h : 100 ≤ q^3 := (show (100:ℝ) ≤ 1000000^3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hq 3)
    exact h.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num)))
  have he : sigma q (j+1) = 400 * sigma q j := by unfold sigma; rw [pow_succ]; ring
  have h3 : Real.exp (-(sigma q (j+1)/4)) ≤
      Real.exp (sigma q j / 10000 - sigma q j / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have h4 : 2 * Real.exp (sigma q j / 10000 - sigma q j / 2) < Real.exp (-(sigma q j / 4)) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num)
      (by positivity), Real.log_exp, Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [T_eq, T_eq]
  exact ⟨by linarith, by linarith [Real.exp_pos (-(sigma q (j+1) / 4))], by linarith⟩

/-- The two schedules strictly bracket the same positive terminal time. -/
theorem common_limit {q : ℝ} (hq : 1000000 ≤ q) :
    ∃ t : ℝ, 0 < t ∧ Tendsto (s q) atTop (𝓝 t) ∧ Tendsto (T q) atTop (𝓝 t) ∧
      ∀ j, s q j < t ∧ t < T q j := by
  have hsm : StrictMono (s q) := strictMono_nat_of_lt_succ fun j => by
    linarith [(nested hq j).1, inv_pos.mpr (Ω_pos q j)]
  have htm : StrictAnti (T q) := strictAnti_nat_of_succ_lt fun j => (nested hq j).2.2
  have hb : BddAbove (Set.range (s q)) := by
    refine ⟨T q 0, ?_⟩
    rintro _ ⟨j, rfl⟩
    refine le_trans ?_ (htm.antitone (Nat.zero_le j))
    rw [T_eq]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hs := tendsto_atTop_ciSup hsm.monotone hb
  have hσ : Tendsto (sigma q) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 400)).const_mul_atTop
      (by have h : 0 < q := by linarith
          exact pow_pos h 3)
  have he : Tendsto (fun j => Real.exp (-(sigma q j / 4))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hσ.atTop_div_const (by norm_num)))
  have ht : Tendsto (T q) atTop (𝓝 (⨆ i, s q i)) := by
    have h := hs.add he
    rw [add_zero] at h
    exact h.congr fun j => (T_eq q j).symm
  have hl : ∀ j, s q j < ⨆ i, s q i := fun j =>
    (hsm (Nat.lt_succ_self j)).trans_le (hsm.monotone.ge_of_tendsto hs _)
  exact ⟨_, hl 0, hs, ht, fun j => ⟨hl j,
    (htm.antitone.le_of_tendsto ht (j+1)).trans_lt (htm (Nat.lt_succ_self j))⟩⟩

/-- F4 on each individual tower. -/
theorem F4_fixed {p₀ : ℕ} {Qi : ℝ} (W : ℕ → ℝ) (hp : 2 ≤ p₀) (hQi : 1 ≤ Qi) :
    SuperPolyDominates (scaleσ p₀ Qi) (scaleQ p₀ Qi W) := by
  have hp0 : (2:ℝ) ≤ p₀ := by exact_mod_cast hp
  have hlog : 0 < Real.log (p₀ * Qi) := Real.log_pos (by nlinarith)
  refine decoupled_tower_superPolyDominates (p := fun j => scaleDeg p₀ Qi W j)
    (by unfold scaleσ; positivity) (one_pos.trans_le hQi)
    (fun j => by exact_mod_cast (show 0 < scaleDeg p₀ Qi W j from
      (show 0 < p₀ by omega).trans_le (le_scaleDeg p₀ Qi W j))) ?_
    (scaleQ_succ p₀ Qi W) (tendsto_natCast_atTop_atTop.comp
      (scaleDeg_tendsto hp (one_pos.trans_le hQi)))
  intro j
  unfold scaleσ
  rw [pow_succ]
  ring

lemma fixed_index_limit {p₀ : ℕ} (hp : 2 ≤ p₀) (γ : ℝ) (m : ℕ) :
    Tendsto (fun Qi => (scaleσ p₀ Qi m)^γ / Qi) atTop (𝓝 0) := by
  have hp0 : (2:ℝ) ≤ p₀ := by exact_mod_cast hp
  have hp1 : (0:ℝ) < p₀ := by linarith
  have ht := (isLittleO_log_rpow_rpow_atTop ((3:ℕ) * γ)
    (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have he := (ht.comp (tendsto_id.const_mul_atTop hp1)).mul_const
    ((p₀:ℝ) * ((400:ℝ)^m)^γ)
  rw [zero_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with Qi hi
  have hlog : 0 ≤ Real.log (p₀ * Qi) := Real.log_nonneg (by nlinarith)
  simp only [Function.comp_apply, id_eq, Real.rpow_one, scaleσ, Real.rpow_natCast_mul hlog]
  have hi0 := one_pos.trans_le hi
  field_simp
  exact (Real.mul_rpow (pow_nonneg hlog 3) (by positivity)).symm

lemma finite_ramp {p₀ : ℕ} {Qi : ℝ} {W : ℕ → ℝ} {m : ℕ}
    (hp : 2 ≤ p₀) (hQi : 1 ≤ Qi) (hW : Monotone W) (hlarge : W (p₀ + m) ≤ Qi) :
    ∀ j ≤ m, scaleDeg p₀ Qi W j = p₀ + j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scaleDeg_succ, ih (by omega)]
    have h : W (p₀ + j + 1) ≤ scaleQ p₀ Qi W (j+1) :=
      (hW (by omega : p₀ + j + 1 ≤ p₀ + m)).trans
        (hlarge.trans (le_scaleQ' hp (one_pos.trans_le hQi) _))
    rw [ite_eq_left h, Nat.add_assoc]

/-- F4 uniformly in all generations as the external parameter grows,
in epsilon form. Monotonicity of W is the only threshold property used. -/
theorem F4_uniform {p₀ : ℕ} {W : ℕ → ℝ} (hp : 2 ≤ p₀) (hW : Monotone W)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ Qi : ℝ in atTop, ∀ j, (scaleσ p₀ Qi j)^γ / scaleQ p₀ Qi W j < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((400:ℝ)^γ)
  filter_upwards [(fixed_index_limit hp γ m).eventually (gt_mem_nhds hε),
    eventually_ge_atTop (1:ℝ), eventually_ge_atTop (W (p₀ + m))] with Qi hmε hQi hWm
  have hi := one_pos.trans_le hQi
  have hp0 : (2:ℝ) ≤ p₀ := by exact_mod_cast hp
  have hl : 0 ≤ Real.log (p₀ * Qi) := Real.log_nonneg (by nlinarith)
  have hσ : ∀ i, 0 ≤ scaleσ p₀ Qi i := fun i => by unfold scaleσ; positivity
  have hQ : ∀ i, 0 < scaleQ p₀ Qi W i := fun i => hi.trans_le (le_scaleQ' hp hi i)
  have hsmall : ∀ j ≤ m, (scaleσ p₀ Qi j)^γ / scaleQ p₀ Qi W j < ε := by
    intro j hj
    refine lt_of_le_of_lt (div_le_div₀ (Real.rpow_nonneg (hσ m) _) ?_ hi
      (le_scaleQ' hp hi j)) hmε
    refine Real.rpow_le_rpow (hσ j) ?_ hγ.le
    unfold scaleσ
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
  intro j
  rcases le_total j m with hj | hj
  · exact hsmall _ hj
  induction j, hj using Nat.le_induction with
  | base => exact hsmall _ le_rfl
  | succ j hj ih =>
    have hdeg : m ≤ scaleDeg p₀ Qi W j := by
      have hh := scaleDeg_monotone p₀ Qi W hj
      rw [finite_ramp hp hQi hW hWm m le_rfl] at hh
      omega
    have hd : (400:ℝ)^γ ≤ scaleDeg p₀ Qi W j :=
      hm.le.trans (by exact_mod_cast hdeg)
    have hσs : scaleσ p₀ Qi (j+1) = 400 * scaleσ p₀ Qi j := by
      unfold scaleσ
      rw [pow_succ]
      ring
    rw [hσs, Real.mul_rpow (by norm_num) (hσ j), scaleQ_succ]
    have hd0 := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 400) γ).trans_le hd
    refine lt_of_le_of_lt ?_ ih
    rw [div_le_div_iff₀ (mul_pos hd0 (hQ j)) (hQ j)]
    have h := mul_le_mul_of_nonneg_right hd
      (mul_nonneg (Real.rpow_nonneg (hσ j) γ) (hQ j).le)
    linarith

/-- The uniform limit in exactly the supremum formulation of F4. -/
theorem F4_sup {p₀ : ℕ} {W : ℕ → ℝ} (hp : 2 ≤ p₀) (hW : Monotone W)
    {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun Qi => ⨆ j, (scaleσ p₀ Qi j)^γ / scaleQ p₀ Qi W j) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [F4_uniform hp hW hγ one_pos, eventually_ge_atTop (1:ℝ)] with Qi h hQi
    let d := fun j => (scaleσ p₀ Qi j)^γ / scaleQ p₀ Qi W j
    have hb : BddAbove (Set.range d) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact (h j).le
    obtain ⟨hσ, hQ, -⟩ := F4_fixed W hp hQi
    have hd : 0 ≤ d 0 := div_nonneg (Real.rpow_nonneg (hσ _).le _) (hQ _).le
    exact ha.trans_le (hd.trans (le_ciSup hb 0))
  · filter_upwards [F4_uniform hp hW hγ (half_pos ha)] with Qi h
    exact lt_of_le_of_lt (ciSup_le fun j => (h j).le) (half_lt_self ha)

end
end FractalPaper.Parameters
