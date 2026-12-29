import FractalPaper.BranchGrowth
import FractalPaper.StepTailPowers

/-! F2 for the accumulated finite-depth recurrence. The two possible
depths share one polynomial majorant and a nondecreasing threshold. -/

namespace FractalPaper.StepTail
open Endpoint Branch
noncomputable section

variable {p r : ℕ} {C K Q σ : ℝ} {D : ℝ → ℝ}

/-- The elementary cubic comparison used to choose W. -/
theorem log_cost_le (hc : 1 ≤ C) (hQ : 1 + 20*C + (p:ℝ)*(200*C)^3 ≤ Q) :
    Real.log C + 10*C*((p:ℝ)*Q)^(1/3:ℝ) ≤ Q/10 := by
  have hc' : 0 < C := by linarith
  have ha : 0 ≤ (p:ℝ)*(200*C)^3 := by positivity
  have hq : 1 ≤ Q := by linarith
  have hh : 0 < Q := by linarith
  have h₃ : (((p:ℝ)*Q)^(1/3:ℝ))^3 = (p:ℝ)*Q := by
    rw [← Real.rpow_mul_natCast (by positivity), show (1/3:ℝ)*((3:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hb : 200*C*((p:ℝ)*Q)^(1/3:ℝ) ≤ Q := by
    apply (pow_le_pow_iff_left₀ (by positivity) hh.le (by decide : 3 ≠ 0)).mp
    rw [mul_pow, h₃]
    calc
      _ = ((p:ℝ)*(200*C)^3)*Q := by ring
      _ ≤ Q*Q := mul_le_mul_of_nonneg_right (by linarith) hh.le
      _ ≤ Q^3 := by rw [← sq]; exact pow_le_pow_right₀ hq (by decide)
  linarith [Real.log_le_sub_one_of_pos hc']

theorem exp_cost_le (hc : 1 ≤ C)
    (hgate : Real.log C + 10*C*((p:ℝ)*Q)^(1/3:ℝ) ≤ Q/10)
    (hs : σ ≤ ((p:ℝ)*Q)^(1/3:ℝ)) :
    C * (Real.exp (10*σ))^C ≤ (Real.exp Q)^(1/10:ℝ) := by
  have hc' : 0 < C := by linarith
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, Real.log_exp, ← Real.exp_log hc', ← Real.exp_add, Real.exp_le_exp, Real.exp_log hc']
  linarith only [hgate, mul_le_mul_of_nonneg_left hs hc'.le]

/-- At each degree p the estimate is uniform in the decision whether
the next degree increases. Only the depth depends on that decision. -/
structure GrowthGate (cost : ℕ → ℝ → ℝ) where
  C : ℕ → ℝ
  W : ℕ → ℝ
  lower : ∀ p, 3 ≤ C p
  mono : Monotone W
  positive : ∀ p, 1 ≤ W p
  bound : ∀ p r, r = p ∨ r = p+1 → ∀ K : ℝ, 1 ≤ K →
    cost (24*r) K ≤ C p * K^(C p)
  log_gate : ∀ p, ∀ Q : ℝ, W p ≤ Q →
    Real.log (C p) + 10*(C p)*((p:ℝ)*Q)^(1/3:ℝ) ≤ Q/10

variable {cost : ℕ → ℝ → ℝ}

theorem common_power (hg : ∀ N, PolyGrowth (cost N)) (p : ℕ) :
    ∃ C : ℝ, 3 ≤ C ∧ ∀ r, r = p ∨ r = p+1 → ∀ K : ℝ, 1 ≤ K →
      cost (24*r) K ≤ C * K^C := by
  obtain ⟨A,hA,h₁⟩ := (hg (24*p)).bound
  obtain ⟨B,hB,h₂⟩ := (hg (24*(p+1))).bound
  let C := max 3 (max A B)
  have hc : 3 ≤ C := le_max_left _ _
  have hmono (K : ℝ) (hk : 1 ≤ K) (z : ℝ) (hz : z ≤ C) : z*K^z ≤ C*K^C :=
    mul_le_mul hz (Real.rpow_le_rpow_of_exponent_le hk hz)
      (Real.rpow_nonneg (zero_le_one.trans hk) _) (by linarith)
  refine ⟨C,hc,fun r hr K hk => ?_⟩
  rcases hr with rfl | rfl
  · exact (h₁ K hk).trans (hmono K hk A ((le_max_left A B).trans (le_max_right _ _)))
  · exact (h₂ K hk).trans (hmono K hk B ((le_max_right A B).trans (le_max_right _ _)))

/-- Taking cumulative sums of the explicit nonnegative thresholds makes
W monotone without requiring any monotonicity of the constants in p. -/
theorem exists_growth_gate (hg : ∀ N, PolyGrowth (cost N)) : Nonempty (GrowthGate cost) := by
  choose C hc hb using common_power hg
  let raw (p : ℕ) := 1 + 20*C p + (p:ℝ)*(200*C p)^3
  let W (p : ℕ) := ∑ i ∈ Finset.range (p+1), raw i
  have hr (p : ℕ) : 1 ≤ raw p := by
    have hc' : 0 < C p := by linarith [hc p]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 20*C p)).trans
      (le_add_of_nonneg_right (by positivity))
  have hr' (p : ℕ) := zero_le_one.trans (hr p)
  have hw (p : ℕ) : raw p ≤ W p :=
    Finset.single_le_sum (f := raw) (fun i _ => hr' i) (Finset.mem_range.mpr (Nat.lt_succ_self p))
  refine ⟨⟨C,W,hc,?_,fun p => (hr p).trans (hw p),hb,?_⟩⟩
  · exact fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ h)) (fun i _ _ => hr' i)
  · exact fun p _ hQ => log_cost_le (by linarith [hc p]) ((hw p).trans hQ)

namespace GrowthGate

theorem power_le (g : GrowthGate cost) (hQ : g.W p ≤ Q)
    (hs : σ ≤ ((p:ℝ)*Q)^(1/3:ℝ)) :
    g.C p * (Real.exp (10*σ))^(g.C p) ≤ (Real.exp Q)^(1/10:ℝ) :=
  exp_cost_le (by linarith [g.lower p]) (g.log_gate p Q hQ) hs

theorem apply (g : GrowthGate cost) (hr : r = p ∨ r = p+1) (hQ : g.W p ≤ Q)
    (hs₀ : 0 ≤ σ) (hs : σ ≤ ((p:ℝ)*Q)^(1/3:ℝ)) :
    cost (24*r) (Real.exp (10*σ)) ≤ (Real.exp Q)^(1/10:ℝ) :=
  (g.bound p r hr _ (Real.one_le_exp (by positivity))).trans (g.power_le hQ hs)

/-- The same gate supplies the pressure separation in F2. -/
theorem pressure (g : GrowthGate cost) (hp : 1 ≤ p) (hQ : g.W p ≤ Q)
    (hs₀ : 0 ≤ σ) (hs : σ ≤ ((p:ℝ)*Q)^(1/3:ℝ)) :
    (Real.exp ((p:ℝ)*Q))^(-(1/3:ℝ)) ≤ (Real.exp σ)^(-100:ℝ) := by
  have hc := g.lower p
  have hc' : 1 ≤ g.C p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ g.C p by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hc hs₀
  have h₃ : Q ≤ (p:ℝ)*Q := le_mul_of_one_le_left
    (zero_le_one.trans ((g.positive p).trans hQ)) (by exact_mod_cast hp)
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, Real.log_exp, Real.exp_le_exp]
  linarith only [g.log_gate p Q hQ, Real.log_nonneg hc', h₁, h₂, h₃]

theorem scale (g : GrowthGate cost) (hp : 400^3 ≤ p) (hr : r = p ∨ r = p+1)
    (hQ : g.W p ≤ Q) :
    Scale (Real.exp Q) (Real.exp ((p:ℝ)*Q)) ((Real.exp ((p:ℝ)*Q))^(-(1/2:ℝ))) p r :=
  ⟨by linarith [Real.add_one_le_exp Q, g.positive p], hp, by omega, Real.exp_nat_mul _ _, rfl⟩

/-- The gate persists under the paper's actual degree update. Here q j
is Q_{j-1}, and the initial cube-root comparison is needed only at j=0. -/
theorem tower (g : GrowthGate cost) {d : ℕ → ℕ} {q z : ℕ → ℝ}
    (hd : 400^3 ≤ d 0) (hq : g.W (d 0) ≤ q 0)
    (hz : 0 ≤ z 0) (hz' : z 0 ≤ (q 1)^(1/3:ℝ))
    (dnext : ∀ j, d (j+1) = if g.W (d j + 1) ≤ q (j+1) then d j + 1 else d j)
    (qnext : ∀ j, q (j+1) = (d j : ℝ)*q j)
    (znext : ∀ j, z (j+1) = 400*z j) (j : ℕ) :
    g.W (d j) ≤ q j ∧ z j ≤ (q (j+1))^(1/3:ℝ) ∧
      cost (24*d (j+1)) (Real.exp (10*z j)) ≤ (Real.exp (q j))^(1/10:ℝ) ∧
      (Real.exp (q (j+1)))^(-(1/3:ℝ)) ≤ (Real.exp (z j))^(-100:ℝ) := by
  have inv (i : ℕ) :
      400^3 ≤ d i ∧ g.W (d i) ≤ q i ∧ 0 ≤ z i ∧ z i ≤ (q (i+1))^(1/3:ℝ) := by
    induction i with
    | zero => exact ⟨hd,hq,hz,hz'⟩
    | succ i ih =>
      obtain ⟨hi,hg,hs,hb⟩ := ih
      have hm : 400^3 ≤ d (i+1) := by rw [dnext]; split <;> omega
      have hq' : 0 ≤ q i := zero_le_one.trans ((g.positive _).trans hg)
      have hinc : q i ≤ q (i+1) := by
        rw [qnext]
        exact le_mul_of_one_le_left hq' (by exact_mod_cast (show 1 ≤ d i by omega))
      have hq₁ := hq'.trans hinc
      refine ⟨hm,?_,by rw [znext]; positivity,?_⟩
      · rw [dnext]
        split
        · assumption
        · exact hg.trans hinc
      · rw [znext, qnext (i+1)]
        have hm' : (400:ℝ)^3 ≤ (d (i+1):ℝ) := by exact_mod_cast hm
        refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 400)).trans ?_
        rw [Real.mul_rpow (by positivity) hq₁]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hroot := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 400^3) hm'
          (by norm_num : (0:ℝ) ≤ 1/3)
        rwa [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 400),
          show ((3:ℕ):ℝ)*(1/3:ℝ) = 1 by norm_num, Real.rpow_one] at hroot
  obtain ⟨hp,hq',hs,hb⟩ := inv j
  have hr : d (j+1) = d j ∨ d (j+1) = d j + 1 := by rw [dnext]; split <;> simp
  refine ⟨hq',hb,?_,?_⟩
  · rw [qnext] at hb
    exact g.apply hr hq' hs hb
  · rw [qnext] at hb ⊢
    exact g.pressure (by omega) hq' hs hb

end GrowthGate

variable {ι : Type*} {s : Finset ι} {extra : ι → ℕ → ℝ → ℝ}

end
end FractalPaper.StepTail
