import FractalPaper.BranchAllowance

/-! Before a positive activation time the physical velocity increment
is the sum of the mean fields of orders 2 through N. This also holds at
the activation time, and the same mean expansion controls the cutoff. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch.Series.Scheme
noncomputable section
open Endpoint StepTail

set_option maxHeartbeats 1300000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {ι : Type*} [Fintype ι] {τ h D : ℝ} {t Λ : ℝ} {d r m : ℕ}
variable {s : Series T L K H U X k} {c : Cover ι} {p : s.Scheme c τ h D}
variable {ψ : Vec3 → ℝ}

namespace Graph
variable (g : p.Graph)

/-- The mean sum is present throughout the slab, also away from all packets. -/
def meanField (_p : s.Scheme c τ h D) (t : ℝ) :=
  ∑ j ∈ Finset.Icc 2 s.N, field X (s.u.B j) t

def oscillation (t : ℝ) := g.V t - U t - meanField p t

theorem oscillation_zero (ht : t ∈ I(T)) {x : Vec3}
    (hx : (0 < τ ∧ t ≤ τ) ∨ X t 0 x ∉ ⋃ i, c.S i) : g.oscillation t x = 0 := by
  have hn := s.depth
  rw [oscillation,V,Pi.add_apply,add_sub_cancel_left,Pi.sub_apply,meanField,Finset.sum_apply]
  rw [(s.inactive_readout g.φ ht (isClosed_iUnion_of_finite c.closed)
    p.active.seedV p.active.seedP hx).1]
  have e : Finset.Icc 1 s.N = insert 1 (Finset.Icc 2 s.N) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [e,Finset.sum_insert (by simp),s.leading.2.2.1,show field X (0 : VP T k) t x = 0 by rfl,
    zero_add, sub_self]

/-- The first mean vanishes exactly. The higher means are not assumed
to vanish before activation. -/
theorem inactive_increment (ht : t ∈ I(T)) (hτ : 0 < τ) (he : t ≤ τ) :
    g.V t - U t = ∑ j ∈ Finset.Icc 2 s.N, field X (s.u.B j) t := by
  funext x
  exact sub_eq_zero.mp (g.oscillation_zero ht (x := x) (.inl ⟨hτ,he⟩))

/-- Divide out the powers already present in the selected mean solver.
Here i=0 corresponds to the second-order correction. -/
def earlyBlock (_p : s.Scheme c τ h D) (t : ℝ) (i : ℕ) :=
  (h^(2+i))⁻¹ • field X (s.u.B (2+i)) t

omit [Fintype ι] in
theorem mean_series (p : s.Scheme c τ h D) (t : ℝ) :
    meanField p t = series h 2 (s.N-1) (earlyBlock p t) := by
  have e : Finset.Icc 2 s.N = Finset.Ico 2 (s.N+1) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [meanField,e,Finset.sum_Ico_eq_sum_range,
    show s.N + 1 - 2 = s.N - 1 by omega,series]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [earlyBlock,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ p.parent.pos.ne'),one_smul]

omit [Fintype ι] in
theorem early_smooth (p : s.Scheme c τ h D) (ht : t ∈ I(T)) (i : ℕ) :
    ContDiff ℝ ∞ (earlyBlock p t i) :=
  (Stress.field_smooth s.d.bg (s.u.B (2+i)) ht).const_smul ((h^(2+i))⁻¹)

variable [Nonempty ι]

include g in
/-- The selected mean estimate gains an additional L^{-3/2}. -/
theorem early_coefficient (ht : t ∈ I(T)) (hm : m ≤ order s.N s.N)
    (i : ℕ) (hi : i < s.N-1) :
    Weighted m L (p.budget / L^(3/2:ℝ) * L^(4*(i+1))) (earlyBlock p t i) := by
  have hn : 2+i ∈ Finset.Icc 2 s.N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hj : m ≤ order s.N (2+i) := by unfold order at *; omega
  obtain ⟨_,_,_,hw⟩ := p.mean_all g.active hn
  have hl := zero_lt_one.trans_le s.d.bg.freq
  have hh := p.parent.pos
  refine (((hw t ht).1.lower_order hj).smul (Stress.field_smooth s.d.bg (s.u.B (2+i)) ht) ((h^(2+i))⁻¹)).mono hl.le ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (h^(2+i))⁻¹),amp,
    show weight (2+i) = 4*(i+1) by unfold weight; omega]
  unfold budget
  exact le_of_eq (by field_simp)

include g in
theorem mean_weighted_sharp (ht : t ∈ I(T))
    (hm : m ≤ order s.N s.N) (hr : h*L^4 ≤ 1/2) :
    Weighted m L (2*(p.budget / L^(3/2:ℝ))*(h^2 * L^4)) (meanField p t) := by
  rw [mean_series p t]
  have hl := zero_le_one.trans s.d.bg.freq
  exact series_bound hl (div_nonneg p.budget_nonneg (Real.rpow_nonneg hl _))
    s.d.bg.freq p.parent.pos hr (fun i _ => early_smooth p ht i)
    (fun i hi => by
      rw [show 4 + 4*i = 4*(i+1) by omega]
      exact g.early_coefficient ht hm i hi) 2

private theorem tail_payment (σ : Symbol ψ) (N : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    tailCost σ (N+4) * A ≤ finalCost σ N (4*A) := by
  have ht := tailCost_nonneg σ (N+4)
  have ht' := tailCost_nonneg σ (N+3)
  have hc : 0 ≤ StepTail.cost σ N (4*A) := by unfold StepTail.cost; positivity
  have hl := lerayCost_nonneg
  calc
    _ ≤ StepTail.cost σ N (4*A) := mul_le_mul (by linarith) (by linarith) ha (by positivity)
    _ ≤ defectCost (StepTail.cost σ N (4*A)) := by
      unfold defectCost
      linarith only [hc,sq_nonneg (StepTail.cost σ N (4*A))]
    _ ≤ finalCost σ N (4*A) := le_mul_of_one_le_left
      (by unfold defectCost; positivity) (by linarith)

/-- The cutoff error uses precisely the high derivative budget already
present in the main estimate. The spare powers of h pay for m derivatives
when 2m ≤ N + 2. -/
theorem early_tail {R : Velocity} (v : Stage T Λ ψ g.V R) (a : Scale L Λ h d r)
    (σ : Symbol ψ) {A : ℝ} (w : Allowance s.N K D p.budget A)
    (ht : t ∈ I(T)) (hm : 2*m ≤ s.N+2) (x : Vec3) :
    ‖iteratedFDeriv ℝ m (g.V t - v.velocity t) x‖ ≤
      finalCost σ s.N (4*cutoffCost s.N A) * (h^2 * L^4) * L^m := by
  let J := s.N+3-m
  have hj : s.N+4 = J+m+1 := by unfold J; omega
  have hp := a.hpos
  have hl := a.pos
  have hh := cutoff_ge s.N w.nonneg
  have hw := (g.velocity_jet ht (a.ratio.trans (by norm_num))).mono
    (inv_nonneg.mpr hp.le) (mul_le_mul_of_nonneg_right (w.velocity.trans hh) hp.le)
  have hb := increment_tail v a σ s.d.bg.pos s.d.bg.smooth s.d.bg.periodic (band s.d)
    g.regularV g.periodicV 0 ht hj (A := cutoffCost s.N A*h) (by
      rw [slabTimeJet_zero,slabTimeJet_zero]
      exact hw)
  rw [slabTimeJet_zero,slabTimeJet_zero] at hb
  have hc := w.nonneg.trans hh
  have ht₀ := tailCost_nonneg σ (s.N+4)
  have hx : h^(J+1) * (h⁻¹)^m ≤ h^2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one hp.le a.h_le (by unfold J; omega)
  refine (hb m le_rfl x).trans ?_
  calc
    _ = tailCost σ (s.N+4) * cutoffCost s.N A * (h^(J+1) * (h⁻¹)^m) := by
      rw [pow_succ]; ring
    _ ≤ finalCost σ s.N (4*cutoffCost s.N A) * h^2 :=
      mul_le_mul (tail_payment σ s.N hc) hx (by positivity) (finalCost_nonneg _ _ (by positivity))
    _ ≤ _ := by
      have hF := finalCost_nonneg σ s.N (by positivity : 0 ≤ 4 * cutoffCost s.N A)
      rw [← mul_assoc]
      exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ a.one_le)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ a.one_le))

include g in
theorem mean_field_weighted (ht : t ∈ I(T))
    (a : Scale L Λ h d r) (hm : m ≤ order s.N s.N) :
    Weighted m L (p.budget * (h^2 * L^4)) (meanField p t) := by
  have hl := a.pos
  refine (g.mean_weighted_sharp ht hm a.ratio).mono hl.le
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity), mul_comm 2]
  exact mul_le_mul_of_nonneg_left (a.base.trans (Real.self_le_rpow_of_one_le a.one_le
    (by norm_num : (1:ℝ) ≤ 3/2))) p.budget_nonneg

/-- The extra mean gain absorbs the factor 2 from geometric summation. -/
theorem early_mean (ht : t ∈ I(T)) (hτ : 0 < τ) (he : t ≤ τ)
    (a : Scale L Λ h d r) (hm : m ≤ order s.N s.N) :
    Weighted m L (p.budget * (h^2 * L^4)) (g.V t - U t) := by
  rw [g.inactive_increment ht hτ he]
  exact g.mean_field_weighted ht a hm

/-- The same polynomial bound as the post-cutoff residual estimates
suffices for the early interval including the activation slice. -/
theorem early {R : Velocity} (v : Stage T Λ ψ g.V R) (a : Scale L Λ h d r)
    (σ : Symbol ψ) (hn : s.N = 24*r)
    (hc : let A := cutoffCost s.N (allowance s.N K D p.budget)
          p.budget + 5*A + finalCost σ s.N (4*A) ≤ L^(1/10:ℝ))
    (hτ : 0 < τ) (ht : t ∈ I(τ)) (hm : m ≤ d) (x : Vec3) :
    ‖iteratedFDeriv ℝ m (v.velocity t - U t) x‖ ≤ L^(-(d:ℝ) + (m:ℝ) + 41/10) := by
  let A := cutoffCost s.N (allowance s.N K D p.budget)
  have w := allowance_ok s.N K D p.budget
  have ha : 0 ≤ A := w.nonneg.trans (cutoff_ge _ w.nonneg)
  have ht' : t ∈ I(T) := ⟨ht.1,ht.2.trans p.active.stop.le⟩
  have hd := a.next
  have h₁ := g.early_mean ht' hτ ht.2 a (m := m) (by unfold order; omega) m le_rfl x
  have h₂ := g.early_tail v a σ w ht' (m := m) (by omega) x
  have cv := atTime g.regularV ht'
  have cu := atTime s.d.bg.smooth ht'
  have cw := atTime (u := v.velocity) v.smooth_velocity ht'
  have eq : v.velocity t - U t = (g.V t - U t) - (g.V t - v.velocity t) := by abel
  have c₁ : ContDiff ℝ ∞ (g.V t - U t) := cv.sub cu
  have c₂ : ContDiff ℝ ∞ (g.V t - v.velocity t) := cv.sub cw
  rw [eq, iteratedFDeriv_sub (c₁.of_le (by simp)) (c₂.of_le (by simp)), Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul,← add_mul]
  apply a.mean _ m
  change p.budget + 5*A + finalCost σ s.N (4*A) ≤ _ at hc
  change p.budget + finalCost σ s.N (4*A) ≤ _
  linarith only [hc,ha]

/-- Uniform C^m control for all lower spatial orders and the full interval. -/
theorem early_uniform {R : Velocity} (v : Stage T Λ ψ g.V R) (a : Scale L Λ h d r)
    (σ : Symbol ψ) (hn : s.N = 24*r)
    (hc : let A := cutoffCost s.N (allowance s.N K D p.budget)
          p.budget + 5*A + finalCost σ s.N (4*A) ≤ L^(1/10:ℝ))
    (hτ : 0 < τ) (hm : m ≤ d) :
    ∀ t ∈ I(τ), Weighted m 1 (L^(-(d:ℝ) + (m:ℝ) + 41/10)) (v.velocity t - U t) := by
  intro t ht i hi x
  rw [one_pow,mul_one]
  refine (g.early v a σ hn hc hτ ht (hi.trans hm) x).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le a.one_le
    (add_le_add_left (add_le_add_right (Nat.cast_le.mpr hi) _) _)

end Graph
end
end FractalPaper.Branch.Series.Scheme
