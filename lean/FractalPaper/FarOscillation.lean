import FractalPaper.StageFinish
import FractalPaper.StageFlow
import FractalPaper.CantorTower

/-! Local spatial jets through both endpoints of a finite stage.
The unfiltered oscillation vanishes in a neighborhood of each missed
point. The existing mean and cutoff budgets then pay for every derivative
order up to the input degree, with no restriction on the activation time. -/

open Set Filter TorusEuler HierarchyTwistedProfile
open scoped ContDiff Real Topology

namespace FractalPaper
noncomputable section

open Endpoint StepTail
set_option maxHeartbeats 1300000

variable {T L K H τ h D Λ t : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {ι : Type*} [Fintype ι] {d r m : ℕ} {ψ : Vec3 → ℝ}

namespace Branch.Series.Scheme.Graph

variable {s : Series T L K H U X k} {c : Cover ι} {p : s.Scheme c τ h D}
    (g : p.Graph)

/-- Closed packet supports turn the pointwise alternative into a germ.
Only the oscillation before the Fourier cutoff vanishes on this germ. -/
theorem off_mean (ht : t ∈ Icc 0 T) {x : Vec3}
    (hx : (0 < τ ∧ t ≤ τ) ∨ X t 0 x ∉ ⋃ i, c.S i) :
    g.V t - U t =ᶠ[𝓝 x] meanField p t := by
  have off : ∀ᶠ y in 𝓝 x, (0 < τ ∧ t ≤ τ) ∨ X t 0 y ∉ ⋃ i, c.S i := by
    rcases hx with early | miss
    · exact Eventually.of_forall fun _ => .inl early
    have bg := s.d.bg
    have sm := bg.flow.contDiffOn_inverseLabelFlow bg.pos bg.smooth bg.periodic
    have ct : Continuous (X t 0) :=
      (atTime (u := fun q => X q 0) sm ht).continuous
    have openSet := ((isClosed_iUnion_of_finite c.closed).preimage ct).isOpen_compl
    exact (openSet.eventually_mem miss).mono fun _ hy => Or.inr hy
  exact off.mono fun _ hy => sub_eq_zero.mp (g.oscillation_zero ht hy)

variable [Nonempty ι]

theorem off_jet {R : Velocity} (v : Stage T Λ ψ g.V R) (a : Scale L Λ h d r)
    (σ : Symbol ψ) (hn : s.N = 24*r)
    (hc : totalCostAt σ s.N K D ≤ L^(1/10:ℝ))
    (ht : t ∈ Icc 0 T) (hm : m ≤ d) (x : Vec3)
    (hx : (0 < τ ∧ t ≤ τ) ∨ X t 0 x ∉ ⋃ i, c.S i) :
    ‖iteratedFDeriv ℝ m (v.velocity t - U t) x‖ ≤ L^(-(d:ℝ) + (m:ℝ) + 41/10) := by
  let A := sizeAt s.N K D
  have w := allowance_ok s.N K D p.budget
  have ha : 0 ≤ A := w.nonneg.trans (cutoff_ge _ w.nonneg)
  have hd := a.next
  have main := g.mean_field_weighted ht a (m := m) (by unfold order; omega) m le_rfl x
  have tail := g.early_tail v a σ w ht (m := m) (by omega) x
  have cv := atTime g.regularV ht
  have cu := atTime s.d.bg.smooth ht
  have cw := atTime (u := v.velocity) v.smooth_velocity ht
  have eq : v.velocity t - U t = (g.V t - U t) - (g.V t - v.velocity t) := by abel
  have c₁ : ContDiff ℝ ∞ (g.V t - U t) := cv.sub cu
  have c₂ : ContDiff ℝ ∞ (g.V t - v.velocity t) := cv.sub cw
  rw [eq,iteratedFDeriv_sub (c₁.of_le (by simp)) (c₂.of_le (by simp)),
    Pi.sub_apply,((g.off_mean ht hx).iteratedFDeriv ℝ m).eq_of_nhds]
  refine (norm_sub_le _ _).trans ((add_le_add main tail).trans ?_)
  rw [← add_mul,← add_mul]
  apply a.mean _ m
  change p.budget + 5*A + finalCost σ s.N (4*A) ≤ _ at hc
  change p.budget + finalCost σ s.N (4*A) ≤ _
  linarith only [hc,ha]

end Branch.Series.Scheme.Graph

namespace StepTail.Scale

theorem off_degree (a : Scale L Λ h d r) (hm : L^(m+6) ≤ Λ) : m+6 ≤ d := by
  rw [a.freq] at hm
  exact (pow_le_pow_iff_right₀ (one_lt_two.trans_le a.base)).mp hm

theorem off_budget (a : Scale L Λ h d r) (hm : L^(m+6) ≤ Λ) :
    L^(-(d:ℝ)+(m:ℝ)+41/10) ≤ L⁻¹ := by
  have hmd : (m:ℝ)+6 ≤ d := by exact_mod_cast a.off_degree hm
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le a.one_le (by linarith only [hmd])

end StepTail.Scale

namespace Control.Seed

open Period

variable {M ε : ℝ} {P : Pressure} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
    {χ : ℝ → ℝ} {σ : Symbol ψ} {s : ℝ}

/-- Spatial estimates for the actual unit-period increment, with the
packet tests expressed in the original physical coordinates. -/
def OffStep (L Λ M s T : ℝ) (U Y : Velocity) (X : ℝ → Velocity) (z : ι → Vec3) : Prop :=
  ∀ m : ℕ, L^(m+6) ≤ Λ → ∀ t ∈ Icc 0 T, ∀ x : Vec3,
    ((0 < s ∧ t ≤ s) ∨ ∀ i, (2*π) • x ∉ X 0 t '' packetSet L (M^10) (z i)) →
      ‖iteratedFDeriv ℝ m (unit (2*π) Y t - unit (2*π) U t) x‖ ≤ L⁻¹

theorem off_step [Nonempty ι] (f : Run σ L Λ M h H T τ ε d r U X P z κ a χ)
    (v : f.Stage) (hs : s ≤ τ) :
    OffStep L Λ M s T U (Period.scale (2*π) v.velocity) X z := by
  intro m hm t ht x hx
  have hc : 0 < 2*π := by positivity
  rw [unit_scale hc]
  refine le_trans (f.graph.off_jet v f.scale σ f.depth f.cost ht
    (Nat.le_trans (Nat.le_add_right _ _) (f.scale.off_degree hm)) x ?_) (f.scale.off_budget hm)
  rcases hx with early | miss
  · exact Or.inl ⟨early.1.trans_le hs,early.2.trans hs⟩
  right
  intro hit
  obtain ⟨i,hi⟩ := mem_iUnion.mp hit
  apply miss i
  apply (packet_flow_chart f.u ht i _).mp
  rwa [inv_smul_smul₀ hc.ne']

theorem off_frequency {p₀ j : ℕ} {u : ℝ} {W : ℕ → ℝ}
    (hq : 0 ≤ scaleQ p₀ u W j) (hm : m+6 ≤ scaleDeg p₀ u W j) :
    Real.exp (scaleQ p₀ u W j) ^ (m+6) ≤ Real.exp (scaleQ p₀ u W (j+1)) := by
  rw [scaleQ_succ,Real.exp_nat_mul]
  exact pow_le_pow_right₀ (Real.one_le_exp_iff.mpr hq) hm

theorem eventually_off_frequency {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ}
    (hp : 2 ≤ p₀) (hu : 0 < u) (m : ℕ) :
    ∀ᶠ j in atTop, Real.exp (scaleQ p₀ u W j) ^ (m+6) ≤ Real.exp (scaleQ p₀ u W (j+1)) := by
  filter_upwards [(scaleDeg_tendsto (W := W) hp hu).eventually_ge_atTop (m+6)] with j hj
  exact off_frequency (hu.le.trans (le_scaleQ' hp hu j)) hj

end Control.Seed
end
end FractalPaper
