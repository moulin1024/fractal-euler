import FractalPaper.BranchIncrement

/-! One frequency choice for the selected packet series, its time
derivative, the actual truncation and the Leray residual. No bounds
for a correction profile or a post-cancellation series are assumed. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

open StepTail
variable {t Λ ε A : ℝ} {d r m : ℕ}

variable {ψ : Vec3 → ℝ} (σ : Symbol ψ)

/-- The input budget may grow with the truncation depth. Its polynomial
degree and prefactor need only be uniform at each fixed depth. -/
def costs (f : ℕ → ℝ → ℝ) (N : ℕ) := joint ψ σ (f N) N

def sizeAt (N : ℕ) (K D : ℝ) :=
  cutoffCost N (allowance N K D (price N K D N))

def totalCostAt (σ : Symbol ψ) (N : ℕ) (K D : ℝ) :=
  price N K D N + 5 * sizeAt N K D + finalCost σ N (4 * sizeAt N K D)

namespace Graph
variable {p} (g : p.Graph) [Nonempty ι]

/-- Retain the stronger residual bound for subsequent changes of period. -/
theorem post (v : Stage T Λ ψ g.V (momentumResidual I(T) g.V g.q))
    (a : Scale L Λ h d r) (hn : s.N = 24*r)
    (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ))) (hz : p.Tiny ε)
    (hw : allowance s.N K D p.budget ≤ A)
    (hc₂ : finalCost σ (24*r) (4*A) ≤ L^(1/10:ℝ))
    (ht : t ∈ I(T)) (inc : Increment s.N h A T t U g.V) :
    Weighted 1 1 (Λ^(-3*(r:ℝ))) (v.residual t) ∧
    ∀ x, ‖fderiv ℝ (gradient (v.pressure t)) x -
      fderiv ℝ (gradient (g.q t)) x‖ ≤ Λ^(-3*(r:ℝ)) := by
  have w := allowance_ok s.N K D p.budget
  have ha := w.nonneg.trans hw
  have hh := p.parent.pos
  have hL := s.d.bg.freq
  have hr : h*L^4 ≤ 1 := a.ratio.trans (by norm_num)
  have er := (g.defect ht (m := 2) (by omega) hr he hz).mono (by positivity)
    (mul_le_mul_of_nonneg_right
      ((w.lowError.trans hw).trans (by linarith : A ≤ 4*A)) (by positivity))
  have inc' : Increment (24*r) h A T t U g.V := hn ▸ inc
  rw [hn] at er
  exact post_bound v a σ s.d.bg.pos s.d.bg.smooth s.d.bg.periodic (band s.d)
    g.regularV g.periodicV g.regularQ ht (g.periodicQ t ht) ha (zero_le_one.trans s.d.bg.size)
    (g.size t ht) (w.parent.trans hw) he he' hc₂ inc' er

theorem cutoff (hp : p.SeedPressure) (a : Scale L Λ h d r)
    (hn : s.N = 24*r) (he : 0 ≤ ε) (he' : ε ≤ Λ^(-40*(r:ℝ))) (hz : p.Tiny ε)
    (hc : totalCostAt σ s.N K D ≤ L^(1/10:ℝ)) :
    let A := sizeAt s.N K D
    (∀ n ∈ Finset.Icc 1 s.N, p.Level n (L^(1/10:ℝ))) ∧
    (∀ n ∈ Finset.Icc 2 s.N, s.MeanBound n
      (p.budget * amp L h n / L^(3/2:ℝ))) ∧
    ∃ v : Stage T Λ ψ g.V (momentumResidual I(T) g.V g.q),
      BandOn T Λ v.velocity ∧
      ∀ t ∈ I(T),
        (∀ x y, ‖v.residual t x‖ + ‖fderiv ℝ (v.residual t) y‖ ≤ Λ^(-2*(r:ℝ))) ∧
        (∀ x, ‖fderiv ℝ (gradient (v.pressure t)) x -
          fderiv ℝ (gradient (g.q t)) x‖ ≤ Λ^(-3*(r:ℝ))) ∧
        (∀ x, ‖v.velocity t x - U t x‖ ≤ kernelCost σ * Λ^(-(49/100:ℝ))) ∧
        Weighted 4 h⁻¹ (taylorCost σ s.N*(2*A)*h^(s.N+1)) (g.V t - v.velocity t) ∧
        Weighted 4 h⁻¹ (taylorCost σ s.N*(2*A)*h^s.N) (accel T g.V t - accel T v.velocity t) := by
  intro A
  have he₁ : ε ≤ 1 := he'.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [a.two_le_freq]) (by have := a.r_le; linarith))
  have w := allowance_ok s.N K D p.budget
  have hw := cutoff_ge s.N w.nonneg
  have ha : 0 ≤ A := w.nonneg.trans hw
  have hf := finalCost_nonneg σ s.N (by positivity : 0 ≤ 4*A)
  have hb := p.budget_nonneg
  change p.budget + 5*A + finalCost σ s.N (4*A) ≤ _ at hc
  have hc₁ : p.budget ≤ L^(1/10:ℝ) := by linarith only [hc,hf,ha]
  have hc₂ : finalCost σ (24*r) (4*A) ≤ L^(1/10:ℝ) := by
    rw [← hn]
    linarith only [hc,hb,ha]
  have hc₃ : 2*A ≤ L^(1/10:ℝ) := by linarith only [ha,hb,hc,hf]
  obtain ⟨v⟩ := exists_stage (R := momentumResidual I(T) g.V g.q) s.d.bg.pos σ.even Λ
    g.regularV g.periodicV g.divergenceV g.regularQ g.periodicQ (fun _ _ => rfl)
  refine ⟨fun _ hj => (p.uniform_level g.active hj).mono hc₁, fun _ hj => p.mean_all g.active hj,
    v,fun t ht => ⟨v.torusVelocity t, fun _ => rfl, velocity_band v ht⟩, ?_⟩
  intro t ht
  have inc : Increment s.N h A T t U g.V := g.increment hp a w he he₁ hz t ht
  have htail := inc.tails_four v a σ s.d.bg.pos s.d.bg.smooth s.d.bg.periodic (band s.d)
    g.regularV g.periodicV ht ((by decide : 1 ≤ 2).trans s.depth)
  obtain ⟨res,pr⟩ := g.post σ v a hn he he' hz hw hc₂ ht inc
  refine ⟨residual_C1 a res,pr,?_,htail⟩
  apply increment_C0 v a σ s.d.bg.pos s.d.bg.smooth s.d.bg.periodic (band s.d)
    g.regularV g.periodicV ht
  intro x
  have hv := inc.velocity 0 (Nat.zero_le _) x
  rw [norm_iteratedFDeriv_zero,pow_zero,mul_one,Pi.sub_apply] at hv
  exact hv.trans (a.oscillatory hc₃)

end Graph
end Series.Scheme
end
end FractalPaper.Branch
