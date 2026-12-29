import FractalPaper.BranchStep

/-! Smallness of the startup error from the size of the activation source. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint StepTail Transverse
local notation "I(" T ")" => Icc (0 : ℝ) T
set_option maxHeartbeats 1300000
variable {T S L Λ h K H : ℝ} {U R : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {ι : Type*} [Fintype ι] {τ D ε : ℝ} {d r : ℕ}
variable {ψ : Vec3 → ℝ} (v : Stage T L ψ U R)

namespace Series.Scheme
variable {s : Series S L K H U X k} {c : Cover ι} (p : s.Scheme c τ h D)

/-- It suffices to check smallness of β on the time support of the
activation source. The root case uses the identically zero source. -/
theorem tiny_of_activation {J : Velocity} {f : ℝ → ℝ}
    (eq : ∀ t ∈ I(S), ∀ x θ, val s.startup t x θ = f θ • J t x)
    (small : ∀ i t, t ∈ Icc τ S → ∀ x ∈ c.S i, J t x ≠ 0 → p.β i t ≤ ε) :
    p.Tiny ε := by
  intro i t ht hβ x θ
  have ht' : t ∈ I(S) := ⟨p.active.start.trans ht.1,ht.2⟩
  have pc := p.startup_piece i
  by_cases hx : x ∈ c.S i
  · have hJ : J t x = 0 := Classical.byContradiction fun hn => hβ.not_ge (small i t ht x hx hn)
    have h₀ : (s.startup - s.leadF c p.active i).val.val.val (t,x,θ) = 0 :=
      pc.2 (x := (t,x,θ)) ⟨⟨ht',mem_univ _⟩,.inr (c.exclusive i hx)⟩
    change val s.startup t x θ - (s.leadF c p.active i).val.val.val (t,x,θ) = 0 at h₀
    rw [← sub_eq_zero.mp h₀,eq t ht',hJ,smul_zero]
  · exact pc.1 (x := (t,x,θ)) ⟨⟨ht',mem_univ _⟩,.inr hx⟩

end Series.Scheme
end
end FractalPaper.Branch
