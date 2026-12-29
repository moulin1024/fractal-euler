import FractalPaper.SeedTree
import FractalPaper.SeedCorrection

/-! Exact matching at the roots after passage to a solenoidal trigonometric
polynomial. The finite set can have arbitrarily small separation. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Seed
noncomputable section

set_option maxHeartbeats 800000

open Handover Endpoint Endpoint.Period

variable {w : Vec3 → Vec3} {ε : ℝ} {I : Labels}

theorem match_roots {ι : Type*} [Fintype ι] (hw : ContDiff ℝ ∞ w) (hp : periodic (2*π) w)
    (hd : ∀ x, divergence w x = 0) (z : ι → Vec3) (he : 0 < ε) :
    ∃ D v, Field D v ∧ Near v w ε ∧ ∀ i, jet (physical v) (z i) = jet w (z i) := by
  obtain ⟨smooth,div⟩ := unit_background hw hp hd
  obtain ⟨D,v,hD,hv,hb,sol,agree,h₁,h₂⟩ := interpolate smooth div (fun i => (2*π)⁻¹ • z i)
    (by positivity : 0 < ε/(2*π))
  refine ⟨D,v,⟨hD,hv,hb,sol⟩,near_of_unit he h₁ h₂,?_⟩
  intro i
  have b := scale_jet (fun _ => v) (fun _ => unitField w) 0 (z i)
  rw [agree i,sub_self,norm_zero,mul_zero] at b
  change ‖jet (physical v) (z i) - jet (physical (unitField w)) (z i)‖ ≤ 0 at b
  rw [physical_unit] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (b.antisymm (norm_nonneg _)))

theorem matching_tree :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w : Vec3 → Vec3},
    ContDiff ℝ ∞ w → periodic (2*π) w → (∀ x, divergence w x = 0) →
    ∀ {I : Labels} {e ν : I.Index → Vec3} {c : I.Index → ℝ} {d : ℝ},
    (∀ i j, i ≠ j → ∀ n, I.z i-I.z j+(2*π) • latticeVector n ≠ 0) →
    0 < d → (∀ i, ‖e i‖ = 1) → (∀ i, ‖ν i‖ = 1) → (∀ i, ⟪e i,ν i⟫_ℝ = 0) →
    (∀ i, fderiv ℝ w (I.z i) (e i) = c i • e i + d • ν i) →
    ∀ ε : ℝ, 0 < ε →
    ∃ D v, Field D v ∧ Near v w ε ∧ (∀ i, jet (physical v) (I.z i) = jet w (I.z i)) ∧
      ∃ f : Frame I v, f.d = d ∧ f.e = e ∧ f.ν = ν ∧ f.c = c ∧ Available p₀ W f := by
  obtain ⟨W₀,hm,run⟩ := seeded_tree
  refine ⟨W₀,hm,?_⟩
  intro W mw hw p₀ hp w sw pw dw I e ν c d hz hd he hn ho grad ε hε
  obtain ⟨D,v,h,near,agree⟩ := match_roots sw pw dw I.z hε
  have jet' (i : I.Index) : fderiv ℝ (physical v) (I.z i) (e i) = c i • e i + d • ν i := by
    have q : fderiv ℝ (physical v) (I.z i) = fderiv ℝ w (I.z i) :=
      congrArg Prod.snd (agree i)
    rw [q,grad]
  let f : Frame I v := ⟨d,e,ν,c,hz,hd,he,hn,ho,jet'⟩
  exact ⟨D,v,h,near,agree,f,rfl,rfl,rfl,rfl,run W mw hw p₀ hp h f⟩

end
end FractalPaper.Seed
