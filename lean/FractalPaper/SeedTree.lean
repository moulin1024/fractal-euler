import FractalPaper.SeedFrame

/-! The synchronized tree with a constructed background. The polynomial
and normalization data are fixed before the initial frequency. Neither
the fields on the initial slab nor the reference waves are assumptions. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real

namespace FractalPaper.Seed
noncomputable section

set_option maxHeartbeats 800000

open Handover Endpoint Endpoint.Period Parameters
open scoped Topology

variable {p₀ : ℕ} {u H D ε : ℝ} {w v : Vec3 → Vec3} {I : Labels}
    {W : ℕ → ℝ}
local notation "q₀" => Real.log (p₀*u)

structure Initialized (f : Frame I v) (S : Stage p₀ u H W 0 I) : Prop where
  positive : 0 < amplitude p₀ u f.d
  lower : 1/f.d ≤ amplitude p₀ u f.d
  upper : amplitude p₀ u f.d ≤ 2/f.d
  log : |Real.log (amplitude p₀ u f.d)| ≤ sigma q₀ 0 / 8
  background : Start p₀ u H (amplitude p₀ u f.d • v) S.U S.X S.P
  axes : ∀ i, S.a i 0 = M q₀ 0 • f.e i ∧
    S.k i 0 = Roots.initial (refK q₀ 0) (f.ν i) (cross3 (f.e i) (f.ν i))

def Runs (p₀ : ℕ) (u H : ℝ) (W : ℕ → ℝ) (f : Frame I v) :=
  let q := Real.log (p₀*u)
  Nonempty (Strategy p₀ u H W) ∧
  ∃ t : ℝ, 0 < t ∧ Tendsto (s q) atTop (𝓝 t) ∧ Tendsto (T q) atTop (𝓝 t) ∧
    (∀ j, s q j < t ∧ t < T q j) ∧
    ∃ S : Stage p₀ u H W 0 I, Initialized f S ∧
      ∀ rule : Strategy p₀ u H W, ∃ seq, Plays S rule seq

def Available (p₀ : ℕ) (W : ℕ → ℝ) (f : Frame I v) :=
  ∃ H, 1 ≤ H ∧ ∀ᶠ u in atTop, Runs p₀ u H W f

theorem seeded_tree :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {D v} {I : Labels}, Field D v →
      ∀ f : Frame I v, Available p₀ W f := by
  obtain ⟨W₀,hm,tree⟩ := physical_tree
  refine ⟨W₀,hm,?_⟩
  intro W mw hw p₀ hp D v I h f
  obtain ⟨H,hH,prepared⟩ := h.starts (show 1 ≤ p₀ by omega) f.pos
  refine ⟨H,hH,?_⟩
  filter_upwards [prepared,tree W mw hw p₀ hp H I f.distinct] with u hu build
  obtain ⟨pos,lo,hi,log,U,X,P,a⟩ := hu
  obtain ⟨pop,t,ht,h₁,h₂,br,step⟩ := build
  have grad (i : I.Index) : fderiv ℝ (U 0) (I.z i) (f.e i) =
      amplitude p₀ u f.d • (f.c i • f.e i + f.d • f.ν i) := by
    rw [a.initial,physical_scale,fderiv_const_smul_field,Pi.smul_apply,
      _root_.smul_apply,f.derivative]
  obtain ⟨S,⟨hU,hX,hP,axes⟩,exec⟩ := step a.input f.pos f.axis f.normal f.ortho grad
  refine ⟨pop,t,ht,h₁,h₂,br,S,⟨pos,lo,hi,log,?_,axes⟩,?_⟩
  · rwa [hU,hX,hP]
  · intro rule
    obtain ⟨seq,hs,_⟩ := exec rule
    exact ⟨seq,hs⟩

/-- Single-root initialization near any physical target, including
constant targets. No gradient, pressure or trajectory input. -/
theorem single_tree :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w : Vec3 → Vec3},
    ContDiff ℝ ∞ w → periodic (2*π) w → (∀ x, divergence w x = 0) →
    ∀ (z : Vec3) (ε : ℝ), 0 < ε →
    ∃ D v, Field D v ∧ Near v w ε ∧ ∃ f : Frame (single z) v, Available p₀ W f := by
  obtain ⟨W₀,hm,run⟩ := seeded_tree
  refine ⟨W₀,hm,?_⟩
  intro W mw hw p₀ hp w sw pw dw z ε he
  obtain ⟨D,v,h,near,⟨f⟩⟩ := single_seed sw pw dw z he
  exact ⟨D,v,h,near,f,run W mw hw p₀ hp h f⟩

end
end FractalPaper.Seed
