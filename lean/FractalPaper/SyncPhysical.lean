import FractalPaper.SyncTree

/-! Synchronization on the common physical schedule with ABC's dyadic
cutoff and the prescribed initial jets. Longitudinal components may be
different at every root. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

open Endpoint Control Control.Seed Parameters

theorem physical_tree :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ (Hv : ℝ) (I : Labels),
    (∀ i j, i ≠ j → ∀ n, I.z i-I.z j+(2*π) • latticeVector n ≠ 0) →
    ∀ᶠ u : ℝ in atTop,
      let q := Real.log (p₀*u)
      let κ := refK q 0
      Nonempty (Strategy p₀ u Hv W) ∧
      ∃ t : ℝ, 0 < t ∧ Tendsto (s q) atTop (𝓝 t) ∧ Tendsto (T q) atTop (𝓝 t) ∧
        (∀ j, s q j < t ∧ t < T q j) ∧
        ∀ {U X P} {e ν : I.Index → Vec3} {c : I.Index → ℝ} {d : ℝ},
          InputStep (Real.exp u) (M q 0) (Hv+2) Hv (T q 0) p₀ U X P →
          0 < d → (∀ i, ‖e i‖ = 1) → (∀ i, ‖ν i‖ = 1) → (∀ i, ⟪e i,ν i⟫_ℝ = 0) →
          (∀ i, fderiv ℝ (U 0) (I.z i) (e i) =
            (Real.sqrt (1 + κ^2) / d) • (c i • e i + d • ν i)) →
          ∃ S : Stage p₀ u Hv W 0 I,
            Begins U X P (fun i => M q 0 • e i)
              (fun i => Roots.initial κ (ν i) (cross3 (e i) (ν i))) S ∧
            ∀ rule : Strategy p₀ u Hv W, ∃ seq, Plays S rule seq ∧
              ∀ j (i : (seq j).labels.Index),
                let B := (seq j).stage
                |B.primary i - 1| ≤ 4000*Real.exp (-(q^2)) ∧
                |Real.log (B.relative i / refK q j)| ≤ 301000*Real.exp (-(q^2)/2) ∧
                3/4 ≤ B.primary i ∧ B.primary i ≤ 5/4 := by
  obtain ⟨G⟩ := dyadic_gate
  refine ⟨G.W,G.mono,?_⟩
  intro W hm hw p₀ hp Hv I hz
  filter_upwards [tree_sync G hp hm hw Hv I hz] with u hu
  obtain ⟨_,pop,t,pos,st,Tt,bt,run⟩ := hu
  refine ⟨pop,t,pos,st,Tt,bt,?_⟩
  intro U X P e ν c d inp hd he hn ho grad
  obtain ⟨S,h,exec⟩ := run inp (fun i =>
    root_axes (κ := refK (Real.log (p₀*u)) 0) (he i) (hn i) (ho i) hd (Real.exp_pos _) rfl (grad i))
  refine ⟨S,h,fun rule => ?_⟩
  obtain ⟨seq,hseq⟩ := exec rule
  exact ⟨seq,hseq,fun j => (seq j).stage.uniform⟩

end
end FractalPaper.Handover
