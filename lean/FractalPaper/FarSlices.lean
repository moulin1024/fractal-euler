import TorusEuler.OffOriginLimits

/-! Compact terminal traces for arbitrary spatial regions. The subtype
of preterminal times lets a pressure estimate use smoothness for every
index without imposing global smoothness on the terminal slice. -/

open Filter Set TorusEuler
open scoped Topology

namespace FractalPaper.Bands

variable {T : ℝ}

section Continuous

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {u : ℝ → X → Y} {Ω K : Set X}

theorem terminal_slice (hT : 0 < T)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Ω))
    (hK : IsCompact K) (hsub : K ⊆ Ω) :
    TendstoUniformlyOn u (u T) (𝓝[<] T) K := by
  rw [← nhdsWithin_Ico_eq_nhdsLT hT]
  exact tendstoUniformlyOn_terminal_of_continuousOn hT.le hK
    (hu.mono (prod_mono_right hsub))

end Continuous

section Spatial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → E → F} {Ω K : Set E}

theorem terminal_jets (hT : 0 < T)
    (hu : ∀ m : ℕ, ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ m (u z.1) z.2)
      (Icc 0 T ×ˢ Ω)) (hK : IsCompact K) (hsub : K ⊆ Ω) (m : ℕ) :
    TendstoUniformlyOn (fun s => iteratedFDeriv ℝ m (u s))
      (iteratedFDeriv ℝ m (u T)) (𝓝[<] T) K :=
  terminal_slice (u := fun s => iteratedFDeriv ℝ m (u s)) hT (hu m) hK hsub

end Spatial

end FractalPaper.Bands
