import FractalPaper.TransferOutput
import FractalPaper.TransferForce
import FractalPaper.TransferIdentity
import FractalPaper.TransferNumerator

/-! The two coupling expansions use the moving-frame equations and
the real, unperturbed parent axes throughout. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

namespace Window
variable (h : Window s T l M Ω κ b J ε A E a k)
include h

theorem expansion (d : Daughter s T l M Ω η A E a k u v)
    {z w : ℝ → ℝ} (f : IsFrozenAmplitude κ T z w) (hη : z 0 = η)
    (hs : ε*J^20 ≤ 1/10000000000000000) (r : ℝ) (hr : r ∈ Icc 0 T) :
    ∃ B N P S, Expansion b κ r (w r/z r) J ε (coupling s Ω (drive A a k E) u v r) B N P S := by
  let t := physical s Ω r
  let p := coordinatesK s Ω l a k v
  let y := coordinatesA s Ω l M a k u
  have ht := physical_mem s h.speed_pos hr
  have q := h.accurate d
  obtain ⟨ec,pc,_,_⟩ := q.cov r hr
  obtain ⟨hy,hα,hψ,ha,hu⟩ := direction f h.positive h.cap hr h.length q.nonneg q.small
    (q.amplitude f hη r hr) ec (q.ortho r hr)
  obtain ⟨_,hp,ep,hk,_,es,_⟩ := q.gain f hη r hr
  obtain ⟨ha',hu'⟩ := frozen_direction_bounds f h.positive h.cap hr h.length
  have ho := h.parent.orthonormal ht
  have hem : M = 2*b*l^2 := by rw [h.mass,h.speed]; ring
  have hc := physical_couplings (A := A t) (E := E t) h.pos h.stretch hem ho
    (show p r = zeta l (axes (a t) (k t)) (v t) from rfl)
    (show y r = amp l M (axes (a t) (k t)) (u t) from rfl) hy
  obtain ⟨h₀,h₁,h₂⟩ := force_budget h.pos h.one h.long ho (h.size t ht) ha hu hα
  obtain ⟨eb,en⟩ := numerator_budget h.positive (by linarith only [h.cap]) h.long h.one
    h.inv hs pc ec ha hu ha' hu' hα hψ h₀ h₁ h₂
  obtain ⟨eb',en'⟩ := frozen_couplings κ r (w r/z r)
  rw [eb'] at eb
  rw [en'] at en
  exact ⟨_,_,_,_,hc.1,hc.2,hp,hk,eb,en,ep,es⟩

end Window

end
end FractalPaper.Handover
