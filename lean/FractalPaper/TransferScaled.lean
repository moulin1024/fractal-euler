import FractalPaper.TransferCoordinates

/-! The exact covector and amplitude equations on the rescaled
interval, including the two endpoints. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

def physical (s Ω t : ℝ) := s + t / Ω

variable {s T l M Ω : ℝ} {I : Set ℝ} {A : ℝ → Op} {a k : ℝ → Vec3}
  {o : ℝ → Axes} {C : ℝ → Mat}

theorem physical_mem (s : ℝ) (hΩ : 0 < Ω) :
    MapsTo (physical s Ω) (Icc 0 T) (Icc s (physical s Ω T)) := by
  intro t ht
  exact ⟨le_add_of_nonneg_right (div_nonneg ht.1 hΩ.le),
    add_le_add_right (div_le_div_of_nonneg_right ht.2 hΩ.le) _⟩

theorem physical_deriv (s Ω t : ℝ) (I : Set ℝ) :
    HasDerivWithinAt (physical s Ω) (1/Ω) I t :=
  (((hasDerivAt_id' t).div_const Ω).const_add s).hasDerivWithinAt

theorem Pair.scaled (h : Pair I A a k) (rot : Rotating I o C)
    (htime : MapsTo (physical s Ω) (Icc 0 T) I) (hl : 0 < l) (M : ℝ) :
    Scaled T l
      (fun r => let t := physical s Ω r; conj l Ω (entries (o t) (A t) - C t))
      (fun r => let t := physical s Ω r; conj l Ω (entries (o t) (A t) + C t))
      (fun r => let t := physical s Ω r; zeta l (o t) (k t))
      (fun r => let t := physical s Ω r; amp l M (o t) (a t)) := by
  constructor
  · intro r hr i
    have ht := htime hr
    have hd := ((rot.rate _ ht i).inner ℝ (h.covector _ ht)).const_mul (stretch l i)
    refine (hd.comp r (physical_deriv s Ω r _) htime).congr_deriv ?_
    dsimp only
    rw [add_comm,proj_rate_adjoint (rot.orth _ ht),zeta_mv hl]
    ring
  · intro r hr i
    have ht := htime hr
    have hd := (((rot.rate _ ht i).inner ℝ (h.wave _ ht)).const_mul (l/M)).div_const (stretch l i)
    refine (hd.comp r (physical_deriv s Ω r _) htime).congr_deriv ?_
    dsimp only
    have ho := rot.orth _ ht
    rw [add_comm,proj_rate_wave ho (rot.skew _ ht),rhs,amp_mv hl,
      spinning_add _ _ _ _ _ _ _ ho hl,metric_dot ho hl,metric_apply hl]
    ring
  · intro r hr
    dsimp only
    rw [amp_dot (rot.orth _ (htime hr)) hl,h.ortho _ (htime hr),mul_zero]

end
end FractalPaper.Handover
