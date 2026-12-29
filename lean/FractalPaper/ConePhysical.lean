import FractalPaper.ConeTail
import FractalPaper.ConeModulus

/-! The terminal frame is unchanged by the physical time rescaling.
The same pair supplies the cone and the common directional quotients. -/

open Filter Set TorusEuler
open scoped Real Topology InnerProductSpace

namespace FractalPaper

/-- Only the scalar size of the cone changes under the physical clock.
Both the spatial radius and the relative tolerance are preserved. -/
theorem Limits.TerminalCone.physical {u X : Velocity} {T l : ℝ} {S : Set Vec3}
    {a k : Vec3 → Vec3} (cone : Limits.TerminalCone u X T S a k) (hl : 0 < l) :
    Limits.TerminalCone (physicalVelocity l u) (physicalFlow l X) (l*T) S a k := by
  intro R hR ε hε
  obtain ⟨r,hr,near⟩ := cone (l*R) (mul_pos hl hR) ε hε
  refine ⟨r,hr,?_⟩
  rw [physicalFlow_terminal hl]
  filter_upwards [(physicalTime_tendsto hl).eventually near] with s hs
  intro α hα x hx
  obtain ⟨B,hB,err⟩ := hs α hα x hx
  refine ⟨l⁻¹ * B,(le_inv_mul_iff₀ hl).mpr hB,?_⟩
  rw [physicalVelocity_deriv,mul_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
  exact (mul_le_mul_of_nonneg_left err (inv_nonneg.mpr hl.le)).trans_eq (by ring)

namespace Bands
noncomputable section

open Handover
open NormedSpace (normalize)
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

namespace Sample
variable (s : Sample p₀ W w z D n)

def A (y : Vec3) := (s.h.directions y).1
def K (y : Vec3) := (s.h.directions y).2

theorem frame : ∀ y ∈ s.X s.duration '' s.labels,
    ‖s.A y‖ = 1 ∧ ‖s.K y‖ = 1 ∧ ⟪s.K y,s.A y⟫_ℝ = 0 := by
  rw [s.final_map]
  exact fun _ hy => s.h.directions_frame hy

theorem logModulus :
    LogModulus s.A (s.X s.duration '' s.labels) ∧
    LogModulus s.K (s.X s.duration '' s.labels) := by
  rw [s.final_map]
  exact s.h.directions_logModulus.components

local notation "q₀" => Real.log (p₀*s.u)

/-- Every sufficiently late launch approximates the oriented pair
uniformly on the singular set, with the original stage index. -/
theorem frame_approx {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ j in atTop, ∀ y ∈ s.X s.duration '' s.labels,
      ∃ (i : (s.h.seq j).labels.Index),
        ∃ t ∈ Icc (Parameters.s q₀ j) (Parameters.T q₀ j),
          ‖s.A y - normalize ((s.h.seq j).stage.a i t)‖ +
            ‖s.K y - normalize ((s.h.seq j).stage.k i t)‖ ≤ δ := by
  have large := (s.h.start.synced (Classical.arbitrary s.I.Index)).large
  have lim : Tendsto (fun j => 412 * turn q₀ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (turn_zero large).const_mul 412
  rw [s.final_map]
  filter_upwards [lim.eventually (gt_mem_nhds pos)] with j hj
  rintro _ ⟨α,hα,rfl⟩
  let i := s.h.address α j
  have err := s.h.directions_tail hα i (s.h.address_close hα j)
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,max_le_iff] at err
  have hj' : 412 * turn q₀ j < δ := hj
  refine ⟨i,Parameters.s q₀ j,left_mem_Icc.mpr
    ((s.clock.bracket j).1.trans (s.clock.bracket j).2).le,?_⟩
  exact (add_le_add err.1 err.2).trans (by linarith only [hj'])

/-- The internal-time analytic input for exactly this sample. -/
abbrev InternalCone := Limits.TerminalCone s.h.velocity s.h.flow s.t s.h.labels s.A s.K

theorem physical_cone (cone : s.InternalCone) :
    Limits.TerminalCone s.U s.X s.duration s.labels s.A s.K :=
  cone.physical s.positive

/-- One spatial pair for all terminal points of the same sample. -/
abbrev Common : Prop :=
  Limits.CommonPair (s.U s.duration) (s.X s.duration '' s.labels) s.A s.K

theorem common (cone : s.InternalCone) (tilt : s.ActiveTilt (1 / 40)) : s.Common := by
  obtain ⟨j,hj⟩ := (s.frame_approx (δ := 1/40) (by norm_num)).exists
  exact tilt.common (s.physical_cone cone) (fun y hy => ⟨j,hj y hy⟩)

end Sample

/-- The family is already fixed. Its tail cutoff uses only tilt decay. -/
theorem Family.eventually_common (F : Family p₀ W w z D) :
    ∀ᶠ n in atTop, (F.sample n).InternalCone → (F.sample n).Common := by
  filter_upwards [F.eventually_tilt (δ := 1/40) (by norm_num)] with n tilt cone
  exact (F.sample n).common cone tilt

end
end Bands
end FractalPaper
