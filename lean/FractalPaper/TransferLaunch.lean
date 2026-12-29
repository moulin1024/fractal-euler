import FractalPaper.TransferDriver
import FractalPaper.TransferExist
import FractalPaper.TransferRows

/-! Launch and stability on the whole transfer window. T denotes the
upper end of the rescaled window, including any extension. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

def drive (A : ℝ → Op) (a k : ℝ → Vec3) (E : ℝ → Op) : ℝ → Op :=
  fun t => driver (A t) (a t) (k t) (E t)

def slab (s Ω T : ℝ) := Icc s (physical s Ω T)

theorem Pair.drive_cont {I : Set ℝ} (h : Pair I A a k) (hA : ContinuousOn A I)
    (hE : ContinuousOn E I) : ContinuousOn (drive A a k E) I := by
  have ha := HasDerivWithinAt.continuousOn h.wave
  have hk := HasDerivWithinAt.continuousOn h.covector
  have hi := (innerSL ℝ).continuous.comp_continuousOn hk
  have hr : ContinuousOn (fun t => rankOne ℝ (a t) (k t)) I :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := Vec3)).continuous
      |>.comp_continuousOn (hi.prodMk ha)
  exact (hA.add hr).add hE

structure Window (s T l M Ω κ b J ε : ℝ) (A E : ℝ → Op) (a k : ℝ → Vec3) : Prop where
  duration : 0 ≤ T
  pos : 0 < b
  stretch : 0 < l
  speed : Ω = 2*b*l
  mass : M = Ω*l
  positive : 0 < κ
  cap : κ ≤ 1/100
  length : 1+T ≤ J
  small : ε*J^20 ≤ 1/10000000000
  parent : Pair (slab s Ω T) A a k
  cont : ContinuousOn A (slab s Ω T)
  error : ContinuousOn E (slab s Ω T)
  size : ∀ t ∈ slab s Ω T, errSize l M b κ (A t) (a t) (k t) (E t) ≤ ε

structure Daughter (s T l M Ω η : ℝ) (A E : ℝ → Op) (a k u v : ℝ → Vec3) : Prop where
  pair : Pair (slab s Ω T) (drive A a k E) u v
  amplitude : u s = initialA l M η (axes (a s) (k s))
  covector : v s = initialK (axes (a s) (k s))

def coordinatesK (s Ω l : ℝ) (a k v : ℝ → Vec3) (r : ℝ) : Col :=
  let t := physical s Ω r
  zeta l (axes (a t) (k t)) (v t)

def coordinatesA (s Ω l M : ℝ) (a k u : ℝ → Vec3) (r : ℝ) : Col :=
  let t := physical s Ω r
  amp l M (axes (a t) (k t)) (u t)

namespace Window
variable (h : Window s T l M Ω κ b J ε A E a k)
include h

theorem speed_pos : 0 < Ω := h.speed.symm ▸ mul_pos (mul_pos (by norm_num) h.pos) h.stretch
theorem mass_pos : 0 < M := h.mass.symm ▸ mul_pos h.speed_pos h.stretch
theorem long : 1 ≤ J := by linarith only [h.length,h.duration]
theorem start : s ∈ slab s Ω T :=
  left_mem_Icc.mpr (le_add_of_nonneg_right (div_nonneg h.duration h.speed_pos.le))

theorem inv : l⁻¹ ≤ ε := (inv_le_err h.stretch h.pos).trans (h.size s h.start)
theorem nonneg : 0 ≤ ε := (inv_nonneg.mpr h.stretch.le).trans h.inv

theorem power {i : ℕ} (hi : i ≤ 20) : ε*J^i ≤ 1/10000000000 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.long hi) h.nonneg).trans h.small

theorem one : 1 ≤ l := by
  have he := h.power (Nat.zero_le _)
  rw [pow_zero,mul_one] at he
  exact (inv_le_one₀ h.stretch).mp (h.inv.trans (he.trans (by norm_num)))

theorem launch (hη : 0 < η) : ∃ u v, Daughter s T l M Ω η A E a k u v := by
  obtain ⟨ha,hk,ho⟩ := initial_transverse (h.parent.orthonormal h.start) h.stretch h.mass_pos hη
  obtain ⟨u,v,q,hu,hv⟩ := exists_pair h.start.2 (h.parent.drive_cont h.cont h.error) ha hk ho
  exact ⟨u,v,q,hu,hv⟩

theorem unique {u' v' : ℝ → Vec3} (d : Daughter s T l M Ω η A E a k u v)
    (d' : Daughter s T l M Ω η A E a k u' v') :
    EqOn u u' (slab s Ω T) ∧ EqOn v v' (slab s Ω T) :=
  d.pair.unique_of_mem d'.pair ordConnected_Icc h.start (h.parent.drive_cont h.cont h.error)
    (d.amplitude.trans d'.amplitude.symm) (d.covector.trans d'.covector.symm)

end Window

end
end FractalPaper.Handover
