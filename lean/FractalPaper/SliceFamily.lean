import FractalPaper.SlicePick
import FractalPaper.SliceSelect

/-! The diagonal choice retains all the data of each realization. It
can enforce additional restrictions on the patterns before the exponents
of the gauge are specified. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

structure Family (p₀ : ℕ) (W : ℕ → ℝ) (w : Vec3 → Vec3) (z : Vec3) (D : ℝ) where
  target : IsSmoothDivFree w
  sample : ∀ n, Sample p₀ W w z D n
  decreasing : StrictAnti fun n => (sample n).duration
  time : Tendsto (fun n => (sample n).duration) atTop (𝓝 0)

/-- The extra predicate can vary with the diagonal index. -/
theorem Pick.select (pick : Pick p₀ W w z D) (hw : IsSmoothDivFree w)
    (test : ℕ → ℝ → (ℕ → Pattern) → Prop) (ok : ∀ n, Allowed p₀ W D (test n)) :
    ∃ F : Family p₀ W w z D, ∀ n, test n (F.sample n).u (F.sample n).c := by
  let A (n : ℕ) := {s : Sample p₀ W w z D n // test n s.u s.c}
  have choose (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ s : A n, s.val.duration ∈ Ioo 0 δ := by
    obtain ⟨s,t,h⟩ := pick n δ hδ (test n) (ok n)
    exact ⟨⟨s,h⟩,t⟩
  obtain ⟨g,lt,lim⟩ := choose_decreasing (fun n (s : A n) => s.val.duration) choose
  exact ⟨⟨hw,fun n => (g n).val,lt,lim⟩,fun n => (g n).property⟩

namespace Family
variable (F : Family p₀ W w z D)
def U (n : ℕ) := (F.sample n).U
def T (n : ℕ) := (F.sample n).duration
def P (n : ℕ) := (F.sample n).P
def X (n : ℕ) := (F.sample n).X
def S (n : ℕ) := (F.sample n).labels

theorem scale : Tendsto (fun n => (F.sample n).u) atTop atTop :=
  tendsto_atTop_mono (fun n => (F.sample n).freq) sliceIndex_tendsto

theorem fixed_time_stealth :
    ∀ b > (0:ℝ), ∀ γ > (0:ℝ), Tendsto (fun n => ⨆ t ∈ Icc 0 (F.T n),
      ∫⁻ x, ENNReal.ofReal (orliczPsi b γ (deviation (F.U n) w t x))
        ∂torusMeasure) atTop (𝓝 0) := by
  let G (n : ℕ) (b γ : ℝ) := ⨆ t ∈ Icc 0 (F.T n),
    ∫⁻ x, ENNReal.ofReal (orliczPsi b γ (deviation (F.U n) w t x)) ∂torusMeasure
  refine slice_limit G ?_
  intro n hn b γ hb hγ bn gn
  let s := F.sample n
  have he := s.h.slice_estimate s.which s.clock s.card s.size s.near s.small hn hb hγ bn gn
  rw [(physical_target F.target).2.2.2] at he
  exact he

end Family

end
end FractalPaper.Bands
