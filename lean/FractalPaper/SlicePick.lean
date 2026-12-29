import FractalPaper.SliceSample
import FractalPaper.SliceThreshold

/-! Scale choice for one member. The placement rule may depend on the
chosen initial frequency and all the external thresholds. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory
open scoped NNReal ENNReal ContDiff

open Handover
variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

open Endpoint.Period Four

/-- Extra restrictions on the pattern can be imposed after fixing
the clock. For example, choose the upper branch at dimension two. -/
def Allowed (p₀ : ℕ) (W : ℕ → ℝ) (D : ℝ)
    (test : ℝ → (ℕ → Pattern) → Prop) : Prop :=
  ∀ᶠ u in atTop, Schedule p₀ u W → ∃ c, Prescription D c ∧ test u c

theorem any_allowed (hd : D ∈ Icc (0:ℝ) 3) :
    Allowed p₀ W D (fun _ _ => True) := by
  obtain ⟨c,hc⟩ := standard hd
  exact Eventually.of_forall fun _ _ => ⟨c,hc,trivial⟩

theorem short_time {u t δ d : ℝ} (clock : Clock p₀ u t)
    (pos : 0 < Seed.amplitude p₀ u d) (upper : Seed.amplitude p₀ u d ≤ 2/d)
    (short : 2/d * Parameters.T (Real.log (p₀*u)) 0 < δ) :
    Seed.amplitude p₀ u d*t < δ :=
  (mul_le_mul upper (clock.bracket 0).2.le clock.pos.le (pos.le.trans upper)).trans_lt short

def Pick (p₀ : ℕ) (W : ℕ → ℝ) (w : Vec3 → Vec3) (z : Vec3) (D : ℝ) :=
  ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ test, Allowed p₀ W D test →
    ∃ s : Sample p₀ W w z D n, s.duration ∈ Ioo 0 δ ∧ test s.u s.c

theorem pick_single :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w}, IsSmoothDivFree w → ∀ z, Pick p₀ W w z 0 := by
  obtain ⟨W₀,hw,make⟩ := single_geometry
  refine ⟨W₀,hw,?_⟩
  intro W mw lw p₀ hp w sw z n δ hd test ok
  have pos := inv_pos.mpr (sliceIndex_pos n)
  obtain ⟨smooth,per,div,_⟩ := physical_target sw
  obtain ⟨_,V,_,near,f,H,hH,run⟩ := make W mw lw p₀ hp smooth per div ((2*π) • z) _ pos
  obtain ⟨u,⟨a,t,clock,all⟩,small,⟨time,rad⟩,freq,accept⟩ :=
    (run.and ((eventual_sliceSmall hp mw H f.pos n).and
      ((eventual_duration (W := W) hp f.pos (lt_min hd pos)).and
      ((eventually_ge_atTop (sliceIndex n)).and ok)))).exists
  obtain ⟨c,which,tc⟩ := accept a
  obtain ⟨h,_⟩ := all _ _ which
  let s : Sample p₀ W w z 0 n :=
    ⟨_,V,f,u,H,t,a,c,h,clock,which,.one h (by_contra fun m => (which.positive m).false),hH,small,freq,near.first,
      (lt_min_iff.mp rad).2,fun _ => by
        change ‖(2*π) • z - (2*π) • z‖ ≤ _
        simpa using pos.le⟩
  exact ⟨s,⟨s.time_pos,short_time clock h.init.positive h.init.upper
    (lt_min_iff.mp time).1⟩,tc⟩

theorem pick_four :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w}, IsSmoothDivFree w → ∀ z, ∀ D : ℝ, 0 < D →
      Pick p₀ W w z D := by
  obtain ⟨W₀,hw,make⟩ := four_geometry
  refine ⟨W₀,hw,?_⟩
  intro W mw lw p₀ hp w sw z D hd n δ hδ test ok
  have pos := inv_pos.mpr (sliceIndex_pos n)
  obtain ⟨smooth,per,div,_⟩ := physical_target sw
  obtain ⟨b,M,hM,run⟩ := make W mw lw p₀ hp smooth per div ((2*π) • z)
  have scales (B : ℝ) : ∀ᶠ N in atTop, B*mesh N < (sliceIndex n)⁻¹ := by
    have e := mesh_limit.const_mul B
    rw [mul_zero] at e
    exact e.eventually (gt_mem_nhds pos)
  obtain ⟨N,⟨F,H,hH,runF⟩,near,loc⟩ := (run.and ((scales (1+M)).and (scales 4))).exists
  obtain ⟨u,⟨a,t,clock,all⟩,small,⟨time,rad⟩,freq,accept⟩ :=
    (runF.and ((eventual_sliceSmall hp mw H F.frame.pos n).and
      ((eventual_duration (W := W) hp F.frame.pos (lt_min hδ pos)).and
      ((eventually_ge_atTop (sliceIndex n)).and ok)))).exists
  obtain ⟨c,which,tc⟩ := accept a
  obtain ⟨h,_,obs⟩ := all _ _ which
  let s : Sample p₀ W w z D n :=
    ⟨_,_,F.frame,u,H,t,a,c,h,clock,which,.four F h hd obs,hH,small,freq,
      fun x => (F.close x).1.trans near.le,(lt_min_iff.mp rad).2,
      fun i => (F.data.near i).trans loc.le⟩
  exact ⟨s,⟨s.time_pos,short_time clock h.init.positive h.init.upper
    (lt_min_iff.mp time).1⟩,tc⟩

theorem pick_all :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w}, IsSmoothDivFree w → ∀ z, ∀ D : ℝ, 0 ≤ D →
      Pick p₀ W w z D := by
  obtain ⟨A,ma,one⟩ := pick_single
  obtain ⟨B,mb,four⟩ := pick_four
  refine ⟨A ⊔ B,ma.sup mb,?_⟩
  intro W mw lw p₀ hp w sw z D hd
  rcases hd.eq_or_lt with rfl|pos
  · exact one W mw (le_sup_left.trans lw) p₀ hp sw z
  exact four W mw (le_sup_right.trans lw) p₀ hp sw z D pos

end
end FractalPaper.Bands
