import FractalPaper.SliceTheorem

/-! Diagonal selection with further conditions on the initial scale. Every
condition may read the background, its frame and all constants fixed
before the scale. The second derivatives of the backgrounds stay bounded
along the family, which is used for sums over frequency blocks. -/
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

/-- The arguments are the diagonal index, the frame of the background,
the constant H of the seed and the initial frequency. -/
def Requirement := ∀ (_ : ℕ) {I : Labels} {V : Vec3 → Vec3}, Seed.Frame I V → ℝ → ℝ → Prop

/-- Available once the background is fixed. -/
def Requirement.Eventual (r : Requirement) : Prop :=
  ∀ (n : ℕ) {I : Labels} {V : Vec3 → Vec3} {K : ℝ}, Seed.Field K V →
    ∀ (f : Seed.Frame I V) (H : ℝ), 1 ≤ H → ∀ᶠ u in atTop, r n f H u

def Requirement.and (r s : Requirement) : Requirement := fun n _ _ f H u => r n f H u ∧ s n f H u

theorem Requirement.Eventual.and {r s : Requirement} (hr : r.Eventual) (hs : s.Eventual) :
    (r.and s).Eventual := fun n _ _ _ hK f H hH => (hr n hK f H hH).and (hs n hK f H hH)

def Sample.Meets (s : Sample p₀ W w z D n) (r : Requirement) : Prop := r n s.f s.H s.u

/-- The background data retained in addition to the original sample. -/
structure Sample.Tame (s : Sample p₀ W w z D n) (C : ℝ) : Prop where
  field : ∃ K, Seed.Field K s.V
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ (Seed.physical s.V)) x -
    fderiv ℝ (fderiv ℝ (Seed.physical w)) x‖ ≤ C
  single : Plain D s.c → Fintype.card s.I.Index = 1

def RichPick (p₀ : ℕ) (W : ℕ → ℝ) (w : Vec3 → Vec3) (z : Vec3) (D C : ℝ) :=
  ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ test, Allowed p₀ W D test → ∀ r : Requirement, r.Eventual →
    ∃ s : Sample p₀ W w z D n, s.duration ∈ Ioo 0 δ ∧ test s.u s.c ∧ s.Meets r ∧ s.Tame C

/-- One root suffices for the one-plane families, for all 0 ≤ D ≤ 2. -/
theorem rich_single :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w}, IsSmoothDivFree w → ∀ z,
      ∀ (D : ℝ) (hD : D ∈ Icc (0:ℝ) 2) (n : ℕ) (δ : ℝ), 0 < δ → ∀ test : ℝ → (ℕ → Pattern) → Prop,
      (∀ᶠ u in atTop, Schedule p₀ u W → test u fun _ => .single D hD) →
      ∀ r : Requirement, r.Eventual → ∃ s : Sample p₀ W w z D n, s.duration ∈ Ioo 0 δ ∧
        test s.u s.c ∧ s.Meets r ∧ s.Tame 1 := by
  obtain ⟨W₀,hw,make⟩ := single_geometry
  refine ⟨W₀,hw,?_⟩
  intro W mw lw p₀ hp w sw z D hD n δ hd test ok r hr
  have pos := inv_pos.mpr (sliceIndex_pos n)
  obtain ⟨smooth,per,div,_⟩ := physical_target sw
  obtain ⟨_,V,field,near,f,H,hH,run⟩ := make W mw lw p₀ hp smooth per div ((2*π) • z) _ pos
  obtain ⟨u,⟨a,t,clock,all⟩,small,⟨time,rad⟩,freq,accept,meets⟩ :=
    (run.and ((eventual_sliceSmall hp mw H f.pos n).and
      ((eventual_duration (W := W) hp f.pos (lt_min hd pos)).and
      ((eventually_ge_atTop (sliceIndex n)).and (ok.and (hr n field f H hH)))))).exists
  have tc := accept a
  have which : Prescription D fun _ => .single D hD := .lower hD
  obtain ⟨h,_⟩ := all _ _ which
  let s : Sample p₀ W w z D n :=
    ⟨_,V,f,u,H,t,a,_,h,clock,which,.one h ⟨hD,rfl⟩,hH,small,freq,near.first,
      (lt_min_iff.mp rad).2,fun _ => by
        change ‖(2*π) • z - (2*π) • z‖ ≤ _
        simpa using pos.le⟩
  refine ⟨s,⟨s.time_pos,short_time clock h.init.positive h.init.upper
    (lt_min_iff.mp time).1⟩,tc,meets,⟨_,field⟩,fun x => (near.second x).trans ?_,
    fun _ => Fintype.card_unit⟩
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

/-- Placements other than the one-plane families use four roots. -/
theorem rich_four :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w}, IsSmoothDivFree w → ∀ z, ∃ C : ℝ, ∀ (D : ℝ) (n : ℕ) (δ : ℝ), 0 < δ →
      ∀ test : ℝ → (ℕ → Pattern) → Prop,
      (∃ᶠ u in atTop, Schedule p₀ u W ∧ ∃ c, Prescription D c ∧ ¬Plain D c ∧ test u c) →
      ∀ r : Requirement, r.Eventual → ∃ s : Sample p₀ W w z D n, s.duration ∈ Ioo 0 δ ∧
        test s.u s.c ∧ s.Meets r ∧ s.Tame C := by
  obtain ⟨W₀,hw,make⟩ := four_geometry
  refine ⟨W₀,hw,?_⟩
  intro W mw lw p₀ hp w sw z
  obtain ⟨smooth,per,div,_⟩ := physical_target sw
  obtain ⟨b,M,hM,run⟩ := make W mw lw p₀ hp smooth per div ((2*π) • z)
  refine ⟨1+M,fun D n δ hδ test ok r hr => ?_⟩
  have pos := inv_pos.mpr (sliceIndex_pos n)
  have scales (B : ℝ) : ∀ᶠ N in atTop, B*mesh N < (sliceIndex n)⁻¹ := by
    have e := mesh_limit.const_mul B
    rw [mul_zero] at e
    exact e.eventually (gt_mem_nhds pos)
  obtain ⟨N,⟨F,H,hH,runF⟩,near,loc⟩ := (run.and ((scales (1+M)).and (scales 4))).exists
  obtain ⟨u,⟨-,c,which,mixed,tc⟩,⟨a,t,clock,all⟩,small,⟨time,rad⟩,freq,meets⟩ :=
    (ok.and_eventually (runF.and ((eventual_sliceSmall hp mw H F.frame.pos n).and
      ((eventual_duration (W := W) hp F.frame.pos (lt_min hδ pos)).and
      ((eventually_ge_atTop (sliceIndex n)).and
        (hr n F.valid F.frame H hH)))))).exists
  obtain ⟨h,_,obs⟩ := all _ _ which
  let s : Sample p₀ W w z D n :=
    ⟨_,_,F.frame,u,H,t,a,c,h,clock,which,.four F h (which.positive mixed) obs,hH,small,freq,
      fun x => (F.close x).1.trans near.le,(lt_min_iff.mp rad).2,
      fun i => (F.data.near i).trans loc.le⟩
  exact ⟨s,⟨s.time_pos,short_time clock h.init.positive h.init.upper
    (lt_min_iff.mp time).1⟩,tc,meets,⟨_,F.valid⟩,fun x => (F.close x).2,
    fun plain => (mixed plain).elim⟩

/-- One threshold and one bound on the second derivatives of the
backgrounds serve all dimensions, placements and scale conditions. -/
theorem rich_all :
    ∃ W₀ : ℕ → ℝ, Monotone W₀ ∧ ∀ W : ℕ → ℝ, Monotone W → W₀ ≤ W →
    ∀ p₀ : ℕ, 400^3 ≤ p₀ → ∀ {w}, IsSmoothDivFree w → ∀ z, ∃ C : ℝ, ∀ D : ℝ, 0 ≤ D →
      RichPick p₀ W w z D C := by
  obtain ⟨A,ma,one⟩ := rich_single
  obtain ⟨B,mb,four⟩ := rich_four
  refine ⟨A ⊔ B,ma.sup mb,?_⟩
  intro W mw lw p₀ hp w sw z
  obtain ⟨C,hC⟩ := four W mw (le_sup_right.trans lw) p₀ hp sw z
  refine ⟨max 1 C,fun D hd => ?_⟩
  intro n δ hδ test ok r hr
  have widen {E : ℝ} (le : E ≤ max 1 C) (h : ∃ s : Sample p₀ W w z D n, s.duration ∈ Ioo 0 δ ∧
      test s.u s.c ∧ s.Meets r ∧ s.Tame E) : ∃ s : Sample p₀ W w z D n, s.duration ∈ Ioo 0 δ ∧
      test s.u s.c ∧ s.Meets r ∧ s.Tame (max 1 C) := by
    obtain ⟨s,ht,hc,hm,tame⟩ := h
    exact ⟨s,ht,hc,hm,tame.field,fun x => (tame.second x).trans le,tame.single⟩
  by_cases plain : ∃ hD : D ∈ Icc (0:ℝ) 2,
      ∀ᶠ u in atTop, Schedule p₀ u W → test u fun _ => .single D hD
  · obtain ⟨hD,h⟩ := plain
    exact widen (le_max_left _ _) (one W mw (le_sup_left.trans lw) p₀ hp sw z D hD n δ hδ test h r hr)
  · refine widen (le_max_right _ _) (hC D n δ hδ test (fun none => plain ?_) r hr)
    have only : ∀ᶠ u in atTop, Schedule p₀ u W → ∃ c, Plain D c ∧ test u c := by
      filter_upwards [ok,none] with u hu no a
      obtain ⟨c,which,tc⟩ := hu a
      exact ⟨c,by_contra fun m => no ⟨a,c,which,m,tc⟩,tc⟩
    obtain ⟨u,h,a⟩ := (only.and (eventual_schedule W hp)).exists
    obtain ⟨_,⟨hD,-⟩,-⟩ := h a
    refine ⟨hD,only.mono fun u hu a => ?_⟩
    obtain ⟨c,⟨_,rfl⟩,tc⟩ := hu a
    exact tc

/-- The diagonal family used by all quantitative assertions. The pattern
test may vary with the index, as before. -/
theorem RichPick.select {C : ℝ} (pick : RichPick p₀ W w z D C) (hw : IsSmoothDivFree w)
    (test : ℕ → ℝ → (ℕ → Pattern) → Prop) (ok : ∀ n, Allowed p₀ W D (test n))
    (r : Requirement) (hr : r.Eventual) :
    ∃ F : Family p₀ W w z D, ∀ n, test n (F.sample n).u (F.sample n).c ∧
      (F.sample n).Meets r ∧ (F.sample n).Tame C := by
  let A (n : ℕ) := {s : Sample p₀ W w z D n // test n s.u s.c ∧ s.Meets r ∧ s.Tame C}
  have choose (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ s : A n, s.val.duration ∈ Ioo 0 δ := by
    obtain ⟨s,t,h⟩ := pick n δ hδ (test n) (ok n) r hr
    exact ⟨⟨s,h⟩,t⟩
  obtain ⟨g,lt,lim⟩ := choose_decreasing (fun n (s : A n) => s.val.duration) choose
  exact ⟨⟨hw,fun n => (g n).val,lt,lim⟩,fun n => (g n).property⟩

/-- A property of the whole family that follows from conditions on the
initial scale alone. The test records the placement of the children. -/
def Attainable (p₀ : ℕ) (W : ℕ → ℝ) (w : Vec3 → Vec3) (z : Vec3) (D C : ℝ)
    (test : ℝ → (ℕ → Pattern) → Prop) (P : (ℕ → Velocity) → (ℕ → ℝ) → Prop) : Prop :=
  ∃ r : Requirement, r.Eventual ∧ ∀ F : Family p₀ W w z D,
    (∀ n, test (F.sample n).u (F.sample n).c ∧ (F.sample n).Meets r ∧ (F.sample n).Tame C) →
      P F.U F.T

variable {C : ℝ} {test : ℝ → (ℕ → Pattern) → Prop} {P R : (ℕ → Velocity) → (ℕ → ℝ) → Prop}

theorem Attainable.and (hp : Attainable p₀ W w z D C test P)
    (hr : Attainable p₀ W w z D C test R) :
    Attainable p₀ W w z D C test (fun u T => P u T ∧ R u T) := by
  obtain ⟨r,er,p⟩ := hp
  obtain ⟨s,es,q⟩ := hr
  exact ⟨r.and s,er.and es,fun F h =>
    ⟨p F fun n => ⟨(h n).1,(h n).2.1.1,(h n).2.2⟩,q F fun n => ⟨(h n).1,(h n).2.1.2,(h n).2.2⟩⟩⟩

theorem Attainable.mono (hp : Attainable p₀ W w z D C test P) (h : ∀ u T, P u T → R u T) :
    Attainable p₀ W w z D C test R := by
  obtain ⟨r,er,p⟩ := hp
  exact ⟨r,er,fun F m => h _ _ (p F m)⟩

/-- Properties of each single solution need no condition on the scale. -/
theorem Attainable.of_all (h : ∀ F : Family p₀ W w z D,
    (∀ n, test (F.sample n).u (F.sample n).c) → P F.U F.T) :
    Attainable p₀ W w z D C test P :=
  ⟨fun _ _ _ _ _ _ => True,fun _ _ _ _ _ _ _ _ => Eventually.of_forall fun _ => trivial,
    fun F m => h F fun n => (m n).1⟩

end
end FractalPaper.Bands
