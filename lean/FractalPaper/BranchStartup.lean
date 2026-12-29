import FractalPaper.BranchRemainder
import FractalPaper.BranchGraph

/-! Startup estimates from the activation interval. At a fixed time
only the seed forcing is tested for smallness. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

open HierarchySmoothProfile
variable {ε : ℝ} {m : ℕ}

theorem phase_support (d : Frame T L K H U X k) {f : SP T k} {S : Set Vec3}
    (hc : IsClosed S) (hf : f ∈ inactiveSubmodule T k ℝ τ S) :
    d.op.phaseGrad f ∈ inactiveSubmodule T k Vec3 τ S := by
  intro x hx
  change (phaseGradient d.bg.pos d.κ.val.val f.val.val).val x = 0
  rw [phaseGradient_apply _ _ _ hx.1,
    fderivWithin_eq_zero_on_inactive d.bg.pos hc f.val.val hf hx]
  simp

theorem startup_piece (i : ι) : c.Piece i s.startup (s.leadF c p.active i) := by
  have hv : c.Piece i s.seed.V (s.leadV c p.active i) := by
    rw [← s.leading.1]
    exact s.leading_piece c p.active i
  refine (hv.material s.d).add ⟨phase_support s.d (c.closed i) ?_,?_⟩
  · rintro ⟨t,x,θ⟩ hx
    exact c.off_pressure i (hx.2.resolve_left (not_lt.mpr hx.1.1.1)) _ t θ
  rw [← map_sub]
  apply phase_support s.d (c.closed_others i)
  rintro ⟨t,x,θ⟩ hx
  have hn : x ∉ c.others i := hx.2.resolve_left (not_lt.mpr hx.1.1.1)
  change s.seed.p.val.val.val (t,x,θ) - c.pressurePart i s.seed.p (t,x,θ) = 0
  by_cases h : x ∈ c.S i
  · rw [c.on_pressure i h,sub_self]
  have hu : x ∉ ⋃ j, c.S j := by
    intro hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    by_cases he : i = j
    · exact h (he.symm ▸ hj)
    exact hn (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  have he : s.seed.p.val.val.val (t,x,θ) = 0 :=
    p.active.seedP (x := (t,x,θ)) ⟨hx.1,.inr hu⟩
  rw [c.off_pressure i h,he,sub_zero]

def Tiny (ε : ℝ) :=
  ∀ i t, t ∈ Icc τ T → ε < p.β i t → ∀ x θ, (s.leadF c p.active i).val.val.val (t,x,θ) = 0

include p in
theorem startup_before (t : ℝ) (ht : t ∈ I(T)) (he : t < τ) (x : Vec3) (θ : ℝ) :
    s.startup.val.val.val (t,x,θ) = 0 := by
  have hc := isClosed_iUnion_of_finite c.closed
  have hv := (inactiveLaws s.d.bg.pos hc s.d.G s.d.M s.d.κ s.d.independent).material
    (mem_inactiveSubmodule.mpr p.active.seedV)
  have hp := phase_support s.d hc (mem_inactiveSubmodule.mpr p.active.seedP)
  exact (mem_inactiveSubmodule.mp (Submodule.add_mem _ hv hp)) (x := (t,x,θ))
    ⟨⟨ht,mem_univ _⟩,.inl he⟩

variable [Nonempty ι]

theorem startup_estimate (b : p.Seed) (he : 0 ≤ ε) (hz : p.Tiny ε)
    (hm : m ≤ order s.N 1) :
    s.plain m s.startup ≤ count m * (ε * (D * h)) := by
  change hierarchyFiniteWordNorm False (hierarchyMixedDirection L⁻¹ 1) m
    (fun r : I(T) => fun y => (1:ℝ) • s.startup.val.val.val (r,y)) ≤ _
  simp only [one_smul, count]
  have hw := mul_nonneg he (mul_nonneg p.nonneg p.parent.pos.le)
  refine hierarchyFiniteWordNorm_sup_le hw ?_
  intro w hW t x
  rcases lt_or_ge (t : ℝ) τ with ht | ht
  · have eq : (fun z => s.startup.val.val.val (t,z)) = (0 : Vec3 × ℝ → Vec3) :=
      funext fun z => p.startup_before _ t.property ht z.1 z.2
    rw [eq, Cover.word_zero, Pi.zero_apply, norm_zero]
    exact hw
  have ht' : (t : ℝ) ∈ Icc τ T := ⟨ht,t.property.2⟩
  obtain ⟨i,hi⟩ := c.piece_germ _ p.startup_piece t.property x
  rw [(Cover.word_germ hi (hierarchyMixedDirection L⁻¹ 1) w).eq_of_nhds]
  rcases lt_or_ge ε (p.β i t) with hβ | hβ
  · have eq : (fun z => (s.leadF c p.active i).val.val.val (t,z)) = (0 : Vec3 × ℝ → Vec3) :=
      funext fun z => hz i t ht' hβ z.1 z.2
    rw [eq, Cover.word_zero, Pi.zero_apply, norm_zero]
    exact hw
  have ha := (p.monoW i hm _).trans (b.activation i)
  simp only [amp,weight,Nat.sub_self,mul_zero,pow_zero,pow_one,mul_one] at ha
  exact (norm_mixedWord_le_amplitudeSeminorm False L⁻¹ 1 s.d.bg.pos p.active.start
    p.active.stop.le (p.β i) (p.cont i) (p.pos i) _ hW ht' x).trans
      (mul_le_mul hβ ha (apply_nonneg _ _) he)

end Series.Scheme
end
end FractalPaper.Branch
