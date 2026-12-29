import FractalPaper.TransferTheorem

/-! The exact supremum in the finite shear hypothesis, over the whole
closed interval including the extension by one unit of scaled time. -/
open Set TorusEuler

namespace FractalPaper.Handover
noncomputable section

variable {s T t l M Ω D κ b : ℝ} {A E : ℝ → Op} {a k : ℝ → Vec3}

/-- Time in the transfer proposition is measured from the launch. -/
theorem mem_slab_iff (hΩ : 0 < Ω) :
    t ∈ slab s Ω T ↔ Ω*(t-s) ∈ Icc 0 T := by
  rw [slab, physical, mem_Icc, mem_Icc, mul_comm, ← le_div_iff₀ hΩ,
    sub_le_iff_le_add', mul_nonneg_iff_of_pos_right hΩ, sub_nonneg]

theorem physical_image (s T : ℝ) (hΩ : 0 < Ω) :
    physical s Ω '' Icc 0 T = slab s Ω T := by
  refine Subset.antisymm (image_subset_iff.mpr (physical_mem s hΩ)) ?_
  intro t ht
  exact ⟨Ω*(t-s), (mem_slab_iff hΩ).mp ht, by
    rw [physical, mul_div_cancel_left₀ _ hΩ.ne', add_sub_cancel]⟩

def mismatch (l M b κ : ℝ) (A E : ℝ → Op) (a k : ℝ → Vec3) (t : ℝ) :=
  let B := entries (axes (a t) (k t)) (A t)
  |‖a t‖*‖k t‖/M-1| + |B 1 0 / b - 1| + |B 2 0 / b - κ| +
    ‖A t‖/(b*l) + ‖E t‖/b

theorem Pair.mismatch_cont {I : Set ℝ} (h : Pair I A a k)
    (hc : ContinuousOn A I) (he : ContinuousOn E I) :
    ContinuousOn (mismatch l M b κ A E a k) I := by
  have ha := HasDerivWithinAt.continuousOn h.wave
  have hk := HasDerivWithinAt.continuousOn h.covector
  have c (i : Fin 3) : ContinuousOn (fun t => axes (a t) (k t) i) I :=
    fun t ht => (h.rotating.rate t ht i).continuousWithinAt
  have e (i : Fin 3) : ContinuousOn (fun t => entries (axes (a t) (k t)) (A t) i 0) I :=
    (c i).inner (hc.clm_apply (c 0))
  have g := (((ha.norm.mul hk.norm).div_const M).sub (continuousOn_const (c := (1:ℝ)))).abs
  exact (((g.add (((e 1).div_const b).sub continuousOn_const).abs).add
    (((e 2).div_const b).sub continuousOn_const).abs).add
    (hc.norm.div_const (b*l))).add (he.norm.div_const b)

/-- Equation (handover-data) with the inverse stretch outside the supremum. -/
def paperEpsilon (s M D κ b : ℝ) (A E : ℝ → Op) (a k : ℝ → Vec3) :=
  (ell M b)⁻¹ + sSup (mismatch (ell M b) M b κ A E a k ''
    slab s (transferSpeed M b) (D/κ+1))

theorem paperEpsilon_scaled (hM : 0 < M) (hb : 0 < b) :
    paperEpsilon s M D κ b A E a k = (ell M b)⁻¹ +
      sSup ((fun τ => mismatch (ell M b) M b κ A E a k
        (physical s (transferSpeed M b) τ)) '' Icc 0 (D/κ+1)) := by
  rw [paperEpsilon, ← physical_image _ _ (transferSpeed_pos hM hb), image_image]

theorem paperEpsilon_max (hd : 1 ≤ D) (hκ : 0 < κ) (hb : 0 < b) (hM : 0 < M)
    (h : Pair (slab s (transferSpeed M b) (D/κ+1)) A a k)
    (hc : ContinuousOn A (slab s (transferSpeed M b) (D/κ+1)))
    (he : ContinuousOn E (slab s (transferSpeed M b) (D/κ+1))) :
    IsGreatest ((fun t => errSize (ell M b) M b κ (A t) (a t) (k t) (E t)) ''
      slab s (transferSpeed M b) (D/κ+1)) (paperEpsilon s M D κ b A E a k) := by
  let I := slab s (transferSpeed M b) (D/κ+1)
  let f := mismatch (ell M b) M b κ A E a k
  have hD := zero_lt_one.trans_le hd
  have hs : I.Nonempty :=
    ⟨_, physical_mem s (transferSpeed_pos hM hb) (left_mem_Icc.mpr (by positivity))⟩
  have c : IsCompact (f '' I) := isCompact_Icc.image_of_continuousOn (h.mismatch_cont hc he)
  have bd := c.bddAbove
  obtain ⟨t,ht,eq⟩ := c.sSup_mem (hs.image f)
  refine ⟨⟨t,ht,congrArg ((ell M b)⁻¹ + ·) eq⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact add_le_add_right (le_csSup bd (mem_image_of_mem f hu)) _

theorem paperEpsilon_le_iff {ε : ℝ} (hd : 1 ≤ D) (hκ : 0 < κ) (hb : 0 < b) (hM : 0 < M)
    (h : Pair (slab s (transferSpeed M b) (D/κ+1)) A a k)
    (hc : ContinuousOn A (slab s (transferSpeed M b) (D/κ+1)))
    (he : ContinuousOn E (slab s (transferSpeed M b) (D/κ+1))) :
    paperEpsilon s M D κ b A E a k ≤ ε ↔
      ∀ t ∈ slab s (transferSpeed M b) (D/κ+1),
        errSize (ell M b) M b κ (A t) (a t) (k t) (E t) ≤ ε := by
  have hmax := paperEpsilon_max hd hκ hb hM h hc he
  refine ⟨fun hε t ht => (hmax.2 ⟨t,ht,rfl⟩).trans hε, ?_⟩
  obtain ⟨t,ht,eq⟩ := hmax.1
  exact fun H => eq ▸ H t ht

/-- On the paper window the extension is never clipped. -/
theorem Growth.paper_extension {R : ℝ} {u v : ℝ → Vec3}
    (g : Growth s Ω (D/κ+1) (D/κ) (2+D/κ) κ R u v) :
    ∀ τ ∈ Icc 0 (D/κ+1/10),
      ‖u (physical s Ω τ)‖ * ‖v (physical s Ω τ)‖ ≤ 2*R ∧
      ‖u (physical s Ω τ)‖ ≤ 4*R := by
  simpa only [min_eq_right (by linarith only : D/κ+1/10 ≤ D/κ+1)] using g.extension

/-- Finite shear transfer with the paper's supremum hypothesis.
Only continuity of the two matrix paths is required. The initial
matching conditions need not be imposed separately. -/
theorem paper_transfer (hd : 1 ≤ D) (hκ : 0 < κ) (hk : κ ≤ 1/100000000)
    (hb : 1/2 ≤ b) (hM : 0 < M)
    (small : paperEpsilon s M D κ b A E a k * (2+D/κ)^20 ≤ 1/10000000000000000)
    (h : Pair (slab s (transferSpeed M b) (D/κ+1)) A a k)
    (hc : ContinuousOn A (slab s (transferSpeed M b) (D/κ+1)))
    (he : ContinuousOn E (slab s (transferSpeed M b) (D/κ+1))) :
    Transfer s (ell M b) M (transferSpeed M b) D κ b A E a k := by
  have hmax := paperEpsilon_max hd hκ (by linarith only [hb]) hM h hc he
  exact finite_shear hd hκ hk hb hM small h hc he (fun t ht => hmax.2 ⟨t,ht,rfl⟩)

end
end FractalPaper.Handover
