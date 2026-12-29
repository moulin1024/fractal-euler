import FractalPaper.TransferExpansion
import FractalPaper.TransferWindow

/-! Finite shear transfer with explicit absolute constants. The
pointwise error assumption means that ε majorizes the entire supremum
in the physical window. No modulus of continuity of the error enters. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

variable {D R : ℝ}

/-- The terminal estimates apply to every positive polarization. -/
structure Couplings (s Ω D κ b : ℝ) (F : ℝ → Op) (u v : ℝ → Vec3) : Prop where
  positive : ∀ t ∈ Icc 0 (D/κ+1), 1/24 ≤ coupling s Ω F u v t 1 0
  primary : |coupling s Ω F u v (D/κ) 1 0 / b - 1| ≤ 66*κ^2
  ratio : let B := coupling s Ω F u v (D/κ)
          |B 2 0 / B 1 0 / (2*κ/D^2) - 1| ≤ 25020*Real.sqrt κ

theorem Window.couplings
    (h : Window s (D/κ+1) l M Ω κ b (2+D/κ) ε A E a k)
    (hd : 1 ≤ D) (hk : κ ≤ 1/100000000) (hb : 1/2 ≤ b)
    (hs : ε*(2+D/κ)^20 ≤ 1/10000000000000000)
    (d : Daughter s (D/κ+1) l M Ω η A E a k u v) (hη : 0 < η) :
    Couplings s Ω D κ b (drive A a k E) u v := by
  obtain ⟨z,w,h₀,f⟩ := frozen_exists h.positive h.cap hη
  have hex := h.expansion d (f _) h₀ hs
  have hr : D/κ ∈ Icc (0:ℝ) (D/κ+1) :=
    ⟨div_nonneg (zero_le_one.trans hd) h.positive.le,by linarith⟩
  have he : κ*(D/κ) = D := mul_div_cancel₀ _ h.positive.ne'
  obtain ⟨B,N,P,S,ep⟩ := hex _ hr
  have result := ep.terminal (f _) h.positive hk hr (hd.trans_eq he.symm)
    (le_refl _) h.nonneg hs
  rw [he] at result
  refine ⟨?_,result.1,result.2⟩
  intro t ht
  obtain ⟨_,_,_,_,e⟩ := hex t ht
  exact e.lower h.positive h.cap ht.1
    (div_pos ((f _).w_pos t ht) ((f _).pos t ht)).le hb h.long h.nonneg hs

/-- Both the terminal couplings and the wave bounds concern a single
daughter of the physical equation, with a unique positive initial scale. -/
def Transfer (s l M Ω D κ b : ℝ) (A E : ℝ → Op) (a k : ℝ → Vec3) : Prop :=
  (∀ η : ℝ, 0 < η →
    (∃ u v, Daughter s (D/κ+1) l M Ω η A E a k u v) ∧
    ∀ u v, Daughter s (D/κ+1) l M Ω η A E a k u v →
      Couplings s Ω D κ b (drive A a k E) u v) ∧
  ∀ R : ℝ, 0 < R → ∃! η : ℝ, 0 < η ∧
    ∃ u v, Daughter s (D/κ+1) l M Ω η A E a k u v ∧
      Couplings s Ω D κ b (drive A a k E) u v ∧
      Growth s Ω (D/κ+1) (D/κ) (2+D/κ) κ R u v

theorem Window.transfer
    (h : Window s (D/κ+1) l M Ω κ b (2+D/κ) ε A E a k)
    (hd : 1 ≤ D) (hk : κ ≤ 1/100000000) (hb : 1/2 ≤ b)
    (hs : ε*(2+D/κ)^20 ≤ 1/10000000000000000) :
    Transfer s l M Ω D κ b A E a k := by
  refine ⟨fun _ hη => ⟨h.launch hη,fun _ _ d => h.couplings hd hk hb hs d hη⟩,?_⟩
  intro R hR
  have hr : D/κ ∈ Icc (0:ℝ) (D/κ+1) :=
    ⟨div_nonneg (zero_le_one.trans hd) h.positive.le,by linarith⟩
  obtain ⟨η,⟨hη,u,v,d,hn⟩,uniq⟩ := h.normalize hr hR
  refine ⟨η,⟨hη,u,v,d,h.couplings hd hk hb hs d hη,?_⟩,?_⟩
  · exact h.growth d hη (hs.trans (by norm_num)) (div_le_div_of_nonneg_right hd h.positive.le)
      hr.2 hR hn
  · rintro η' ⟨hη',u',v',d',_,g⟩
    exact uniq η' ⟨hη',u',v',d',g.terminal⟩

/-- Finite shear transfer (prop:handover), with T = D/κ+1 and J = T+1.
Only the entries of the error size need the initial coupling values.
Consequently the proof also works with upper bounds on these mismatches. -/
theorem finite_shear (hd : 1 ≤ D) (hκ : 0 < κ) (hk : κ ≤ 1/100000000)
    (hb : 1/2 ≤ b) (hM : 0 < M)
    (small : ε*(2+D/κ)^20 ≤ 1/10000000000000000)
    (h : Pair (slab s (transferSpeed M b) (D/κ+1)) A a k)
    (hc : ContinuousOn A (slab s (transferSpeed M b) (D/κ+1)))
    (he : ContinuousOn E (slab s (transferSpeed M b) (D/κ+1)))
    (hs : ∀ t ∈ slab s (transferSpeed M b) (D/κ+1),
      errSize (ell M b) M b κ (A t) (a t) (k t) (E t) ≤ ε) :
    Transfer s (ell M b) M (transferSpeed M b) D κ b A E a k :=
  (window_of_data hd hκ hk hb hM small h hc he hs).transfer hd hk hb small

end
end FractalPaper.Handover
