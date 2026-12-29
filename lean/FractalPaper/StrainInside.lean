import FractalPaper.StrainStage
import FractalPaper.SyncPath

/-! The pointwise estimates inside a daughter packet. The daughter gives
one nearly nonnegative shear, whose strength is known up to its slope. -/

open Set TorusEuler InnerProductSpace
open scoped InnerProductSpace Real

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {p₀ : ℕ} {u H t : ℝ} {W : ℕ → ℝ} {x : Vec3} {j : ℕ}
variable {B : Position p₀ u H W j} {C : Children B.stage} {B' : Position p₀ u H W (j+1)}
local notation "q₀" => Real.log (p₀*u)

/-- The rescaling speed of one parent. -/
def speed (B : Position p₀ u H W j) (k : B.labels.Index) :=
  transferSpeed (M q₀ j) (B.stage.primary k)

/-- The rescaled time of one parent. -/
def clock (B : Position p₀ u H W j) (k : B.labels.Index) (t : ℝ) :=
  elapsed (s q₀ j) (speed B k) t

theorem relative_small (B : Position p₀ u H W j) (k : B.labels.Index) :
    0 < B.stage.relative k ∧ refK q₀ j/2 ≤ B.stage.relative k ∧
      B.stage.relative k ≤ 2*refK q₀ j ∧ B.stage.relative k ≤ 1/100 := by
  have h := B.stage.synced k
  obtain ⟨_,_,lo,hi⟩ := h.bounds
  have small : refK q₀ j ≤ 1/200 := by
    have hq := h.large
    have hpos := refK_pos q₀ j
    have h₁ : refK q₀ j ≤ refK q₀ 0 := by
      have := h.primary
      linarith only [this,abs_nonneg (Real.log (B.stage.primary k))]
    refine h₁.trans ?_
    change Real.exp (-(q₀^2)) ≤ _
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) ((show (200:ℝ) ≤ q₀^2+1 by nlinarith only [hq]).trans
      (Real.add_one_le_exp _))).trans_eq (one_div _).symm
  exact ⟨h.secondary_pos,lo,hi,by linarith only [hi,small]⟩

theorem speed_pos (B : Position p₀ u H W j) (k : B.labels.Index) : 0 < speed B k :=
  transferSpeed_pos (Real.exp_pos _) (B.stage.synced k).primary_pos

theorem clock_mem (B : Position p₀ u H W j) (k : B.labels.Index)
    (ht : t ∈ Icc (s q₀ j) (s q₀ (j+1))) :
    clock B k t ∈ Icc 0 (effective q₀ j (B.stage.primary k) (B.stage.relative k)/
      B.stage.relative k+1) ∧
    physical (s q₀ j) (transferSpeed (M q₀ j) (B.stage.primary k)) (clock B k t) = t := by
  have pos := speed_pos B k
  have hκ := (relative_small B k).1
  refine ⟨⟨mul_nonneg (sub_nonneg.mpr ht.1) pos.le,?_⟩,physical_elapsed pos _ _⟩
  rw [effective,mul_div_cancel_left₀ _ hκ.ne',clock,elapsed,mul_comm]
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 (s q₀ j)) pos.le
  exact this.trans (le_add_of_nonneg_right zero_le_one)

theorem inside_point (h : Moves B C B') (ht : t ∈ Icc (s q₀ j) (s q₀ (j+1)))
    {i : B'.labels.Index} {k : B.labels.Index} (hit : x ∈ B'.stage.packetAt i t)
    (peak : B.stage.peakAt k t x) {z w : ℝ → ℝ}
    (wave : Wave q₀ j (B.stage.primary k) (B.stage.relative k) (B.stage.matrix k)
      (B.stage.a k) (B.stage.k k) (B'.stage.a i) (B'.stage.k i) z w) {D : Op}
    (hD : ‖D - fderiv ℝ (B'.stage.Y t) x‖ ≤ 3) :
    ∃ g, 0 ≤ g ∧ g ≤ ‖B'.stage.a i t‖*‖B'.stage.k i t‖ ∧
      |‖curlOfDerivativeCLM D‖ - g| ≤ 2*M q₀ j ∧
      |‖D (curlOfDerivativeCLM D)‖ - g*(speed B k*frozenRate (B.stage.relative k)
        (clock B k t) (w (clock B k t)/z (clock B k t)))| ≤ noise q₀ j*(g + M q₀ j) := by
  have sy := B.stage.synced k
  have hq := sy.large
  obtain ⟨hb,hb',_,_⟩ := sy.bounds
  obtain ⟨hκ,_,_,hκ'⟩ := relative_small B k
  obtain ⟨hs₀,hs₁,_⟩ := times hq j
  obtain ⟨_,n₁,n₂⟩ := nested hq j
  have ht₁ : t ∈ Icc 0 (T q₀ j) :=
    ⟨(hs₀.trans hs₁).trans ht.1,by linarith only [ht.2,n₁,n₂]⟩
  have ht₂ : t ∈ Icc 0 (T q₀ (j+1)) := ⟨ht₁.1,ht.2.trans n₁.le⟩
  have big (n : ℕ) : 1 ≤ M q₀ n := one_le_two.trans (M_two (by linarith only [hq]) n)
  have tiny (n : ℕ) : M q₀ n ^ (-100:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (big n) (by norm_num)
  have old := (B.stage.gradient_of_peak k ht₁ ht.1 peak).trans (tiny j)
  let G := ‖B'.stage.a i t‖*‖B'.stage.k i t‖
  have hG : 0 ≤ G := by positivity
  obtain ⟨c,hc,new⟩ : ∃ c : ℝ, |c| ≤ 1 ∧
      ‖fderiv ℝ (B'.stage.Y t) x - fderiv ℝ (B.stage.Y t) x -
        c • rankOne ℝ (B'.stage.a i t) (B'.stage.k i t)‖ ≤ 1 := by
    rw [← h.coherence.1]
    rcases B'.stage.lock.signed t ht₂ x with he | ⟨i',c,_,hit',hc,he⟩
    · exact ⟨0,by simp,by rw [zero_smul,sub_zero]; exact he.trans (tiny _)⟩
    · have eq : i' = i := B'.stage.packet_unique ht₂ hit' hit
      subst i'
      have one : M q₀ (j+1) ^ (-4:ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (big _) (by norm_num)
      refine ⟨c,abs_le.mpr ⟨by linarith only [hc.1,one],hc.2⟩,he.trans (tiny _)⟩
  obtain ⟨hr,eq⟩ := clock_mem B k ht
  let A := B.stage.matrix k
  let E := D - (A t + rankOne ℝ (B.stage.a k t) (B.stage.k k t) +
    c • rankOne ℝ (B'.stage.a i t) (B'.stage.k i t))
  have hE : ‖E‖ ≤ 5 := by
    have eq : E = (D - fderiv ℝ (B'.stage.Y t) x) +
        (fderiv ℝ (B'.stage.Y t) x - fderiv ℝ (B.stage.Y t) x -
          c • rankOne ℝ (B'.stage.a i t) (B'.stage.k i t)) +
        (fderiv ℝ (B.stage.Y t) x - A t - rankOne ℝ (B.stage.a k t) (B.stage.k k t)) := by
      unfold E; abel
    rw [eq]
    refine norm_add₃_le.trans ?_
    linarith only [hD,new,old]
  have res := wave_point wave hq hb hb' hκ hκ' hr (c := c) (E := E) hE
  dsimp only at res
  rw [eq] at res
  have eqF : A t + rankOne ℝ (B.stage.a k t) (B.stage.k k t) +
      c • rankOne ℝ (B'.stage.a i t) (B'.stage.k i t) + E = D := by unfold E; abel
  rw [eqF] at res
  have hg : 0 ≤ |c| * G := by positivity
  refine ⟨|c| * G,hg,mul_le_of_le_one_left hG hc,res.1,res.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((noise_bounds hq j).2.1 _ hb hb')
    (add_nonneg hg (Real.exp_pos _).le)

end
end FractalPaper.Strain
