import FractalPaper.StrainPoint
import FractalPaper.ConeNest
import FractalPaper.ConeProduct

/-! The pointwise estimates at two consecutive stages. Outside the daughter
packets the vorticity is that of one square-zero shear. -/

open Set TorusEuler InnerProductSpace
open scoped InnerProductSpace Real

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

/-- A bound for all lower-order rates, uniform over the parents. -/
def noise (q : ℝ) (j : ℕ) := 30*Ω q j*loss q j

variable {q : ℝ} {j : ℕ}

theorem noise_bounds (hq : 1000000 ≤ q) (j : ℕ) :
    0 < noise q j ∧ (∀ b : ℝ, 3/4 ≤ b → b ≤ 5/4 → drift q j b ≤ noise q j) ∧
    30*(M q j ^ (1/100:ℝ)+5) ≤ noise q j ∧ M q j ^ (1/100:ℝ)+5 ≤ M q j/1000 := by
  have hN : 2 ≤ M q j := M_two (by linarith only [hq]) j
  have hn : 0 < M q j := by linarith only [hN]
  have hl := loss_pos q j
  have hw := Ω_pos q j
  refine ⟨by unfold noise; positivity,?_,?_,?_⟩
  · intro b hb hb'
    have hr : Real.sqrt b ≤ 5/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hb']⟩
    rw [drift,noise,speed_factor q j (by linarith only [hb])]
    nlinarith only [mul_le_mul_of_nonneg_right hr (mul_pos hw hl).le,mul_pos hw hl]
  · have lo : M q j ^ (1/2:ℝ) ≤ Ω q j := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by linarith only [hn])
    have h₁ : M q j ^ (1/100:ℝ) * M q j ^ (1/100:ℝ) ≤ Ω q j*loss q j := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right lo hl.le)
      rw [loss,← Real.rpow_add hn,← Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hN) (by norm_num)
    have h₂ := power_large hq j (le_refl (1/100:ℝ))
    unfold noise
    nlinarith only [h₁,h₂]
  · have h₁ : M q j ^ (1/100:ℝ) * M q j ^ (99/100:ℝ) = M q j := by
      rw [← Real.rpow_add hn]
      norm_num
    have h₂ := power_large hq j (le_refl (1/100:ℝ))
    have h₃ := power_large hq j (show (1/100:ℝ) ≤ 99/100 by norm_num)
    nlinarith only [h₁,h₂,h₃]

variable {p₀ : ℕ} {u H t : ℝ} {W : ℕ → ℝ} {x : Vec3}
variable {B : Position p₀ u H W j} {C : Children B.stage} {B' : Position p₀ u H W (j+1)}
local notation "q₀" => Real.log (p₀*u)

/-- One parent for each daughter, valid at all times and points. -/
theorem parent_map (h : Moves B C B') :
    ∃ par : B'.labels.Index → B.labels.Index, ∀ i,
      ‖B'.labels.z i - B.labels.z (par i)‖ <
        (Real.exp (scaleQ p₀ u W j) * ((M q₀ j)^10)^32)⁻¹/4 ∧
      Passage q₀ j (B.stage.primary (par i)) (B.stage.relative (par i))
        (B.stage.matrix (par i)) (B'.stage.matrix i)
        (B.stage.a (par i)) (B.stage.k (par i)) (B'.stage.a i) (B'.stage.k i) ∧
      ∀ t ∈ Icc 0 (T q₀ j), ∀ x ∈ B'.stage.packetAt i t,
        x ∈ B.stage.packetAt (par i) t ∧ B.stage.peakAt (par i) t x := by
  have step := h
  obtain ⟨N,edge,rfl⟩ := h
  refine ⟨C.parent,fun i => ⟨C.near i,edge.passage i,?_⟩⟩
  intro t ht x hx
  change x ∈ N.X 0 t '' Control.Seed.packetSet _ _ (C.labels.z i) at hx
  rw [edge.flow] at hx
  obtain ⟨y,⟨n,hn⟩,rfl⟩ := hx
  have peak : B.stage.peakAt (C.parent i) t (B.stage.Z 0 t y) := by
    refine ⟨n,?_⟩
    have inv := B.stage.result.stage.flow_inverse B.stage.input.pos B.stage.result.flow
      (left_mem_Icc.mpr B.stage.input.pos.le) ht
    rw [inv.1 y]
    apply B.stage.lock.ball (C.parent i) (C.labels.z i) (C.near i).le (C.half i)
      _ (M_succ q₀ j)
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith only [hn,norm_nonneg (y + (2*π) • latticeVector n - C.labels.z i)]
  exact ⟨B.stage.packet_of_peak _ ht peak,peak⟩

private theorem tiny (hq : 1000000 ≤ q₀) (j : ℕ) : M q₀ j ^ (-100:ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_two.trans (M_two (by linarith only [hq]) j)) (by norm_num)

theorem outside_point (h : Moves B C B') (ht : t ∈ Icc (s q₀ j) (s q₀ (j+1)))
    (miss : ∀ i, x ∉ B'.stage.packetAt i t) {D : Op}
    (hD : ‖D - fderiv ℝ (B'.stage.Y t) x‖ ≤ 3) :
    ‖curlOfDerivativeCLM D‖ ≤ 2*M q₀ j ∧
      ‖D (curlOfDerivativeCLM D)‖ ≤ noise q₀ j*M q₀ j := by
  let i₀ := Classical.choice B.labels.populated
  have hq := (B.stage.synced i₀).large
  have hN : 0 < M q₀ j := Real.exp_pos _
  obtain ⟨_,_,hT⟩ := nested hq j
  obtain ⟨hs₀,hs₁,_⟩ := times hq j
  have ht₀ : t ∈ Icc (s q₀ j) (T q₀ j) := ⟨ht.1,by linarith only [ht.2,hT,(nested hq j).2.1]⟩
  have ht₁ : t ∈ Icc 0 (T q₀ j) := ⟨(hs₀.trans hs₁).trans ht.1,ht₀.2⟩
  have ht₂ : t ∈ Icc 0 (T q₀ (j+1)) := ⟨ht₁.1,ht.2.trans (nested hq j).2.1.le⟩
  have hU : ‖fderiv ℝ (B.stage.U t) x‖ ≤ M q₀ j ^ (1/100:ℝ) := B.stage.input.grad t ht₁ x
  have step' : ‖fderiv ℝ (B'.stage.Y t) x - fderiv ℝ (B.stage.Y t) x‖ ≤ 1 := by
    rw [← h.coherence.1]
    rcases B'.stage.lock.signed t ht₂ x with he | ⟨i,_,_,hit,_⟩
    · exact he.trans (tiny hq (j+1))
    · exact (miss i hit).elim
  obtain ⟨i,p,hp,hR⟩ : ∃ (i : B.labels.Index) (p : ℝ), |p| ≤ 51/50*M q₀ j ∧
      ‖fderiv ℝ (B.stage.Y t) x - fderiv ℝ (B.stage.U t) x -
        p • rankOne ℝ (axes (B.stage.a i t) (B.stage.k i t) 0)
          (axes (B.stage.a i t) (B.stage.k i t) 1)‖ ≤ 1 := by
    rcases B.stage.lock.signed t ht₁ x with he | ⟨i,c,_,_,hc,he⟩
    · exact ⟨i₀,0,by rw [abs_zero]; positivity,by
        rw [zero_smul,sub_zero]; exact he.trans (tiny hq j)⟩
    · refine ⟨i,c*(‖B.stage.a i t‖*‖B.stage.k i t‖),?_,?_⟩
      · have hc' : |c| ≤ 1 := by
          have : M q₀ j ^ (-4:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
            (one_le_two.trans (M_two (by linarith only [hq]) j)) (by norm_num)
          exact abs_le.mpr ⟨by linarith only [hc.1,this],hc.2⟩
        obtain ⟨d,sm⟩ := B.stage.peak_product_drift i ht₀
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖B.stage.a i t‖*‖B.stage.k i t‖)]
        refine (mul_le_of_le_one_left (by positivity) hc').trans ?_
        linarith only [(abs_le.mp d).2,mul_le_mul_of_nonneg_right sm hN.le]
      · rw [mul_smul]
        change ‖_ - c • ((‖B.stage.a i t‖*‖B.stage.k i t‖) •
          rankOne ℝ (NormedSpace.normalize _) (NormedSpace.normalize _))‖ ≤ 1
        rw [Control.Seed.strength_rankOne]
        exact he.trans (tiny hq j)
  let o := axes (B.stage.a i t) (B.stage.k i t)
  let R := D - p • rankOne ℝ (o 0) (o 1)
  have hR' : ‖R‖ ≤ M q₀ j ^ (1/100:ℝ) + 5 := by
    have eq : R = (D - fderiv ℝ (B'.stage.Y t) x) +
        (fderiv ℝ (B'.stage.Y t) x - fderiv ℝ (B.stage.Y t) x) +
        (fderiv ℝ (B.stage.Y t) x - fderiv ℝ (B.stage.U t) x - p • rankOne ℝ (o 0) (o 1)) +
        fderiv ℝ (B.stage.U t) x := by unfold R; abel
    rw [eq]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add₃_le) _).trans ?_)
    linarith only [hD,step',hR,hU]
  have ho : Orthonormal ℝ o := (B.stage.node i).pair.orthonormal
    ⟨hs₁.trans ht₀.1,ht₀.2⟩
  obtain ⟨h₁,h₂⟩ := stretch_split (G := p) (h := 0) (R := R) ho rfl (ho.1 0) (ho.1 1)
  have eq : p • rankOne ℝ (o 0) (o 1) + (0:ℝ) • rankOne ℝ (o 0) (o 1) + R = D := by
    unfold R; module
  rw [eq] at h₁ h₂
  rw [zero_smul,zero_sub,sub_neg_eq_add] at h₁
  rw [mul_zero,zero_smul,sub_zero,abs_zero,add_zero] at h₂
  obtain ⟨_,_,n₁,n₂⟩ := noise_bounds hq j
  constructor
  · have := norm_sub_le (curlOfDerivativeCLM D + p • o 2) (p • o 2)
    rw [add_sub_cancel_right,norm_smul,ho.1 2,mul_one,Real.norm_eq_abs] at this
    linarith only [this,h₁,hR',hp,n₂,hN]
  · refine h₂.trans ?_
    have y₁ : |p|+‖R‖ ≤ 2*M q₀ j := by linarith only [hp,hR',n₂,hN]
    have y₂ := mul_le_mul hR' y₁ (by positivity) ((norm_nonneg _).trans hR')
    linarith only [y₂,mul_le_mul_of_nonneg_right n₁ hN.le,
      show 0 ≤ (M q₀ j ^ (1/100:ℝ)+5)*M q₀ j by positivity]

end
end FractalPaper.Strain
