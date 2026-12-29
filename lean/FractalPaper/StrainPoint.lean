import FractalPaper.StrainWave
import FractalPaper.ConeSigned

/-! Vorticity and its stretching at one point of a daughter packet. The
daughter has a nearly nonnegative slope, hence its vorticity cannot cancel
the vorticity of the older shear. -/

open Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped InnerProductSpace

namespace FractalPaper.Strain
noncomputable section

set_option maxHeartbeats 750000

open Handover Parameters

variable {q b κ : ℝ} {j : ℕ}

/-- The absolute error of all lower-order rates. -/
def drift (q : ℝ) (j : ℕ) (b : ℝ) := 24*transferSpeed (M q j) b*loss q j

theorem speed_room (hq : 1000000 ≤ q) (j : ℕ) (hb : 3/4 ≤ b) (hb' : b ≤ 5/4) :
    0 < transferSpeed (M q j) b ∧ transferSpeed (M q j) b ≤ 2*M q j ∧
    10^16 ≤ transferSpeed (M q j) b*loss q j ∧
    transferSpeed (M q j) b*loss q j ≤ M q j/10^15 := by
  have hN : 2 ≤ M q j := M_two (by linarith only [hq]) j
  have hn : 0 < M q j := by linarith only [hN]
  have hb₀ : 0 < b := by linarith only [hb]
  have lo : M q j ^ (1/2:ℝ) ≤ transferSpeed (M q j) b := by
    rw [transferSpeed_eq hn hb₀,← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by nlinarith only [hb,hn])
  have hi : transferSpeed (M q j) b ≤ 2*M q j := by
    rw [transferSpeed_eq hn hb₀]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hb',hn,hN]⟩
  have pos : 0 < transferSpeed (M q j) b := transferSpeed_pos hn hb₀
  refine ⟨pos,hi,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right lo (loss_pos q j).le
    refine le_trans ?_ h
    rw [loss,← Real.rpow_add hn]
    exact power_large hq j (by norm_num)
  · have h := mul_le_mul hi (loss_small hq j) (loss_pos q j).le (by positivity)
    linarith only [h,hn]

theorem frozenRate_two {κ T r : ℝ} {z w : ℝ → ℝ} (f : IsFrozenAmplitude κ T z w)
    (hκ : 0 < κ) (hk : κ ≤ 1/100) (hr : r ∈ Icc 0 T) :
    0 ≤ frozenRate κ r (w r/z r) ∧ frozenRate κ r (w r/z r) ≤ 2 := by
  have hz := f.pos r hr
  have hg : w r/z r ≤ 1 := (div_le_one hz).mpr (f.w_le hκ hk r hr)
  have hg₀ : 0 ≤ w r/z r := div_nonneg (f.w_pos r hr).le hz.le
  obtain ⟨h₀,h₁,h₂⟩ := frozenRate_bounds hκ.le hr.1 hg₀
  refine ⟨hg₀.trans h₁,h₂.trans ?_⟩
  have ht : turnRate κ r ≤ 1 := by
    have hQ : 1 ≤ lockQ κ r := le_add_of_nonneg_right (by positivity)
    have hd : (κ*r)^2 ≤ lockQ κ r^2 := by
      rw [show (κ*r)^2 = 2*κ*(lockQ κ r-1) by unfold lockQ; ring]
      nlinarith only [hQ,hk,hκ,mul_nonneg hκ.le (sub_nonneg.mpr hQ)]
    have hd' : κ*r ≤ lockQ κ r := (sq_le_sq₀ (mul_nonneg hκ.le hr.1) (by linarith)).mp hd
    unfold turnRate
    rw [div_le_one (by positivity)]
    nlinarith only [hd',hQ]
  linarith only [hg,ht]

variable {A : ℝ → Op} {a k u v : ℝ → Vec3} {z w : ℝ → ℝ} {c : ℝ} {E : Op}

theorem wave_point (h : Wave q j b κ A a k u v z w) (hq : 1000000 ≤ q)
    (hb : 3/4 ≤ b) (hb' : b ≤ 5/4) (hκ : 0 < κ) (hk : κ ≤ 1/100)
    {r : ℝ} (hr : r ∈ Icc 0 (effective q j b κ/κ+1))
    (hE : ‖E‖ ≤ 5) :
    let t := physical (s q j) (transferSpeed (M q j) b) r
    let F := A t + rankOne ℝ (a t) (k t) + c • rankOne ℝ (u t) (v t) + E
    let o := curlOfDerivativeCLM F
    let g := |c| * (‖u t‖*‖v t‖)
    |‖o‖ - g| ≤ 2*M q j ∧
    |‖F o‖ - g*(transferSpeed (M q j) b*frozenRate κ r (w r/z r))| ≤
      drift q j b*(g + M q j) := by
  intro t F ω g
  let Ω := transferSpeed (M q j) b
  let δ := loss q j
  let N := M q j
  let e := axes (a t) (k t)
  let n := normalize (u t)
  let m := normalize (v t)
  let G := ‖a t‖*‖k t‖
  let p := c*(‖u t‖*‖v t‖)
  let R := A t + E
  obtain ⟨hΩ,_,big,small⟩ := speed_room hq j hb hb'
  change 0 < Ω at hΩ
  change 10^16 ≤ Ω*δ at big
  change Ω*δ ≤ N/10^15 at small
  have hN : 0 < N := Real.exp_pos _
  have hδ : 0 < δ := loss_pos q j
  have hδ' : δ ≤ 1/10^16 := loss_small hq j
  obtain ⟨ho,hG,hA⟩ := h.mother r hr
  obtain ⟨perp,hu,hv,_⟩ := h.strength r hr
  have rate := h.rate r hr
  change ⟪v t,u t⟫_ℝ = 0 at perp
  change ‖A t‖ ≤ Ω*δ at hA
  change |G-N| ≤ δ*N at hG
  change |N*‖mixed e n m‖ - Ω*frozenRate κ r (w r/z r)| ≤ Ω*δ at rate
  have hn : ‖n‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp hu)
  have hm : ‖m‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp hv)
  have hmn : ⟪m,n⟫_ℝ = 0 := by
    simp only [m,n,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right,perp,mul_zero]
  have hg : g = |p| := by
    change |c| * (‖u t‖*‖v t‖) = |c*(‖u t‖*‖v t‖)|
    rw [abs_mul,abs_of_pos (mul_pos hu hv)]
  have eqF : F = G • rankOne ℝ (e 0) (e 1) + p • rankOne ℝ n m + R := by
    have h₁ : G • rankOne ℝ (e 0) (e 1) = rankOne ℝ (a t) (k t) :=
      Control.Seed.strength_rankOne _ _
    have h₂ : p • rankOne ℝ n m = c • rankOne ℝ (u t) (v t) := by
      rw [← Control.Seed.strength_rankOne (u t) (v t),smul_smul]
    rw [h₁,h₂]
    unfold F R
    abel
  have hR : ‖R‖ ≤ 2*(Ω*δ) := (norm_add_le _ _).trans (by linarith only [hA,hE,big])
  obtain ⟨sw,ss⟩ := stretch_split (G := G) (h := p) (R := R) ho rfl hn hm
  rw [← eqF] at sw ss
  change ‖ω - (p • cross3 m n - G • e 2)‖ ≤ 4*‖R‖ at sw
  change ‖F ω - (G*p) • mixed e n m‖ ≤ 8*‖R‖*(|G|+|p|+‖R‖) at ss
  have hcn : ‖cross3 m n‖ = 1 := cross_unit hn hm hmn
  have hGl := (abs_le.mp hG).1
  have hGr := (abs_le.mp hG).2
  have hδN := mul_le_mul_of_nonneg_right hδ' hN.le
  have hG₀ : 0 < G := by linarith only [hGl,hδN,hN]
  have he₂ : ‖e 2‖ = 1 := ho.1 2
  refine ⟨?_,?_⟩
  · have h₁ := abs_norm_sub_norm_le ω (p • cross3 m n)
    have h₂ : ω - p • cross3 m n = (ω - (p • cross3 m n - G • e 2)) - G • e 2 := by abel
    rw [norm_smul,hcn,mul_one,Real.norm_eq_abs,← hg,h₂] at h₁
    refine h₁.trans ((norm_sub_le _ _).trans ?_)
    rw [norm_smul,he₂,mul_one,Real.norm_eq_abs,abs_of_pos hG₀]
    linarith only [sw,hR,small,hGr,hδN,hN]
  · obtain ⟨rho₀,rho₂⟩ := frozenRate_two h.frozen hκ hk hr
    let ρ := frozenRate κ r (w r/z r)
    have hg₀ : 0 ≤ g := by rw [hg]; exact abs_nonneg _
    have h₁ := (abs_norm_sub_norm_le (F ω) ((G*p) • mixed e n m)).trans ss
    rw [norm_smul,Real.norm_eq_abs,abs_mul,← hg,abs_of_pos hG₀] at h₁
    have h₂ : |G*g*‖mixed e n m‖ - g*(Ω*ρ)| ≤ g*(4*(Ω*δ)) := by
      have x₁ : N*‖mixed e n m‖ ≤ 3*Ω := by
        have := (abs_le.mp rate).2
        have := mul_le_mul_of_nonneg_left rho₂ hΩ.le
        have := mul_le_mul_of_nonneg_left hδ' hΩ.le
        linarith
      have x₂ : |(G-N)*‖mixed e n m‖| ≤ 3*(Ω*δ) := by
        rw [abs_mul,abs_of_nonneg (norm_nonneg (mixed e n m))]
        refine (mul_le_mul_of_nonneg_right hG (norm_nonneg _)).trans ?_
        linarith only [mul_le_mul_of_nonneg_left x₁ hδ.le]
      rw [show G*g*‖mixed e n m‖ - g*(Ω*ρ) =
        g*((G-N)*‖mixed e n m‖ + (N*‖mixed e n m‖ - Ω*ρ)) by ring,abs_mul,abs_of_nonneg hg₀]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hg₀
      linarith only [x₂,rate]
    have h₃ : 8*‖R‖*(G+g+‖R‖) ≤ 20*(Ω*δ)*(g+N) := by
      have y₁ : G+g+‖R‖ ≤ 5/4*(g+N) := by linarith only [hGr,hδN,hR,small,hg₀,hN]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) y₁ (by positivity)
        (by positivity)).trans_eq (by ring)
    have h₄ := (abs_sub_le ‖F ω‖ (G*g*‖mixed e n m‖) (g*(Ω*ρ))).trans
      (add_le_add (h₁.trans h₃) h₂)
    refine h₄.trans ?_
    change _ ≤ 24*Ω*δ*(g+N)
    nlinarith only [mul_nonneg (mul_pos hΩ hδ).le hN.le]

end
end FractalPaper.Strain
