import FractalPaper.StrainAssemble
import FractalPaper.StrainChain

/-! The slab estimates for a constructed solution: pointwise bounds at the
two maxima, and the vorticity along the path of each daughter centre. -/

open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology ContDiff

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Metric Handover Strain InnerProductSpace Parameters
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)

namespace Realization.Lineage
variable {h : Realization a Hv f t c} {j : ℕ} (l : h.Lineage j) (clock : Clock p₀ u t) {x : ℝ}

include clock

/-- The estimates at a point in one daughter packet. -/
theorem hit (v : (h.seq (j+1)).labels.Index) (hx : x ∈ Icc 0 (lag q₀ j)) {y : Vec3}
    (hy : (2*π) • y ∈ (h.seq (j+1)).stage.packetAt v (s q₀ j + x)) :
    let n₁ := ‖curl (h.velocity (s q₀ j + x)) y‖
    let n₂ := ‖Persist.stretch (h.velocity (s q₀ j + x)) y‖
    ∃ g, 0 ≤ g ∧ g ≤ (1+4*Strain.loss q₀ j)*l.power v x ∧ |n₁ - g| ≤ 2*M q₀ j ∧
      |n₂ - g*l.pace v x| ≤ noise q₀ j*(g+M q₀ j) := by
  obtain ⟨ht,ht'⟩ := slab_time (h := h) hx
  obtain ⟨g,g₀,g₁,g₂,g₄⟩ := inside_point (h.play.2 j) ht hy (l.inside v _ ht' _ hy).2 (l.wave v)
    (near (h := h) clock hx y)
  have hc : Strain.clock (h.seq j) (l.par v) (s q₀ j + x) = l.speed v*x := by
    unfold Strain.clock elapsed
    rw [add_sub_cancel_left,mul_comm]
    rfl
  rw [hc] at g₄
  exact ⟨g,g₀,g₁.trans (l.strength_le v hx),g₂,g₄⟩

omit l in
/-- The estimates away from all daughter packets. -/
theorem miss (hx : x ∈ Icc 0 (lag q₀ j)) {y : Vec3}
    (hy : ∀ v, (2*π) • y ∉ (h.seq (j+1)).stage.packetAt v (s q₀ j + x)) :
    ‖curl (h.velocity (s q₀ j + x)) y‖ ≤ 2*M q₀ j ∧
      ‖Persist.stretch (h.velocity (s q₀ j + x)) y‖ ≤ noise q₀ j*M q₀ j := by
  exact outside_point (h.play.2 j) (slab_time (h := h) hx).1 hy (near (h := h) clock hx y)

omit l in
/-- The parent bounds the maximal vorticity from below, at a point of its
peak close to a daughter and outside all daughter packets. -/
theorem vortex_floor (hx : x ∈ Icc 0 (lag q₀ j)) : M q₀ j/2 ≤ h.vortex (s q₀ j + x) := by
  let B := (h.seq j).stage
  let B' := (h.seq (j+1)).stage
  let r := s q₀ j + x
  have hq := h.large j
  have hr : r ∈ Ico 0 t := slab_open (h := h) clock hx
  obtain ⟨⟨r₁,last⟩,r₂⟩ := slab_time (h := h) hx
  have inv := B.result.stage.flow_inverse B.input.pos B.result.flow
    (left_mem_Icc.mpr B.input.pos.le) r₂
  have pos := radius_pos p₀ u W (j+1)
  have one := a.radius_small (j+1)
  obtain ⟨v⟩ := (h.seq (j+1)).labels.populated
  obtain ⟨⟨i,k⟩,e⟩ := (h.built.edge j).e.surjective v
  let z := (h.seq (j+1)).labels.z v
  let p : Vec3 := z + EuclideanSpace.single 0 (3*ρ p₀ u W (j+1))
  have far : ‖p - z‖ = 3*ρ p₀ u W (j+1) := by
    simp only [p,add_sub_cancel_left,EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  let y := (2*π)⁻¹ • B.Z 0 r p
  have back : (2*π) • y = B.Z 0 r p := smul_inv_smul₀ (by positivity) _
  have zero : latticeVector 0 = 0 := by ext; simp [latticeVector]
  have peak : B.peakAt i r ((2*π) • y) := by
    refine ⟨0,?_⟩
    rw [back,inv.1 p,zero,smul_zero,add_zero]
    refine h.child_peak j i k ?_
    rw [e,mem_closedBall,dist_eq_norm]
    exact far.trans_le (by linarith only [pos])
  have miss : ∀ w, (2*π) • y ∉ B'.packetAt w r := by
    rintro w ⟨q,⟨n,hn⟩,eq⟩
    rw [back,(h.play.2 j).coherence.2.1] at eq
    obtain rfl : q = p := inv.1.injective eq
    rw [← radius_eq] at hn
    by_cases hw : v = w
    · subst w
      by_cases h₀ : n = 0
      · rw [h₀,zero,smul_zero,add_zero] at hn
        linarith only [hn.trans' far.ge,pos]
      · have tri := norm_sub_le (p + (2*π) • latticeVector n - z) (p - z)
        rw [show p + (2*π) • latticeVector n - z - (p - z) = (2*π) • latticeVector n by abel] at tri
        linarith only [tri,hn,far,lattice_norm h₀,one,Real.pi_gt_three]
    · have sep := B'.packets.sep v w hw n
      rw [← radius_eq] at sep
      have tri := norm_sub_le (p + (2*π) • latticeVector n - (h.seq (j+1)).labels.z w) (p - z)
      rw [show p + (2*π) • latticeVector n - (h.seq (j+1)).labels.z w - (p - z) =
        z - (h.seq (j+1)).labels.z w + (2*π) • latticeVector n by abel] at tri
      linarith only [sep.trans tri,hn,far,pos]
  have key := h.peak_curl clock j i hr r₁ peak (Or.inr miss)
  have ortho := cross_norm ((B.node i).pair.ortho r ⟨(times hq j).2.1.trans r₁,r₂.2⟩)
  have h₁ := norm_sub_norm_le (cross3 (B.k i r) (B.a i r))
    (curlOfDerivativeCLM (fderiv ℝ (h.velocity r) y))
  rw [norm_sub_rev,ortho] at h₁
  have top := h.vortex_ge hr y
  change ‖curlOfDerivativeCLM (fderiv ℝ (h.velocity r) y)‖ ≤ _ at top
  obtain ⟨d,sm⟩ := B.peak_product_drift i ⟨r₁,r₂.2⟩
  have hM : 0 < M q₀ j := Real.exp_pos _
  have large := (noise_bounds hq j).2.2.2
  have big := power_large hq j (show (1/100:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at big
  linarith only [key,h₁,top,(abs_le.mp d).1,mul_le_mul_of_nonneg_right sm hM.le,large,big]

/-- The packet of a daughter contains the path of its centre. -/
theorem centre_hit (v : (h.seq (j+1)).labels.Index) (hx : x ∈ Icc 0 (lag q₀ j)) :
    (2*π) • h.centre (j+1) v (s q₀ j + x) ∈ (h.seq (j+1)).stage.packetAt v (s q₀ j + x) := by
  have ht := slab_open (h := h) clock hx
  exact (h.seq (j+1)).stage.packet_of_peak v ⟨ht.1,ht.2.le.trans (clock.bracket (j+1)).2.le⟩
    (h.centre_peak clock (j+1) v ⟨ht.1,ht.2.le⟩)

/-- The full strength at the end of the generation. -/
theorem final_strength (v : (h.seq (j+1)).labels.Index) :
    (1-Strain.loss q₀ j)*M q₀ (j+1) ≤
      ‖curl (h.velocity (s q₀ (j+1))) (h.centre (j+1) v (s q₀ (j+1)))‖ := by
  have hq := h.large j
  have hM := (Real.exp_pos (sigma q₀ (j+1)) : 0 < M q₀ (j+1))
  have key := h.centre_strength clock (j+1) v
  have node := (h.seq (j+1)).stage.node v
  have mem : s q₀ (j+1) ∈ Icc (s q₀ (j+1-1)) (T q₀ (j+1)) :=
    ⟨(times hq (j+1)).2.1,(times hq (j+1)).2.2.le⟩
  have ortho := cross_norm (node.pair.ortho _ mem)
  rw [node.terminal] at ortho
  have h₁ := norm_sub_norm_le (cross3 ((h.seq (j+1)).stage.k v (s q₀ (j+1)))
    ((h.seq (j+1)).stage.a v (s q₀ (j+1))))
    (curlOfDerivativeCLM (fderiv ℝ (h.velocity (s q₀ (j+1)))
      (h.centre (j+1) v (s q₀ (j+1)))))
  rw [norm_sub_rev,ortho] at h₁
  have h₂ : 4*(M q₀ (j+1)^(1/100:ℝ)+4) ≤ Strain.loss q₀ j*M q₀ (j+1) := by
    have hm := M_succ q₀ j
    have hm₀ : 0 < M q₀ j := Real.exp_pos _
    have hm₁ : 1 ≤ M q₀ j := one_le_two.trans (M_two (by linarith only [hq]) j)
    have e₁ : M q₀ (j+1)^(1/100:ℝ) = M q₀ j^4 := by
      rw [hm,← Real.rpow_natCast,← Real.rpow_mul hm₀.le,← Real.rpow_natCast]
      norm_num
    have e₂ : (M q₀ j)⁻¹ ≤ Strain.loss q₀ j := by
      rw [← Real.rpow_neg_one,Strain.loss]
      exact Real.rpow_le_rpow_of_exponent_le hm₁ (by norm_num)
    have big : 100 ≤ M q₀ j := by
      have := power_large hq j (show (1/100:ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at this
      linarith only [this]
    rw [e₁]
    have h₃ : M q₀ j^5 ≤ (M q₀ j)⁻¹*M q₀ (j+1) := by
      rw [hm,inv_mul_eq_div,le_div_iff₀ hm₀,← pow_succ]
      exact pow_le_pow_right₀ hm₁ (by norm_num)
    refine le_trans ?_ (h₃.trans (mul_le_mul_of_nonneg_right e₂ hM.le))
    have h₄ : 1 ≤ M q₀ j^4 := one_le_pow₀ hm₁
    have h₅ := mul_le_mul_of_nonneg_right big (zero_le_one.trans h₄)
    have h₆ : M q₀ j^5 = M q₀ j*M q₀ j^4 := by ring
    linarith only [h₄,h₅,h₆]
  change _ ≤ ‖curlOfDerivativeCLM (fderiv ℝ (h.velocity (s q₀ (j+1)))
      (h.centre (j+1) v (s q₀ (j+1))))‖
  linarith only [h₁,h₂,key]

/-- The sharp lower bound of the maximal vorticity by any daughter. -/
theorem sharp (v : (h.seq (j+1)).labels.Index) (hx : x ∈ Icc 0 (lag q₀ j)) :
    let L := strengthLog (l.κ v) (l.speed v) (noise q₀ j) (l.z v)
    (1-Strain.loss q₀ j)*M q₀ (j+1)*Real.exp (L x-L (lag q₀ j)) ≤
      h.vortex (s q₀ j + x) + 3*M q₀ j := by
  intro L
  have hq := h.large j
  have hl := lag_pos hq j
  have hκ := relative_small (h.seq j) (l.par v)
  have hω : 0 < l.speed v := Strain.speed_pos (h.seq j) (l.par v)
  have hT : l.speed v*lag q₀ j ≤ effective q₀ j (l.b v) (l.κ v)/l.κ v+1 := by
    rw [effective,mul_div_cancel_left₀ _ (show l.κ v ≠ 0 from hκ.1.ne')]
    exact le_add_of_nonneg_right zero_le_one
  have hN : s q₀ (j+1) < t := (clock.bracket (j+1)).1
  have hN₀ : 0 < s q₀ (j+1) := by
    have h₀ := (times hq j).1.trans (times hq j).2.1
    unfold lag at hl
    linarith only [hl,h₀]
  have endT : s q₀ j + lag q₀ j = s q₀ (j+1) := by unfold lag; ring
  let γ := h.centre (j+1) v
  have path (r : ℝ) (hr : r ∈ Icc 0 (s q₀ (j+1))) :=
    Persist.vorticity_path h.evolution.euler hN₀ hN (γ := γ) (fun r hr =>
      (h.centre_path (j+1) v ⟨hr.1,hr.2.trans_lt hN⟩).mono
        (fun x hx => ⟨hx.1,hx.2.trans_lt hN⟩)) hr
  let y (r : ℝ) := curl (h.velocity (s q₀ j + r)) (γ (s q₀ j + r))
  have dy (r : ℝ) (hr : r ∈ Icc 0 (lag q₀ j)) : HasDerivWithinAt y
      (Persist.stretch (h.velocity (s q₀ j + r)) (γ (s q₀ j + r))) (Icc 0 (lag q₀ j)) r := by
    have shift : HasDerivWithinAt (fun r => s q₀ j + r) 1 (Icc 0 (lag q₀ j)) r :=
      ((hasDerivAt_id' r).const_add _).hasDerivWithinAt
    have maps : MapsTo (fun r => s q₀ j + r) (Icc 0 (lag q₀ j)) (Icc 0 (s q₀ (j+1))) := by
      intro r hr
      have := slab_time (h := h) hr
      exact ⟨this.2.1,this.1.2⟩
    have d := (path _ (maps hr)).scomp r shift maps
    rw [one_smul] at d
    exact d
  have hM : 0 < M q₀ j := Real.exp_pos _
  have key := backward (l.wave v).frozen hκ.1 hω hT (noise_bounds hq j).1 hM dy
    (fun r hr => ?_) hx
  · have h₁ := h.vortex_ge (slab_open (h := h) clock hx) (γ (s q₀ j + x))
    have h₂ := final_strength (h := h) clock v
    rw [← endT] at h₂
    have h₃ : (1-Strain.loss q₀ j)*M q₀ (j+1) ≤ ‖y (lag q₀ j)‖ + 3*M q₀ j := by
      exact h₂.trans (le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans (key.trans ?_)
    exact add_le_add_left h₁ _
  · obtain ⟨g,g₀,_,g₂,g₄⟩ := l.hit clock v hr (centre_hit (h := h) clock v hr)
    change |‖y r‖-g| ≤ _ at g₂
    have hg : g ≤ ‖y r‖+2*M q₀ j := by linarith only [(abs_le.mp g₂).1]
    have hp : 0 ≤ l.pace v r := by
      have mem : l.speed v*r ∈ Icc 0 (effective q₀ j (l.b v) (l.κ v)/l.κ v+1) :=
        ⟨mul_nonneg hω.le hr.1,(mul_le_mul_of_nonneg_left hr.2 hω.le).trans hT⟩
      exact mul_nonneg hω.le (frozenRate_two (l.wave v).frozen hκ.1 hκ.2.2.2 mem).1
    have h₁ := (abs_le.mp g₄).2
    have h₂ := mul_le_mul_of_nonneg_right hg hp
    have h₃ := mul_le_mul_of_nonneg_left hg (noise_bounds hq j).1.le
    change ‖Persist.stretch _ _‖ ≤ (‖y r‖+2*M q₀ j)*l.pace v r + _
    linarith only [h₁,h₂,h₃]

theorem slab : Slab q₀ j l.b l.κ l.z l.w (fun x => h.vortex (s q₀ j + x))
    (fun x => h.tension (s q₀ j + x)) where
  large := h.large j
  primary v := ⟨((h.seq j).stage.synced (l.par v)).bounds.1,
    ((h.seq j).stage.synced (l.par v)).bounds.2.1⟩
  secondary v := (relative_small (h.seq j) (l.par v)).2
  frozen v := (l.wave v).frozen
  floor x hx := vortex_floor clock hx
  upper x hx := by
    have ht := slab_open (h := h) clock hx
    obtain ⟨y,hy⟩ := Realization.attained (Persist.stretch_continuous (h.smooth ht))
    change h.tension (s q₀ j + x) = _ at hy
    by_cases in' : ∃ v, (2*π) • y ∈ (h.seq (j+1)).stage.packetAt v (s q₀ j + x)
    · obtain ⟨v,hv⟩ := in'
      obtain ⟨g,g₀,g₁,g₂,g₄⟩ := l.hit clock v hx hv
      have w := h.vortex_ge ht y
      refine Or.inr ⟨v,g,g₀,g₁,by linarith only [(abs_le.mp g₂).1,w],?_⟩
      have := (abs_le.mp g₄).2
      change h.tension _ ≤ g*l.pace v x + _
      linarith only [this,hy]
    · push Not at in'
      exact Or.inl (hy.trans_le (miss (h := h) clock hx in').2)
  lower x hx := by
    have ht := slab_open (h := h) clock hx
    obtain ⟨y,hy⟩ := Realization.attained (Persist.curl_smooth (h.smooth ht)).continuous
    change h.vortex (s q₀ j + x) = _ at hy
    by_cases in' : ∃ v, (2*π) • y ∈ (h.seq (j+1)).stage.packetAt v (s q₀ j + x)
    · obtain ⟨v,hv⟩ := in'
      obtain ⟨g,g₀,g₁,g₂,g₄⟩ := l.hit clock v hx hv
      have w := h.tension_ge ht y
      refine Or.inr ⟨v,g,g₀,g₁,by rw [hy]; exact g₂,?_⟩
      have := (abs_le.mp g₄).1
      change g*l.pace v x ≤ h.tension _ + _
      linarith only [this,w]
    · push Not at in'
      exact Or.inl (hy.trans_le (miss (h := h) clock hx in').1)
  sharp v x hx := l.sharp clock v hx

end Realization.Lineage
end
end FractalPaper.Bands
