import FractalPaper.TreeMotion

/-! A common quantitative neighborhood of every root. The approximation
index used for the flow is independent of the velocity index. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

set_option maxHeartbeats 850000
variable {p₀ : ℕ} {u H : ℝ} {W : ℕ → ℝ} {I J : Labels} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)

variable {D d B tEnd : ℝ} {v : Vec3 → Vec3}
  {f : Seed.Frame I v} {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
  {seq : ∀ j, Position p₀ u H W j}

structure FieldBound (B : ℝ) (v : Vec3 → Vec3) : Prop where
  pos : 0 < B
  size : ∀ x, ‖Seed.physical v x‖ ≤ B
  lip : ∀ x y, ‖Seed.physical v x - Seed.physical v y‖ ≤ B*‖x-y‖

theorem field_bound (hv : Seed.Field D v) : ∃ B, FieldBound B v := by
  obtain ⟨A,hA,hv₀⟩ := hv.smooth.exists_jet_bound 0
  obtain ⟨C,hC,hv₁⟩ := hv.smooth.exists_jet_bound 1
  let B := 1+2*π*A+C
  have sm : ContDiff ℝ ∞ (Seed.physical v) := by
    have := hv.smooth.smooth
    unfold Seed.physical Endpoint.Period.scale
    fun_prop
  refine ⟨B,by unfold B; positivity,?_,?_⟩
  · intro x
    have h : ‖v ((2*π)⁻¹ • x)‖ ≤ A := by simpa only [norm_iteratedFDeriv_zero] using hv₀ ((2*π)⁻¹ • x)
    change ‖(2*π) • v ((2*π)⁻¹ • x)‖ ≤ B
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by unfold B; linarith)
  · intro x y
    have hd (z : Vec3) : ‖fderiv ℝ (Seed.physical v) z‖ ≤ B := by
      rw [Seed.physical_deriv]
      have h := hv₁ ((2*π)⁻¹ • z)
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (le_add_of_nonneg_left (by positivity))
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => sm.differentiable (by simp) z)
      (fun z _ => hd z) (mem_univ y) (mem_univ x)

def rootRadius (p₀ : ℕ) (u : ℝ) :=
  (Real.exp u * ((M (Real.log (p₀*u)) 0)^10)^32)⁻¹

def regionError (p₀ : ℕ) (u H B d : ℝ) :=
  let t := T (Real.log (p₀*u)) 0
  2*Real.exp (-(49/100:ℝ)*u) + H*t + 2/d*(B*((2/d*B+H+2)*t + 3*Real.exp (-u)))

theorem radius_le (hq : 1 ≤ q₀) : rootRadius p₀ u ≤ Real.exp (-u) := by
  rw [rootRadius,Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (le_mul_of_one_le_right (Real.exp_pos _).le
    (one_le_pow₀ (one_le_pow₀ (one_le_two.trans (M_two hq 0)))))

theorem time_zero_limit (hp : 1 ≤ p₀) :
    Tendsto (fun u : ℝ => T (Real.log (p₀*u)) 0) atTop (𝓝 0) := by
  have hp₀ : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have hl : Tendsto (fun u : ℝ => Real.log (p₀*u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp₀)
  have ha := (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hl
  simp only [Seed.root_time,neg_div]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ha.atTop_div_const (by norm_num)))

theorem region_limit (hp : 1 ≤ p₀) (H B d : ℝ) :
    Tendsto (fun u : ℝ => regionError p₀ u H B d) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h₁ : Tendsto (fun u : ℝ => Real.exp (-(49/100:ℝ)*u)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact h₀.comp (tendsto_id.const_mul_atTop (by norm_num))
  have ht := time_zero_limit hp
  simpa only [regionError,mul_zero,add_zero] using
    ((h₁.const_mul 2).add (ht.const_mul H)).add
      ((((ht.const_mul (2/d*B+H+2)).add (h₀.const_mul 3)).const_mul B).const_mul (2/d))

theorem Plays.in_region (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ u)
    (hT : ∀ j, tEnd ≤ T q₀ j) (init : Seed.Initialized f S) (hH : 1 ≤ H)
    (hv : FieldBound B v) (j k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 tEnd)
    (x z : Vec3) (hx : ‖x-z‖ ≤ 3*rootRadius p₀ u) :
    let y := (seq k).stage.X 0 t x
    let amp := Seed.amplitude p₀ u f.d
    ‖(seq j).stage.U t y - amp • Seed.physical v z‖ ≤ regionError p₀ u H B f.d := by
  intro y l
  have hd := f.pos
  have hb := hv.pos
  have t₀ := ht.2.trans (hT 0)
  have hq : 1 ≤ q₀ := (by norm_num : (1:ℝ) ≤ 1000000).trans
    (S.synced (Classical.arbitrary I.Index)).large
  have close : ‖y-z‖ ≤ (2/f.d*B+H+2)*T q₀ 0 + 3*Real.exp (-u) :=
    (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add
      ((h.seed_motion hp hu hT init hH hv.size k t ht x).trans
        (mul_le_mul_of_nonneg_left t₀ (by positivity)))
      (hx.trans (mul_le_mul_of_nonneg_left (radius_le hq) (by norm_num))))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (l • Seed.physical v y) _).trans
    (add_le_add ((h.seed_close hp hu hT init j t ht y).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left t₀ (by positivity)) _)) ?_)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (show 0 ≤ l from init.positive.le)]
  exact mul_le_mul init.upper ((hv.lip y z).trans (mul_le_mul_of_nonneg_left close hb.le))
    (norm_nonneg _) (by positivity)

end
end FractalPaper.Handover
