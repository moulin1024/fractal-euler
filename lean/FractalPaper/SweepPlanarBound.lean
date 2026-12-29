import FractalPaper.SweepPlanarMass

/-! The swept volume of a late generation of the planar family. With the
scale exp(-σ_i/2) of the remaining time, the squares number about its
inverse square and each ball costs its cube, so one power of the scale is
left. This is the exponent 1/800 relative to the next amplitude. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology ENNReal

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open MeasureTheory Handover Endpoint.Period

variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels} {V : Vec3 → Vec3}
    {f : Seed.Frame I V} {a : Schedule p₀ u W} {hd : (2:ℝ) ∈ Icc 2 3}

namespace Schedule

theorem reach_scale (a : Schedule p₀ u W) {j : ℕ} {x : ℝ} (hx : x ≤ scaleQ p₀ u W j) :
    reach p₀ u W j ≤ Real.exp (-x) :=
  (a.reach_le j).trans (Real.exp_le_exp.mpr (neg_le_neg hx))

theorem radius_scale (a : Schedule p₀ u W) {j : ℕ} {x : ℝ} (hx : x ≤ scaleQ p₀ u W j) :
    ρ p₀ u W j ≤ Real.exp (-x) := by
  unfold ρ Layers.radius
  rw [Real.exp_le_exp]
  linarith only [hx,a.sigma_one j]

/-- Squares per side at the scale exp(-x) between two generations. -/
theorem squares_scale (a : Schedule p₀ u W) {k : ℕ} {x : ℝ} (hx : scaleQ p₀ u W k ≤ x) :
    ((a.grid k (.many 2 hd)).squares (Real.exp (-x)) : ℝ) ≤
      2 * (ρ p₀ u W k * Real.exp (x + 320*scaleσ p₀ u k)) := by
  have ha : 0 ≤ (a.grid k (.many 2 hd)).a := by
    change 0 ≤ 16 * ρ p₀ u W (k+1)
    have := radius_pos p₀ u W (k+1)
    positivity
  refine (Grid.squares_le _ (Real.exp_pos _) ha (a.admissible k (.many 2 hd)).side).trans ?_
  have hr := radius_pos p₀ u W k
  have hσ := a.sigma_one k
  have one : 1 ≤ ρ p₀ u W k * Real.exp (x + 320*scaleσ p₀ u k) := by
    unfold ρ Layers.radius
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith only [hx])
  have grow : Real.exp x ≤ Real.exp (x + 320*scaleσ p₀ u k) :=
    Real.exp_le_exp.mpr (by linarith only [hσ])
  rw [Real.exp_neg,div_inv_eq_mul]
  have main := mul_le_mul_of_nonneg_left grow hr.le
  have pos : 0 ≤ ρ p₀ u W k * Real.exp x := by positivity
  linarith only [main,one,pos]

end Schedule

namespace Realization

private theorem cube_exp {A x y : ℝ} : (A * Real.exp (y - x))^3 = A^3 * Real.exp (3*y - 3*x) := by
  rw [mul_pow,← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Upper estimate for generation i+1, whose launch is at the time s_i. -/
theorem planar_mass (h : Realization a Hv f t (fun _ => .many 2 hd)) (clock : Clock p₀ u t)
    (roots : SmallRoots h.seq) {ε : ℝ} (hε : 0 ≤ ε) {i : ℕ} (paid : Paid p₀ u W ε i)
    {y : Vec3} {K v : ℝ}
    (speed : ∀ s ∈ Icc 0 t, ∀ x, ‖unit (2*π) (h.seq (i+1)).stage.U s x‖ ≤ K) (hv : ‖y‖ + K ≤ v) :
    torusMeasure (sweep (h.seq (i+1)).stage t y) ≤ ENNReal.ofReal
      (16*(4+14*v)^3 * Real.exp (-((1-7*ε) * (scaleσ p₀ u i/2)))) := by
  let x := scaleσ p₀ u i/2
  have hx : 0 < x := half_pos (one_pos.trans_le (a.sigma_one i))
  have hv' : 0 ≤ v := (add_nonneg (norm_nonneg y)
    ((norm_nonneg _).trans (speed 0 (left_mem_Icc.mpr clock.pos.le) 0))).trans hv
  have top : x ≤ scaleQ p₀ u W (i+1) := by
    have h₁ := a.cap (i+1)
    rw [sigma_step] at h₁
    unfold x
    linarith only [h₁,a.sigma_one i]
  have time : 7*(v*(t - Parameters.s (Real.log (p₀*u)) i)) ≤ 14*v*Real.exp (2*ε*x - x) := by
    have d := duration_bound clock a.log i
    have e := mul_le_mul_of_nonneg_right paid.clock (zero_le_one.trans (a.sigma_one i))
    have d' : t - Parameters.s (Real.log (p₀*u)) i ≤ 2*Real.exp (2*ε*x - x) := by
      refine d.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) two_pos.le)
      unfold x
      linarith only [e]
    linarith only [mul_le_mul_of_nonneg_left d' hv']
  have low : reach p₀ u W (i+1) ≤ Real.exp (-x) := a.reach_scale top
  have ex : 0 ≤ ε*x := mul_nonneg hε hx.le
  by_cases first : x ≤ scaleQ p₀ u W 0
  · obtain ⟨cell,near⟩ := h.root_cells clock (i+1)
    refine (h.sweep_cells clock (i+1) speed hv cell (reach_pos 0).le near).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have four : (Fintype.card (h.seq 0).labels.Index : ℝ) ≤ 4 := by
      change (population h.seq 0 : ℝ) ≤ 4
      rcases roots with h | h <;> rw [h] <;> norm_num
    have base : reach p₀ u W (i+1) + 7*(v*(t - Parameters.s (Real.log (p₀*u)) i)) +
        reach p₀ u W 0 ≤ (4+14*v) * Real.exp (2*ε*x - x) := by
      have g : Real.exp (-x) ≤ Real.exp (2*ε*x - x) :=
        Real.exp_le_exp.mpr (by linarith only [ex])
      have pos := Real.exp_pos (2*ε*x - x)
      linarith only [low,time,a.reach_scale first,g,pos]
    have nn : 0 ≤ reach p₀ u W (i+1) + 7*(v*(t - Parameters.s (Real.log (p₀*u)) i)) +
        reach p₀ u W 0 := by
      have h₁ := (reach_pos (p₀ := p₀) (u := u) (W := W) (i+1)).le
      have h₂ := (reach_pos (p₀ := p₀) (u := u) (W := W) 0).le
      have h₃ := sub_nonneg.mpr (clock.bracket i).1.le
      positivity
    have cube := (pow_le_pow_left₀ nn base 3).trans_eq cube_exp
    refine (mul_le_mul four cube (pow_nonneg nn 3) (by norm_num)).trans ?_
    have e : Real.exp (3*(2*ε*x) - 3*x) ≤ Real.exp (-((1-7*ε)*x)) :=
      Real.exp_le_exp.mpr (by linarith only [ex,hx])
    have A : 0 ≤ (4+14*v)^3 := by positivity
    have := mul_le_mul_of_nonneg_left e A
    have pos : 0 ≤ (4+14*v)^3 * Real.exp (-((1-7*ε)*x)) := by positivity
    linarith only [this,pos]
  · have ex' : ∃ m, x ≤ scaleQ p₀ u W m := ⟨i+1,top⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_one_of_ne_zero (n := Nat.find ex')
      (fun h => first (h ▸ Nat.find_spec ex'))
    have up : x ≤ scaleQ p₀ u W (k+1) := hk ▸ Nat.find_spec ex'
    have lo : scaleQ p₀ u W k < x := not_le.mp (Nat.find_min ex' (by omega))
    have le : k+1 ≤ i+1 := hk ▸ Nat.find_min' ex' top
    obtain ⟨cell,near⟩ := h.plane_cells clock le (Real.exp_pos (-x))
    refine (h.sweep_cells clock (i+1) speed hv cell (by
      have := radius_pos p₀ u W (k+1); positivity) near).trans (ENNReal.ofReal_le_ofReal ?_)
    let σk := scaleσ p₀ u k
    have hσ : 1 ≤ σk := a.sigma_one k
    have cost := (paid.planes k lo up).trans (mul_le_mul_of_nonneg_left lo.le hε)
    unfold planeCost at cost
    let E := ρ p₀ u W k * Real.exp (x + 320*σk)
    have card : (Fintype.card ((h.seq k).labels.Index × Fin (a.grid k (.many 2 hd)).m ×
        Fin ((a.grid k (.many 2 hd)).squares (Real.exp (-x))) ×
        Fin ((a.grid k (.many 2 hd)).squares (Real.exp (-x)))) : ℝ) ≤
        16 * Real.exp (2*x + 640*σk + 3*Real.sqrt (scaleQ p₀ u W k) +
          2*Real.sqrt (scaleQ p₀ u W (k+1))) := by
      have sq : ((a.grid k (.many 2 hd)).squares (Real.exp (-x)) : ℝ) ≤ 2*E :=
        a.squares_scale lo.le
      have pop := h.built.upper_population roots k
      have main : ((a.grid k (.many 2 hd)).m : ℝ) ≤
          Real.exp (2*Real.sqrt (scaleQ p₀ u W (k+1))) := by
        change (mainCount p₀ u W 2 k : ℝ) ≤ _
        rw [mainCount_upper]
        exact Nat.floor_le (Real.exp_pos _).le
      have hr := radius_pos p₀ u W k
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      change (population h.seq k : ℝ) * _ ≤ _
      calc
        _ ≤ (population h.seq k : ℝ) * (Real.exp (2*Real.sqrt (scaleQ p₀ u W (k+1))) *
            ((2*E)*(2*E))) := by gcongr
        _ = 4 * (population h.seq k * ρ p₀ u W k^2) *
            (Real.exp (2*Real.sqrt (scaleQ p₀ u W (k+1))) *
              (Real.exp (x+320*σk) * Real.exp (x+320*σk))) := by unfold E; ring
        _ ≤ 4 * (4*Real.exp (3*Real.sqrt (scaleQ p₀ u W k))) *
            (Real.exp (2*Real.sqrt (scaleQ p₀ u W (k+1))) *
              (Real.exp (x+320*σk) * Real.exp (x+320*σk))) := by gcongr
        _ = 16 * (Real.exp (3*Real.sqrt (scaleQ p₀ u W k)) *
            (Real.exp (2*Real.sqrt (scaleQ p₀ u W (k+1))) *
              (Real.exp (x+320*σk) * Real.exp (x+320*σk)))) := by ring
        _ = _ := by
          rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
          ring_nf
    let side := reach p₀ u W (i+1) + 7*(v*(t - Parameters.s (Real.log (p₀*u)) i)) +
      Real.exp (scaleσ p₀ u (k+1)/100) * (2*Real.exp (-x) + ρ p₀ u W (k+1))
    have base : side ≤ (4+14*v) * Real.exp ((2*ε*x + 4*σk) - x) := by
      have s₁ : Real.exp (scaleσ p₀ u (k+1)/100) * (2*Real.exp (-x) + ρ p₀ u W (k+1)) ≤
          3*Real.exp ((2*ε*x + 4*σk) - x) := by
        have r := a.radius_scale up
        have eq : scaleσ p₀ u (k+1)/100 = 4*σk := by rw [sigma_step]; ring
        rw [eq]
        calc
          _ ≤ Real.exp (4*σk) * (3*Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left (by linarith only [r]) (Real.exp_pos _).le
          _ = 3*Real.exp (4*σk - x) := by rw [mul_left_comm,← Real.exp_add]; rfl
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith only [ex])) (by norm_num)
      have s₂ : Real.exp (-x) ≤ Real.exp ((2*ε*x + 4*σk) - x) :=
        Real.exp_le_exp.mpr (by linarith only [ex,hσ])
      have s₃ : 14*v*Real.exp (2*ε*x - x) ≤ 14*v*Real.exp ((2*ε*x + 4*σk) - x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hσ])) (by positivity)
      unfold side
      linarith only [low,time,s₁,s₂,s₃]
    have nn : 0 ≤ side := by
      have h₁ := (reach_pos (p₀ := p₀) (u := u) (W := W) (i+1)).le
      have h₂ := radius_pos p₀ u W (k+1)
      have h₃ := sub_nonneg.mpr (clock.bracket i).1.le
      unfold side
      positivity
    have cube := (pow_le_pow_left₀ nn base 3).trans_eq cube_exp
    refine (mul_le_mul card cube (pow_nonneg nn 3) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    change _ ≤ -((1-7*ε)*x)
    linarith only [cost]

end Realization

end
end FractalPaper.Bands
