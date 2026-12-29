import FractalPaper.SweepCover
import FractalPaper.BandSlice
import FractalPaper.BandSingleLimit

/-! The mass of the swept set of a one-plane family. The path of each
centre is divided at the radius of the deformed support. -/

open Set MeasureTheory TorusEuler
open scoped Real ENNReal

namespace FractalPaper.Bands
noncomputable section

open Handover Control Control.Seed Endpoint.Period

/-- The exponent B_D of the swept volume at a scale r. -/
def sweepLoss (D r : ℝ) : ℝ := if D = 2 then r / Real.log r else (2-D)*r

theorem sweepLoss_eq (D r : ℝ) : sweepLoss D r = 2*r - singleG D r := by
  unfold sweepLoss singleG
  split_ifs <;> ring

variable {p₀ j : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}

theorem support_square (a : Schedule p₀ u W) (j : ℕ) :
    Real.exp (scaleσ p₀ u j/100) * ρ p₀ u W j ≤ 1 ∧
    (Real.exp (scaleσ p₀ u j/100) * ρ p₀ u W j)^2 ≤ Real.exp (-(2*scaleQ p₀ u W j)) := by
  have hσ := a.sigma_one j
  have hq := a.q_ge j
  unfold ρ Layers.radius
  rw [← Real.exp_add,← Real.exp_nat_mul]
  constructor
  · rw [Real.exp_le_one_iff]
    linarith only [hσ,hq]
  · rw [Real.exp_le_exp]
    push_cast
    linarith only [hσ]

private theorem floor_near {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ⌊a⌋₊ = ⌊b⌋₊) :
    |a - b| ≤ 1 := by
  have la := Nat.floor_le ha
  have lb := Nat.floor_le hb
  have ua := Nat.lt_floor_add_one a
  have ub := Nat.lt_floor_add_one b
  rw [h] at la ua
  exact abs_le.mpr ⟨by linarith only [la,lb,ua,ub],by linarith only [la,lb,ua,ub]⟩

/-- No assumption on the placement enters here. -/
theorem tube_mass (a : Schedule p₀ u W) (S : Stage p₀ u Hv W j I) (h₀ : 0 ≤ t)
    (ht : t ≤ Parameters.T (Real.log (p₀*u)) j) {K : ℝ} (hK : 0 ≤ K)
    (speed : ∀ s ∈ Icc 0 t, ∀ x, ‖unit (2*π) S.U s x‖ ≤ K) (y : Vec3) :
    torusMeasure (sweep S t y) ≤ ENNReal.ofReal
      (8 * (7*(t*(‖y‖+K)) + 1) * (Fintype.card I.Index * Real.exp (-(2*scaleQ p₀ u W j)))) := by
  let r := tubeRadius p₀ u W j
  let V := ‖y‖ + K
  have hr : 0 < r := tubeRadius_pos
  have hV : 0 ≤ V := by positivity
  let N := ⌊t*V/r⌋₊
  let ι := I.Index × Icc (0:ℝ) t
  have nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ s*V/r := by positivity
  let cell (i : ι) : I.Index × Fin (N+1) := (i.1,⟨⌊(i.2:ℝ)*V/r⌋₊,
    Nat.lt_succ_of_le (Nat.floor_mono (by have := i.2.2.2; gcongr))⟩)
  have near (i i' : ι) (h : cell i = cell i') :
      ‖centrePath S y i.1 i.2 - centrePath S y i'.1 i'.2‖ ≤ r := by
    obtain ⟨i,s⟩ := i
    obtain ⟨i',s'⟩ := i'
    obtain ⟨hi,hc⟩ := Prod.ext_iff.mp h
    obtain rfl : i = i' := hi
    have hf := floor_near (nn s s.2.1) (nn s' s'.2.1) (congrArg Fin.val hc)
    refine (centrePath_lip S ht speed y i s.2 s'.2).trans ?_
    rw [← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos hr,abs_of_nonneg hV,div_le_iff₀ hr,
      one_mul,mul_comm] at hf
    exact hf
  have cover : sweep S t y ⊆ ⋃ i : ι, Bumps.S (centrePath S y i.1 i.2) r := by
    intro x hx
    obtain ⟨i,s,hs,h⟩ := sweep_path S ht hx
    exact mem_iUnion.mpr ⟨(i,⟨s,(clock_nonneg _ _).trans hs.1,hs.2⟩),h⟩
  refine (cell_mass hr hr.le _ cell near cover).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨one,sq⟩ := support_square a j
  let m := Real.exp (scaleσ p₀ u j/100) * ρ p₀ u W j
  have hm : 0 < m := mul_pos (Real.exp_pos _) (radius_pos _ _ _ _)
  have eq : r = m/(2*π) :=
    (mul_left_comm _ _ _).trans ((mul_comm _ _).trans (div_eq_mul_inv _ _).symm)
  have count : ((N+1 : ℕ) : ℝ) ≤ t*V*(2*π)/m + 1 := by
    push_cast
    refine add_le_add_left ((Nat.floor_le (nn t h₀)).trans_eq ?_) 1
    rw [eq,div_div_eq_mul_div]
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have cube : (2*π*(r+r))^3 = 8*m^3 := by
    rw [eq]
    field_simp
    ring
  have hpi : 2*π ≤ 7 := by linarith only [Real.pi_lt_d2]
  have tV : 0 ≤ t*V := mul_nonneg h₀ hV
  have main : ((N+1 : ℕ) : ℝ) * (8*m^3) ≤
      8*(7*(t*V)+1) * Real.exp (-(2*scaleQ p₀ u W j)) := by
    calc
      _ ≤ (t*V*(2*π)/m+1)*(8*m^3) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = 8*(t*V*(2*π)+m)*m^2 := by field_simp
      _ ≤ 8*(7*(t*V)+1)*m^2 := by
        have h := mul_le_mul_of_nonneg_left hpi tV
        exact mul_le_mul_of_nonneg_right
          (by linarith only [h,show m ≤ 1 from one]) (sq_nonneg m)
      _ ≤ _ := by gcongr
  rw [cube,mul_assoc]
  exact (mul_le_mul_of_nonneg_left main (Nat.cast_nonneg _)).trans_eq (by ring)

namespace Schedule

theorem sweepLoss_ge (a : Schedule p₀ u W) {D : ℝ} (hD : D ∈ Icc (0:ℝ) 2) (j : ℕ) :
    0 ≤ singleG D (scaleQ p₀ u W j) := by
  have hq : 10 ≤ scaleQ p₀ u W j := (show (10:ℝ) ≤ u by linarith only [a.hundred]).trans
    (le_scaleQ' a.degree_two (one_pos.trans_le a.initial) j)
  have pos : 0 < scaleQ p₀ u W j := by linarith only [hq]
  rcases hD.2.eq_or_lt with rfl|h
  · have hl : 1 ≤ Real.log (scaleQ p₀ u W j) :=
      (Real.le_log_iff_exp_le pos).mpr (by linarith only [Real.exp_one_lt_three,hq])
    rw [singleG_two]
    linarith only [div_le_self pos.le hl,pos]
  · rw [singleG_linear h]
    exact mul_nonneg hD.1 pos.le

end Schedule

variable {V : Vec3 → Vec3} {f : Seed.Frame I V} {a : Schedule p₀ u W}
variable {seq : ∀ j, Position p₀ u Hv W j} {D : ℝ} {hd : D ∈ Icc (0:ℝ) 2}

theorem Built.single_population (h : Built a (fun _ => .single D hd) seq)
    (roots : SmallRoots seq) (j : ℕ) :
    (population seq j : ℝ) ≤ 4 * Real.exp (singleG D (scaleQ p₀ u W j)) := by
  have next (j : ℕ) : population seq (j+1) =
      population seq j * singleCount D (scaleQ p₀ u W j) (scaleQ p₀ u W (j+1)) :=
    (h.count j).trans (congrArg (population seq j * ·) (a.grid_single hd j))
  have pos : 0 < population seq 0 := by rcases roots with h | h <;> omega
  obtain ⟨_,_,hb⟩ := a.single_totals hd.1 hd.2 pos next
  have pj : 0 < (population seq j : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < population seq j)
  have four : Real.log (population seq 0) ≤ Real.log 4 := Real.log_le_log (by exact_mod_cast pos)
    (by rcases roots with h | h <;> rw [h] <;> norm_num)
  rw [← Real.log_le_log_iff pj (by positivity),Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp]
  linarith only [(hb j).2,four,a.sweepLoss_ge hd 0]

end
end FractalPaper.Bands
