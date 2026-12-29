import FractalPaper.StrainRate

/-! The two mixed products of an older and a younger shear as a single
rank-one matrix, with the relative error of the transfer window. -/
open Set TorusEuler InnerProductSpace
open NormedSpace (normalize)
open scoped InnerProductSpace

namespace FractalPaper.Strain
noncomputable section

open Handover

/-- The frozen direction of the covector in the frame of the parent. -/
def frozenNormal (o : Axes) (κ t : ℝ) : Vec3 := (radius κ t)⁻¹ • (lockQ κ t • o 1 + o 2)

/-- The second factor of the leading cross term. -/
def crossFactor (o : Axes) (κ t g : ℝ) : Vec3 :=
  (lockQ κ t*(κ*t)/radius κ t^2 - g) • frozenNormal o κ t - (κ*t/radius κ t) • o 1

theorem norm_le_coordinates {o : Axes} (ho : Orthonormal ℝ o) (v : Vec3) :
    ‖v‖ ≤ |⟪o 0,v⟫_ℝ| + |⟪o 1,v⟫_ℝ| + |⟪o 2,v⟫_ℝ| := by
  conv_lhs => rw [← expand_axes ho v]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul,ho.1,mul_one,Fin.sum_univ_three,Real.norm_eq_abs,proj]

/-- Its length is the rate of the frozen problem. -/
theorem crossFactor_norm {o : Axes} (ho : Orthonormal ℝ o) (κ t g : ℝ) :
    ‖crossFactor o κ t g‖ = frozenRate κ t g := by
  have hh := orthonormal_iff_ite.mp ho
  have hr := radius_pos κ t
  have hs := radius_sq κ t
  have h₁ : (0:ℝ) < 1 + lockQ κ t^2 := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq]
  unfold frozenRate turnRate
  congr 1
  have e : ⟪crossFactor o κ t g,crossFactor o κ t g⟫_ℝ =
      ((lockQ κ t*(κ*t)/radius κ t^2 - g)*lockQ κ t - κ*t)^2/radius κ t^2 +
        (lockQ κ t*(κ*t)/radius κ t^2 - g)^2/radius κ t^2 := by
    simp only [crossFactor,frozenNormal,inner_sub_left,inner_sub_right,inner_add_left,
      inner_add_right,real_inner_smul_left,real_inner_smul_right,hh]
    simp
    field_simp
    ring
  rw [e,hs]
  field_simp
  ring

private theorem inverse_error {a b e : ℝ} (ha : 1/2 ≤ a) (hb : 1 ≤ b) (h : |a-b| ≤ e) {q : ℝ}
    (hq : |q| ≤ b) : |q*a⁻¹ - q*b⁻¹| ≤ 2*e := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hb₀ : 0 < b := by linarith only [hb]
  have i : a⁻¹ ≤ 2 := (inv_le_comm₀ ha₀ two_pos).mpr (by linarith only [ha])
  have eq : q*a⁻¹ - q*b⁻¹ = (q/b)*((b-a)*a⁻¹) := by field_simp
  have hq' : |q/b| ≤ 1 := by rwa [abs_div,abs_of_pos hb₀,div_le_one hb₀]
  rw [eq,abs_mul,abs_mul,abs_sub_comm b a,abs_of_pos (inv_pos.mpr ha₀)]
  calc _ ≤ 1*(e*2) := mul_le_mul hq' (mul_le_mul h i (inv_pos.mpr ha₀).le
        ((abs_nonneg _).trans h)) (by positivity) zero_le_one
    _ = _ := by ring

/-- The algebra of the two mixed products. -/
private theorem split_products (e c n m q : Vec3) (R : Op) {M Ω X Z : ℝ} (h α β : ℝ)
    (i₁ : M*⟪c,n⟫_ℝ = Ω*X) (i₂ : M*⟪m,e⟫_ℝ = Ω*Z) :
    (R + M • rankOne ℝ e c) ∘L (h • rankOne ℝ n m) + (h • rankOne ℝ n m) ∘L (R + M • rankOne ℝ e c) -
      (Ω*h) • rankOne ℝ e (α • q - β • c) =
    h • (R ∘L rankOne ℝ n m + rankOne ℝ n m ∘L R + Ω • ((X-α) • rankOne ℝ e m +
      α • rankOne ℝ e (m-q) + (Z+β) • rankOne ℝ n c - β • rankOne ℝ (n-e) c)) := by
  ext1 x
  simp only [add_apply,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,rankOne_apply,map_smul,
    inner_add_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  linear_combination (norm := module) (h*⟪m,x⟫_ℝ*i₁) • e + (h*⟪c,x⟫_ℝ*i₂) • n

variable {s T M l Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3} {z w : ℝ → ℝ}

/-- **Cross terms.** `B` is any matrix close to the older shear of size `M`
along the first two axes, `h` the slope of the younger one. -/
theorem cross_terms (hw : Window s T l M Ω κ b J ε A E a k)
    (d : Daughter s T l M Ω η A E a k u v) (f : IsFrozenAmplitude κ T z w) (hη : z 0 = η)
    (r : ℝ) (hr : r ∈ Icc 0 T) (B : Op) (h : ℝ) :
    let t := physical s Ω r
    let o := axes (a t) (k t)
    let N := h • rankOne ℝ (normalize (u t)) (normalize (v t))
    ‖B ∘L N + N ∘L B - (Ω*h) • rankOne ℝ (o 0) (crossFactor o κ r (w r/z r))‖ ≤
      |h| * (2*‖B - M • rankOne ℝ (o 0) (o 1)‖ + Ω*(4000000000*ε*J^11)) := by
  intro t o N
  let p := coordinatesK s Ω l a k v r
  let y := coordinatesA s Ω l M a k u r
  have ho : Orthonormal ℝ o := hw.parent.orthonormal (physical_mem s hw.speed_pos hr)
  have ac := hw.accurate d
  obtain ⟨hy,hP,hP',hN,_,hNr,_⟩ := ac.gain f hη r hr
  obtain ⟨c₀,c₁,_,_⟩ := ac.cov r hr
  obtain ⟨_,hα,_,hα',hψ'⟩ := direction f hw.positive hw.cap hr hw.length ac.nonneg
    ac.small (ac.amplitude f hη r hr) c₀ (ac.ortho r hr)
  obtain ⟨ba,_⟩ := frozen_direction_bounds f hw.positive hw.cap hr hw.length
  obtain ⟨cu,cv⟩ := frame_coordinates hw.stretch hw.mass_pos ho
    (show p = zeta l o (v t) from rfl) (show y = amp l M o (u t) from rfl) hy
  have hl := hw.stretch
  have hJ := hw.long
  have hδ : 0 ≤ 4*ε := ac.nonneg
  have hP₀ : 0 < polarSize l y := zero_lt_one.trans_le hP
  have hN₀ : 0 < normalSize l p := lt_of_lt_of_le (by norm_num) hN
  have hρ := one_le_radius κ r
  have hρ₀ := radius_pos κ r
  have hκ := hw.positive
  have hd : 0 ≤ κ*r := mul_nonneg hκ.le hr.1
  have hQ : 1 ≤ lockQ κ r := by unfold lockQ; exact le_add_of_nonneg_right (by positivity)
  have hQρ : lockQ κ r ≤ radius κ r := Real.le_sqrt_of_sq_le (by linarith only)
  have hdQ : κ*r ≤ lockQ κ r := by
    unfold lockQ
    nlinarith only [hw.cap,mul_nonneg hκ.le (sq_nonneg (r-1))]
  have pw {i : ℕ} (hi : i ≤ 11) : 4*ε*J^i ≤ 4*ε*J^11 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ hi) hδ
  have δ₁ : 4*ε ≤ 4*ε*J^11 := by simpa using pw (Nat.zero_le 11)
  have sq : 1000*(4*ε)^2*J^4 ≤ 4*ε*J^11 := by
    have h₁ := hw.power (by decide : 4 ≤ 20)
    have := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 16000*ε by linarith only [hδ])
    nlinarith only [this,δ₁,hδ]
  have li : l⁻¹ ≤ 4*ε := ac.inv
  have li₀ : 0 < l⁻¹ := inv_pos.mpr hl
  have iN : (normalSize l p)⁻¹ ≤ 2 :=
    (inv_le_comm₀ hN₀ two_pos).mpr (by linarith only [hN])
  have iP : (polarSize l y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP
  have iN₀ := inv_pos.mpr hN₀
  have iP₀ := inv_pos.mpr hP₀
  have hh := orthonormal_iff_ite.mp ho
  let α := alpha κ r (w r/z r)
  let n := normalize (u t)
  let m := normalize (v t)
  have m0 : ⟪o 0,m⟫_ℝ = (normalSize l p)⁻¹*(p 0/l) := congrFun cv 0
  have m1 : ⟪o 1,m⟫_ℝ = (normalSize l p)⁻¹*p 1 := congrFun cv 1
  have m2 : ⟪o 2,m⟫_ℝ = (normalSize l p)⁻¹*p 2 := congrFun cv 2
  have n0 : ⟪o 0,n⟫_ℝ = (polarSize l y)⁻¹*1 := congrFun cu 0
  have n1 : ⟪o 1,n⟫_ℝ = (polarSize l y)⁻¹*(y 1/y 0/l) := congrFun cu 1
  have n2 : ⟪o 2,n⟫_ℝ = (polarSize l y)⁻¹*(y 2/y 0/l) := congrFun cu 2
  have d₀ : |p 0 + κ*r| ≤ 36*(4*ε)*J^5 := by
    have e := c₀ 0
    change |p 0 - -κ*r| ≤ _ at e
    rwa [neg_mul,sub_neg_eq_add] at e
  have d₁ : |p 1 - lockQ κ r| ≤ 36*(4*ε)*J^5 := c₀ 1
  have d₂ : |p 2 - 1| ≤ 36*(4*ε)*J^5 := c₀ 2
  have part {x q : ℝ} (hx : |x-q| ≤ 36*(4*ε)*J^5) (hq : |q| ≤ radius κ r) :
      |(normalSize l p)⁻¹*x - (radius κ r)⁻¹*q| ≤ 272*(4*ε*J^11) := by
    have e₁ := inverse_error hN hρ hNr hq
    have e₂ : |(normalSize l p)⁻¹*(x-q)| ≤ 2*(36*(4*ε)*J^5) := by
      rw [abs_mul,abs_of_pos iN₀]
      exact mul_le_mul iN hx (abs_nonneg _) zero_le_two
    rw [show (normalSize l p)⁻¹*x - (radius κ r)⁻¹*q = (normalSize l p)⁻¹*(x-q) +
      (q*(normalSize l p)⁻¹ - q*(radius κ r)⁻¹) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e₁,e₂,pw (by decide : 5 ≤ 11)]
  -- the covector
  have hm : ‖m - frozenNormal o κ r‖ ≤ 550*(4*ε*J^11) := by
    refine (norm_le_coordinates ho _).trans ?_
    have f0 : ⟪o 0,frozenNormal o κ r⟫_ℝ = 0 := by
      simp [frozenNormal,inner_add_right,real_inner_smul_right,hh]
    have f1 : ⟪o 1,frozenNormal o κ r⟫_ℝ = (radius κ r)⁻¹*lockQ κ r := by
      simp [frozenNormal,inner_add_right,real_inner_smul_right,hh,ho.1]
    have f2 : ⟪o 2,frozenNormal o κ r⟫_ℝ = (radius κ r)⁻¹*1 := by
      simp [frozenNormal,inner_add_right,real_inner_smul_right,hh,ho.1]
    rw [inner_sub_right,inner_sub_right,inner_sub_right,f0,f1,f2,m0,m1,m2,sub_zero]
    have e₀ : |(normalSize l p)⁻¹*(p 0/l)| ≤ 6*(4*ε*J^11) := by
      rw [abs_mul,abs_of_pos iN₀,div_eq_mul_inv,abs_mul,abs_of_pos li₀]
      have := mul_le_mul iN (mul_le_mul (c₁ 0) li li₀.le (by positivity)) (by positivity) zero_le_two
      linarith only [this,pw (by decide : 2 ≤ 11)]
    have e₁ := part d₁ (by rwa [abs_of_nonneg (zero_le_one.trans hQ)])
    have e₂ := part d₂ (by rwa [abs_one])
    linarith only [e₀,e₁,e₂]
  -- the amplitude
  have hn : ‖n - o 0‖ ≤ 34*(4*ε*J^11) := by
    refine (norm_le_coordinates ho _).trans ?_
    rw [inner_sub_right,inner_sub_right,inner_sub_right,n0,n1,n2]
    simp only [hh]
    simp only [ite_true,Fin.isValue,one_ne_zero,ite_false,Fin.reduceEq,sub_zero,mul_one]
    have e₀ : |(polarSize l y)⁻¹ - 1| ≤ 4*ε*J^11 := by
      have eq : (polarSize l y)⁻¹ - 1 = (polarSize l y)⁻¹*(1 - polarSize l y) := by field_simp
      rw [eq,abs_mul,abs_of_pos iP₀,abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) iP).trans (hP'.trans sq)
    have side {x c : ℝ} (hx : |x| ≤ c) : |(polarSize l y)⁻¹*(x/l)| ≤ c*(4*ε) := by
      rw [abs_mul,abs_of_pos iP₀,div_eq_mul_inv,abs_mul,abs_of_pos li₀]
      exact (mul_le_of_le_one_left (by positivity) iP).trans
        (mul_le_mul hx li li₀.le ((abs_nonneg _).trans hx))
    have e₁ := side hα'
    have e₂ := side hψ'
    linarith only [e₀,e₁,e₂,δ₁,pw (by decide : 2 ≤ 11)]
  have hx : |(polarSize l y)⁻¹*(y 1/y 0) - α| ≤ 800000001*(4*ε*J^11) := by
    have e₁ : |(polarSize l y)⁻¹*(y 1/y 0 - α)| ≤ 800000000*(4*ε)*J^11 := by
      rw [abs_mul,abs_of_pos iP₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) iP).trans hα
    have e₂ : |α*((polarSize l y)⁻¹*(1 - polarSize l y))| ≤ 4*ε*J^11 := by
      rw [abs_mul,abs_mul,abs_of_pos iP₀,abs_sub_comm 1]
      exact (mul_le_of_le_one_left (by positivity) ba).trans
        ((mul_le_of_le_one_left (abs_nonneg _) iP).trans (hP'.trans sq))
    rw [show (polarSize l y)⁻¹*(y 1/y 0) - α = (polarSize l y)⁻¹*(y 1/y 0 - α) +
      α*((polarSize l y)⁻¹*(1 - polarSize l y)) by field_simp; ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e₁,e₂]
  have hz : |(normalSize l p)⁻¹*p 0 + κ*r/radius κ r| ≤ 272*(4*ε*J^11) := by
    have e := part (x := p 0) (q := -(κ*r)) (by rwa [sub_neg_eq_add])
      (by rw [abs_neg,abs_of_nonneg hd]; exact hdQ.trans hQρ)
    rwa [mul_neg,sub_neg_eq_add,
      show (radius κ r)⁻¹*(κ*r) = κ*r/radius κ r from (div_eq_inv_mul _ _).symm] at e
  have hdρ : |κ*r/radius κ r| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_one hρ₀]
    exact hdQ.trans hQρ
  have nu : ‖u t‖ ≠ 0 := by
    rw [(physical_norms hl hw.mass_pos ho (show p = zeta l o (v t) from rfl)
      (show y = amp l M o (u t) from rfl) hy).2]
    have := hw.mass_pos
    positivity
  have nv : ‖v t‖ ≠ 0 := by
    rw [(physical_norms hl hw.mass_pos ho (show p = zeta l o (v t) from rfl)
      (show y = amp l M o (u t) from rfl) hy).1]
    exact hN₀.ne'
  have n₁ : ‖n‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.mpr (norm_ne_zero_iff.mp nu)
  have m₁ : ‖m‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.mpr (norm_ne_zero_iff.mp nv)
  let R := B - M • rankOne ℝ (o 0) (o 1)
  have hΩ := hw.speed_pos
  have split : B ∘L N + N ∘L B - (Ω*h) • rankOne ℝ (o 0) (crossFactor o κ r (w r/z r)) =
      h • (R ∘L rankOne ℝ n m + rankOne ℝ n m ∘L R + Ω • (
        ((polarSize l y)⁻¹*(y 1/y 0) - α) • rankOne ℝ (o 0) m +
        α • rankOne ℝ (o 0) (m - frozenNormal o κ r) +
        ((normalSize l p)⁻¹*p 0 + κ*r/radius κ r) • rankOne ℝ n (o 1) -
        (κ*r/radius κ r) • rankOne ℝ (n - o 0) (o 1))) := by
    have i₁ : M*⟪o 1,n⟫_ℝ = Ω*((polarSize l y)⁻¹*(y 1/y 0)) := by
      rw [n1,hw.mass]; field_simp
    have i₂ : M*⟪m,o 0⟫_ℝ = Ω*((normalSize l p)⁻¹*p 0) := by
      rw [real_inner_comm,m0,hw.mass]; field_simp
    have ea : lockQ κ r*(κ*r)/radius κ r^2 - w r/z r = α := by
      rw [radius_sq]; rfl
    have hB : B = R + M • rankOne ℝ (o 0) (o 1) := (sub_add_cancel _ _).symm
    unfold crossFactor
    rw [ea]
    nth_rw 1 2 [hB]
    exact split_products (o 0) (o 1) n m _ R h α _ i₁ i₂
  have o₀ : ‖o 0‖ = 1 := ho.1 0
  have o₁ : ‖o 1‖ = 1 := ho.1 1
  have e₁ : ‖R ∘L rankOne ℝ n m + rankOne ℝ n m ∘L R‖ ≤ 2*‖R‖ := by
    have one : ‖rankOne ℝ n m‖ = 1 := by rw [norm_rankOne,n₁,m₁,mul_one]
    refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)).trans_eq ?_)
    rw [one]; ring
  have e₂ : ‖((polarSize l y)⁻¹*(y 1/y 0) - α) • rankOne ℝ (o 0) m +
        α • rankOne ℝ (o 0) (m - frozenNormal o κ r) +
        ((normalSize l p)⁻¹*p 0 + κ*r/radius κ r) • rankOne ℝ n (o 1) -
        (κ*r/radius κ r) • rankOne ℝ (n - o 0) (o 1)‖ ≤ 4000000000*ε*J^11 := by
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
    simp only [norm_smul,norm_rankOne,Real.norm_eq_abs,o₀,o₁,n₁,m₁,mul_one,one_mul]
    have t₁ := (mul_le_of_le_one_left (norm_nonneg _) ba).trans hm
    have t₂ := (mul_le_of_le_one_left (norm_nonneg _) hdρ).trans hn
    linarith only [t₁,t₂,hx,hz,hδ.trans δ₁]
  rw [split,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e₁ ?_)) (abs_nonneg h)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hΩ]
  exact mul_le_mul_of_nonneg_left e₂ hΩ.le

end
end FractalPaper.Strain
