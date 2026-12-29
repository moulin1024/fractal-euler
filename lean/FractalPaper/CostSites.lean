import FractalPaper.CostPressure
import FractalPaper.CostLattice

/-!
# Self-pressures of packets on a planar square lattice, frozen model (i)

The sites are indexed by a finite subset of `ℤ²` and lie in a common isometric chart: the torus
distance between two of them is `a` times the Euclidean distance of the indices. If the spacing `a`
is at least `2 ρ`, the pressure Hessians of the other packets add up at one centre to at most
`C' ρ³ A² a⁻⁵ C₂`, with the constant `C'` of the pressure tail and the lattice constant `C₂`.
-/

open TorusEuler

namespace FractalPaper.Cost

/-- The Euclidean length of a planar lattice vector. -/
noncomputable def planar (m : ℤ × ℤ) : ℝ := √((m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2)

/-- `Y` places the sites `m ∈ S` at mutual torus distances `a |m - n|`. -/
def IsPlanarLattice (S : Finset (ℤ × ℤ)) (a : ℝ) (Y : ℤ × ℤ → Vec3) : Prop :=
  ∀ m ∈ S, ∀ n ∈ S, torusDist (Y m) (Y n) = a * planar (m - n)

theorem planar_neg (m : ℤ × ℤ) : planar (-m) = planar m := by simp [planar]

theorem one_le_planar {m : ℤ × ℤ} (hm : m ≠ 0) : 1 ≤ planar m := by
  refine Real.one_le_sqrt.mpr ?_
  have h : 0 < m.1 ^ 2 + m.2 ^ 2 := by
    by_contra hn
    have h1 := sq_nonneg m.1
    have h2 := sq_nonneg m.2
    exact hm (Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp (by linarith))
      (pow_eq_zero_iff two_ne_zero |>.mp (by linarith)))
  exact_mod_cast h

theorem site_eq (m : ℤ × ℤ) : site m = (planar m ^ 5)⁻¹ := by
  rw [site, planar, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- The majorant summed over all sites at distance `a |m|`, `m ≠ 0`. The term `m = 0` is zero. -/
theorem majorant_sum (C' ρ A a : ℝ) :
    ∑' m : ℤ × ℤ, C' * ρ ^ 3 * A ^ 2 * ((a * planar m) ^ 5)⁻¹ =
      C' * ρ ^ 3 * A ^ 2 * (a ^ 5)⁻¹ * latticeConstant := by
  rw [latticeConstant, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [site_eq, mul_pow, mul_inv]
  ring

/-- **Frozen model (i), many packets.** The Hessians at one centre of the self-pressures of all other
packets sum to at most `C' ρ³ A² a⁻⁵ C₂`. -/
theorem planar_pressure_sum {C' : ℝ} (hC : 0 ≤ C') (tail : PressureTail C') :
    ∀ (S : Finset (ℤ × ℤ)) (a ρ A : ℝ) (Y : ℤ × ℤ → Vec3) (w : ℤ × ℤ → Vec3 → Vec3)
      (P : ℤ × ℤ → Vec3 → ℝ), IsPlanarLattice S a Y → 0 < ρ → 2 * ρ ≤ a →
      (∀ m ∈ S, IsPacket (w m) (P m) (Y m) ρ A) → ∀ n ∈ S,
        ∑ m ∈ S.erase n, ‖fderiv ℝ (fderiv ℝ (P m)) (Y n)‖ ≤
          C' * ρ ^ 3 * A ^ 2 * (a ^ 5)⁻¹ * latticeConstant := by
  intro S a ρ A Y w P hY hρ ha hw n hn
  have ha0 : 0 < a := by linarith
  have hK : 0 ≤ C' * ρ ^ 3 * A ^ 2 * (a ^ 5)⁻¹ := by positivity
  have hterm (m) (hm : m ∈ S.erase n) : ‖fderiv ℝ (fderiv ℝ (P m)) (Y n)‖ ≤
      C' * ρ ^ 3 * A ^ 2 * (a ^ 5)⁻¹ * site (n - m) := by
    obtain ⟨hne, hmS⟩ := Finset.mem_erase.mp hm
    have hd := hY n hn m hmS
    have h1 := one_le_planar (sub_ne_zero.mpr hne.symm)
    refine (tail (w m) (P m) (Y m) ρ A (hw m hmS) (Y n) ?_).trans_eq ?_
    · rw [hd]
      nlinarith
    · rw [hd, site_eq, mul_pow, mul_inv]
      ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK
  have hinj : Set.InjOn (fun m => n - m) (S.erase n) := fun _ _ _ _ h => sub_right_injective h
  rw [← Finset.sum_image (f := site) hinj]
  exact summable_site.sum_le_tsum _ fun m _ => site_nonneg m

/-- In a region of diameter at most one half the torus distance is the Euclidean one. -/
theorem torusDist_eq {x y : Vec3} (h : ‖x - y‖ ≤ 1 / 2) : torusDist x y = ‖x - y‖ := by
  have h0 : latticeVector 0 = 0 := PiLp.ext fun i => Int.cast_zero
  refine le_antisymm (by simpa [h0] using torusDist_le x y 0) ?_
  obtain ⟨n, hn⟩ := exists_torusDist x y
  rw [hn]
  have hcoord (i : Fin 3) : |x i - y i| ≤ |x i + n i - y i| := by
    have h1 : |x i - y i| ≤ 1 / 2 := (PiLp.norm_apply_le (x - y) i).trans h
    rcases eq_or_ne (n i) 0 with h0 | h0
    · simp [h0]
    · have h2 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h3 := abs_sub_abs_le_abs_sub (n i : ℝ) (-(x i - y i))
      rw [abs_neg, sub_neg_eq_add, show (n i : ℝ) + (x i - y i) = x i + n i - y i by ring] at h3
      linarith
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2

/-- A plane square grid of diameter at most one half is a lattice in the above sense. -/
theorem isPlanarLattice_grid (S : Finset (ℤ × ℤ)) {a : ℝ} (ha : 0 ≤ a) (y e₁ e₂ : Vec3)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : inner ℝ e₁ e₂ = 0)
    (hS : ∀ m ∈ S, ∀ n ∈ S, a * planar (m - n) ≤ 1 / 2) :
    IsPlanarLattice S a fun m => y + (a * m.1) • e₁ + (a * m.2) • e₂ := by
  intro m hm n hn
  have e : ‖y + (a * m.1) • e₁ + (a * m.2) • e₂ - (y + (a * n.1) • e₁ + (a * n.2) • e₂)‖ =
      a * planar (m - n) := by
    have hv : y + (a * m.1) • e₁ + (a * m.2) • e₂ - (y + (a * n.1) • e₁ + (a * n.2) • e₂) =
        (a * (m.1 - n.1)) • e₁ + (a * (m.2 - n.2)) • e₂ := by module
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha (Real.sqrt_nonneg _))).mp ?_
    rw [hv, norm_add_sq_real, norm_smul, norm_smul, h₁, h₂, inner_smul_left, inner_smul_right, h₁₂,
      mul_pow a, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero, Prod.fst_sub, Prod.snd_sub,
      Int.cast_sub]
    ring
  rw [← e]
  exact torusDist_eq (e.trans_le (hS m hm n hn))

end FractalPaper.Cost
