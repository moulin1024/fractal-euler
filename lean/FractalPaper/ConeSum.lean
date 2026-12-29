import FractalPaper.ConeLimit

/-! Sum the positive packet contributions with their actual weights. Only
finitely many weights are nonzero at a time before the blowup, so the sum
passes to the limit. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
open NormedSpace (normalize)
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern} {j : ℕ}
local notation "q₀" => Real.log (p₀*u)
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀

open InnerProductSpace

def projector (v : Vec3 × Vec3) : Op := rankOne ℝ v.1 v.2

theorem projector_dist {e v : Vec3 × Vec3} (he : orthogonalPair e)
    (hv : orthogonalPair v) :
    ‖projector v - projector e‖ ≤ 2 * dist v e := by
  have eq : projector v - projector e =
      rankOne ℝ (v.1-e.1) v.2 + rankOne ℝ e.1 (v.2-e.2) := by
    simp only [projector,map_sub,_root_.sub_apply,sub_add_sub_cancel]
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_rankOne,norm_rankOne,hv.2.1,he.1,mul_one,one_mul,two_mul,Prod.dist_eq,
    dist_eq_norm,dist_eq_norm]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- The gradient G is close to the shear of strength B in the direction e,
with a relative budget and an additive budget. -/
def ConeBound (e : Vec3 × Vec3) (B ε d : ℝ) (G : Op) : Prop :=
  0 ≤ B ∧ ‖G - B • projector e‖ ≤ ε*B + d

namespace ConeBound
variable {e v : Vec3 × Vec3} {B ε d m : ℝ} {G F : Op}

theorem weight (he : orthogonalPair e) (hv : orthogonalPair v)
    (tilt : 2 * dist v e ≤ ε) (hm : 0 ≤ m)
    (err : ‖G - m • projector v‖ ≤ d) : ConeBound e m ε d G := by
  refine ⟨hm,(norm_sub_le_norm_sub_add_norm_sub _ (m • projector v) _).trans ?_⟩
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hm,add_comm (ε*m),mul_comm ε]
  exact add_le_add err (mul_le_mul_of_nonneg_left ((projector_dist he hv).trans tilt) hm)

theorem mono {d' : ℝ} (h : ConeBound e B ε d G) (hi : d ≤ d') : ConeBound e B ε d' G :=
  ⟨h.1,h.2.trans (add_le_add_right hi _)⟩

theorem next {d' : ℝ} (h : ConeBound e B ε d G) (inc : ConeBound e m ε d' (F-G)) :
    ConeBound e (B+m) ε (d+d') F := by
  refine ⟨add_nonneg h.1 inc.1,?_⟩
  rw [show F - (B+m) • projector e = G - B • projector e + ((F-G) - m • projector e) by
    rw [add_smul]; abel]
  exact (norm_add_le _ _).trans ((add_le_add h.2 inc.2).trans_eq (by ring))

end ConeBound

/-- The sum of the tail errors is bounded by the budget at its first level. -/
theorem cone_sum {G : ℕ → Op} {e : Vec3 × Vec3} {B ε d q : ℝ} {m : ℕ → ℝ} (hq : 1000000 ≤ q)
    (base : ConeBound e B ε d (G j))
    (step : ∀ n ≥ j, ConeBound e (m n) ε (3*turn q (n+1)) (G (n+1) - G n))
    (n : ℕ) (hn : j ≤ n) :
    ConeBound e (B + ∑ k ∈ Finset.Ico j n, m k) ε (d + 3*turn q j) (G n) := by
  suffices hh : ConeBound e (B + ∑ k ∈ Finset.Ico j n, m k) ε
      (d + 3*turn q j - 3*turn q n) (G n) by
    exact hh.mono (sub_le_self _ (by have := turn_pos q n; positivity))
  induction n,hn using Nat.le_induction with
  | base => simpa using base
  | succ n le ih =>
    rw [Finset.sum_Ico_succ_top le,← add_assoc]
    refine (ih.next (step n le)).mono ?_
    linarith only [turn_half hq n]

/-- The full sum of the weights belongs to the limiting gradient. -/
theorem cone_close {G : ℕ → Op} {e : Vec3 × Vec3} {B ε d : ℝ} {m : ℕ → ℝ} {F : Op}
    (conv : Tendsto G atTop (𝓝 F)) (rest : ∀ᶠ n in atTop, m n = 0)
    (approx : ∀ n ≥ j, ConeBound e (B + ∑ k ∈ Finset.Ico j n, m k) ε d (G n)) :
    ConeBound e (B + ∑' n, m (j+n)) ε d F := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp rest
  have total (n : ℕ) (hn : j + N ≤ n) : ∑ k ∈ Finset.Ico j n, m k = ∑' n, m (j+n) := by
    rw [Finset.sum_Ico_eq_sum_range,tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range,not_lt] at hk
    exact hN _ (by omega)
  have late : ∀ᶠ n in atTop, ConeBound e (B + ∑' n, m (j+n)) ε d (G n) := by
    filter_upwards [eventually_ge_atTop (j+N)] with n hn
    rw [← total n hn]
    exact approx n (by omega)
  obtain ⟨n,hn⟩ := late.exists
  exact ⟨hn.1,le_of_tendsto (conv.sub_const _).norm (late.mono fun _ h => h.2)⟩

end
end FractalPaper.Bands
