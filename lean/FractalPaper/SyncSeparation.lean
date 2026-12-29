import FractalPaper.TransferEuler
import TorusEuler.PeriodicLift

/-! Initial separation in the physical torus and a nonempty choice of
the next generation. The same label can be retained as a child at the
center of its own peak, with the integer fixed to zero. -/

open Set Filter TorusEuler
open scoped Real InnerProductSpace

namespace FractalPaper.Handover
noncomputable section
open Control Control.Seed

theorem lattice_gap {x : Vec3} (hx : ∀ n, x + (2*π) • latticeVector n ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ n, r ≤ ‖x + (2*π) • latticeVector n‖ := by
  let f (y : Vec3) := (2*π)⁻¹ • (y-x)
  have hc : Continuous f := by unfold f; fun_prop
  have hp : (2:ℝ)*π ≠ 0 := by positivity
  have h₀ : (0 : Vec3) ∈ f ⁻¹' (range latticeVector)ᶜ := by
    rintro ⟨n,hn⟩
    apply hx n
    rw [hn]
    dsimp only [f]
    rw [smul_inv_smul₀ hp]
    abel
  obtain ⟨r,hr,hball⟩ :=
    Metric.isOpen_iff.mp (isClosed_range_latticeVector.isOpen_compl.preimage hc) 0 h₀
  refine ⟨r,hr,fun n => le_of_not_gt fun h => ?_⟩
  have hmem := hball (show x+(2*π) • latticeVector n ∈ Metric.ball (0 : Vec3) r by
    rwa [Metric.mem_ball,dist_zero_right])
  apply hmem
  exact ⟨n,by simp only [f,add_sub_cancel_left,inv_smul_smul₀ hp]⟩

variable {ι : Type*} {z : ι → Vec3}

/-- Finiteness is needed only for the pairs of roots. All lattice
translates of a given pair share a single positive gap. -/
theorem root_separation [Fintype ι]
    (hz : ∀ i j, i ≠ j → ∀ n, z i-z j+(2*π) • latticeVector n ≠ 0) (p₀ : ℕ) :
    ∀ᶠ Qi : ℝ in atTop, ∀ i j, i ≠ j → ∀ n,
      12*(Real.exp Qi*((Parameters.M (Real.log (p₀*Qi)) 0)^10)^32)⁻¹ ≤
        ‖z i - z j + (2*π) • latticeVector n‖ := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  obtain ⟨r,hr,hgap⟩ := lattice_gap (hz i j hij)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (12/r)] with Qi hQ hQr
  have hlog : 0 ≤ Real.log (p₀*Qi) := by
    by_cases h : p₀ = 0
    · simp [h]
    · have hp : (1:ℝ) ≤ p₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hp hQ)
  have hm : 1 ≤ Parameters.M (Real.log (p₀*Qi)) 0 :=
    Real.one_le_exp (by unfold Parameters.sigma; positivity)
  have hq : 12/r ≤ Real.exp Qi := hQr.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  intro _ n
  refine le_trans ?_ (hgap n)
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have he := le_mul_of_one_le_right (Real.exp_pos Qi).le (one_le_pow₀ (one_le_pow₀ hm
    (n := 10)) (n := 32))
  exact (div_le_iff₀ hr).mp (hq.trans he) |>.trans_eq (mul_comm _ _)

variable {L Λ M M' T s h : ℝ} {d r : ℕ} {ψ : Vec3 → ℝ} {σ : StepTail.Symbol ψ}
    {G : Gate σ} {U : Velocity} {X : ℝ → Velocity} {κ a : ι → ℝ → Vec3}

theorem radius_step (q : Schedule G L Λ M h d r) (hm : M' = M^400) :
    (Λ*(M'^10)^32)⁻¹ ≤ (L*(M^10)^32)⁻¹ := by
  have hl := q.scale.pos
  have hn := q.one
  have hL : L ≤ Λ := by
    rw [q.scale.freq]
    exact le_self_pow₀ q.scale.one_le (by have := q.degree; omega)
  have hM : M ≤ M' := hm.symm ▸ le_self_pow₀ hn (by decide : (400:ℕ) ≠ 0)
  have hΛ := hl.trans_le hL
  apply inv_anti₀ (by positivity)
  gcongr

theorem center_children (q : Schedule G L Λ M h d r) (hm : M' = M^400)
    (w : Packets L M T s U X z κ a) :
    (∀ i j, i ≠ j → ∀ n,
      12*(Λ*(M'^10)^32)⁻¹ ≤ ‖z i - z j + (2*π) • latticeVector n‖) ∧
    (∀ i, ‖z i - z i‖ < (L*(M^10)^32)⁻¹ / 4) ∧
    (∀ i, ∃ n : ℤ,
      |⟪pull X z s κ i,z i-z i⟫_ℝ/h - 2*π*n| ≤ (M⁻¹)^110/2) := by
  have hl := q.scale.pos
  have hn := q.one
  refine ⟨fun i j hij n =>
    (mul_le_mul_of_nonneg_left (radius_step q hm) (by norm_num : (0:ℝ) ≤ 12)).trans
      (w.sep i j hij n),?_,?_⟩
  · intro i
    rw [sub_self,norm_zero]
    positivity
  · intro i
    refine ⟨0,?_⟩
    simp only [sub_self,inner_zero_right,zero_div,Int.cast_zero,mul_zero,abs_zero]
    positivity

end
end FractalPaper.Handover
