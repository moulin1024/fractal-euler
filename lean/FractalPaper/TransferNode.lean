import FractalPaper.TransferTheorem

/-! Return to the unscaled physical slab, and recover the wave
conditions at one label before packaging a family of labels. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

variable {s T l M Ω κ b J ε η : ℝ} {A E : ℝ → Op} {a k u v : ℝ → Vec3}

variable {D S R r τ V : ℝ} {Y : ℝ → Op}

structure Node (s r S R : ℝ) (Y : ℝ → Op) (u v : ℝ → Vec3) : Prop where
  pair : Pair (Icc s S) Y u v
  initial : ‖v s‖ ≤ 2
  terminal : ‖u r‖*‖v r‖ = R
  product : ∀ t ∈ Icc s S, ‖u t‖*‖v t‖ ≤ 2*R
  size : ∀ t ∈ Icc s S, ‖u t‖ ≤ 4*R
  lower : ∀ t ∈ Icc s S, (R^10)⁻¹ ≤ ‖v t‖
  upper : ∀ t ∈ Icc s S, ‖v t‖ ≤ R^10
  ratio : ∀ t ∈ Icc s S, ∀ t' ∈ Icc s t, ‖u t'‖ / ‖u t‖ ≤ R^10
  sign : ∀ t ∈ Icc s S, (R^10)⁻¹ ≤ entries (axes (u t) (v t)) (Y t) 1 0

def elapsed (s Ω t : ℝ) := (t-s)*Ω

theorem physical_elapsed (hΩ : 0 < Ω) (s t : ℝ) : physical s Ω (elapsed s Ω t) = t := by
  rw [physical,elapsed,mul_div_cancel_right₀ _ hΩ.ne']
  ring

theorem elapsed_mem (hΩ : 0 < Ω) {t : ℝ} (ht : t ∈ Icc s (physical s Ω V)) :
    elapsed s Ω t ∈ Icc 0 V :=
  ⟨mul_nonneg (sub_nonneg.mpr ht.1) hΩ.le,
    (le_div_iff₀ hΩ).mp (by unfold physical at ht; linarith only [ht.2])⟩

theorem Window.node
    (h : Window s (D/κ+1) l M Ω κ b (2+D/κ) ε A E a k)
    (d : Daughter s (D/κ+1) l M Ω η A E a k u v)
    (c : Couplings s Ω D κ b (drive A a k E) u v)
    (g : Growth s Ω (D/κ+1) (D/κ) (2+D/κ) κ R u v)
    (scale : 30*(2+D/κ)^2 ≤ R^10)
    (endtime : physical s Ω (D/κ) = r)
    (stop : S ≤ physical s Ω (D/κ+1/10)) :
    Node s r S R (drive A a k E) u v := by
  have sub : Icc s S ⊆ slab s Ω (D/κ+1) :=
    Icc_subset_Icc_right (stop.trans (add_le_add_right
      (div_le_div_of_nonneg_right (by linarith : D/κ+1/10 ≤ D/κ+1) h.speed_pos.le) s))
  have hi (t : ℝ) (ht : t ∈ Icc s S) := elapsed_mem h.speed_pos (sub ht)
  have he (t : ℝ) (ht : t ∈ Icc s S) :
      ‖u t‖*‖v t‖ ≤ 2*R ∧ ‖u t‖ ≤ 4*R := by
    have hh := elapsed_mem h.speed_pos (Icc_subset_Icc_right stop ht)
    have ht' := hi t ht
    simpa only [physical_elapsed h.speed_pos] using
      g.extension _ ⟨ht'.1,le_min ht'.2 hh.2⟩
  have hv (t : ℝ) (ht : t ∈ Icc s S) :
      1/2 ≤ ‖v t‖ ∧ ‖v t‖ ≤ 10*(2+D/κ)^2 := by
    simpa only [physical_elapsed h.speed_pos] using g.covector _ (hi t ht)
  have small : (R^10)⁻¹ ≤ 1/24 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [scale,one_le_pow₀ h.long (n := 2)])
  refine ⟨d.pair.mono sub,?_,endtime ▸ g.terminal,fun t ht => (he t ht).1,
    fun t ht => (he t ht).2,fun t ht => small.trans ((by norm_num : (1:ℝ)/24 ≤ 1/2).trans
      (hv t ht).1),?_,?_,?_⟩
  · have ho := h.parent.orthonormal h.start
    rw [d.covector,initialK]
    exact (norm_add_le _ _).trans (by rw [ho.1,ho.1]; norm_num)
  · intro t ht
    exact (hv t ht).2.trans ((mul_le_mul_of_nonneg_right (by norm_num : (10:ℝ) ≤ 30)
      (sq_nonneg _)).trans scale)
  · intro t ht t' ht'
    have hsub : elapsed s Ω t' ∈ Icc 0 (elapsed s Ω t) :=
      ⟨mul_nonneg (sub_nonneg.mpr ht'.1) h.speed_pos.le,
        mul_le_mul_of_nonneg_right (sub_le_sub_right ht'.2 _) h.speed_pos.le⟩
    simpa only [physical_elapsed h.speed_pos] using (g.ratio _ (hi t ht) _ hsub).trans scale
  · intro t ht
    simpa only [coupling,physical_elapsed h.speed_pos] using small.trans (c.positive _ (hi t ht))

theorem Growth.early (g : Growth s Ω T r J κ R u v) (hΩ : 0 < Ω)
    (he : τ ≤ physical s Ω 2) (t : ℝ) (ht : t ∈ Icc s τ) :
    ‖u t‖ ≤ 100*R*Real.exp (-Parameters.c₁/Real.sqrt κ) := by
  simpa only [physical_elapsed hΩ,Parameters.c₁] using
    g.entrance _ (elapsed_mem hΩ (Icc_subset_Icc_right he ht))

open Control Control.Seed
variable {ι : Type*} {z : ι → Vec3} {U : Velocity} {X : ℝ → Velocity}
    {α ν : ι → ℝ → Vec3} {L : ℝ}

theorem packets_of_nodes (h₀ : 0 ≤ s) (hS : s < S)
    (sep : ∀ i j, i ≠ j → ∀ n, 12*(L*(R^10)^32)⁻¹ ≤
      ‖z i - z j + (2*π) • latticeVector n‖)
    (h : ∀ j, Node s r S R (particleMatrix U X (z j)) (α j) (ν j)) :
    Packets L R S s U X z ν α ∧ (∀ j, ‖ν j s‖ ≤ 2) ∧ (∀ j, ‖α j r‖*‖ν j r‖ = R) := by
  refine ⟨⟨h₀,hS,sep,?_,fun j => (h j).size,?_⟩,
    fun j => (h j).initial,fun j => (h j).terminal⟩
  · exact ⟨fun j => (h j).pair.covector,fun j => (h j).pair.wave,
      fun j => (h j).pair.ortho,fun j => (h j).lower,fun j => (h j).upper,
      fun j => (h j).pair.apos,fun j => (h j).ratio⟩
  · exact ⟨fun j => (h j).product,fun j => (h j).sign⟩

end
end FractalPaper.Handover
