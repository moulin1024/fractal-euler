import FractalPaper.SyncDriver
import FractalPaper.TransferNode
import FractalPaper.TransferExist

/-! Initial nodes on a short physical interval. The root is normalized
at launch, so its estimates require no preceding transfer. -/
open Set TorusEuler
open scoped InnerProductSpace

namespace FractalPaper.Handover
noncomputable section

variable {s T m M : ℝ} {a k : ℝ → Vec3} {A : ℝ → Op}

theorem root_node (h : Pair (Icc s T) A a k) (ctrl : Controlled s T m A)
    (ha : ‖a s‖ = M) (hk : ‖k s‖ = 1)
    (h₁ : entries (axes (a s) (k s)) (A s) 1 0 = 1)
    (hM : 100 ≤ M) (hm : 100 ≤ m) (hs : 1000*m^2*(T-s) ≤ 1) (le : s ≤ T) :
    Node s s T M A a k := by
  obtain ⟨room,drift⟩ := short_room hm hs le
  have large : 100 ≤ M^10 :=
    hM.trans (le_self_pow₀ (by linarith only [hM]) (by decide : (10:ℕ) ≠ 0))
  have small : (M^10)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [large])
  have cov (t : ℝ) (ht : t ∈ Icc s T) : 1/2 ≤ ‖k t‖ ∧ ‖k t‖ ≤ 2 := by
    have e := h.covector_drift ctrl.1 (by linarith only [room]) ht
    rw [hk,mul_one,abs_le] at e
    constructor <;> linarith only [e,room]
  have prod (t : ℝ) (ht : t ∈ Icc s T) :
      M/2 ≤ ‖a t‖*‖k t‖ ∧ ‖a t‖*‖k t‖ ≤ 2*M := by
    have e := h.strength_drift ctrl.1 (by linarith only [room]) ht
    rw [ha,hk,mul_one,abs_le] at e
    have u := mul_le_mul_of_nonneg_right room (by linarith only [hM] : 0 ≤ M)
    constructor <;> linarith only [e,u,hM]
  have amp (t : ℝ) (ht : t ∈ Icc s T) : M/4 ≤ ‖a t‖ ∧ ‖a t‖ ≤ 4*M := by
    obtain ⟨p,q⟩ := prod t ht
    obtain ⟨u,v⟩ := cov t ht
    exact ⟨by linarith only [p,mul_le_mul_of_nonneg_left v (norm_nonneg (a t))],
      by linarith only [q,mul_le_mul_of_nonneg_left u (norm_nonneg (a t))]⟩
  refine ⟨h,by rw [hk]; norm_num,by rw [hk,mul_one,ha],
    fun t ht => (prod t ht).2,fun t ht => (amp t ht).2,
    fun t ht => small.trans (cov t ht).1,
    fun t ht => (cov t ht).2.trans (by linarith only [large]),?_,?_⟩
  · intro t ht r hr
    rw [div_le_iff₀ (h.apos t ht)]
    have hi := (amp r (Icc_subset_Icc_right ht.2 hr)).2
    linarith only [hi,(amp t ht).1,mul_le_mul_of_nonneg_right large (norm_nonneg (a t)),hM]
  · intro t ht
    have e := (h.entry_drift ctrl.1 ctrl.2 ht 1 0).trans drift
    rw [h₁,abs_le] at e
    linarith only [e,small]

theorem exists_root_node {u v : Vec3} (ctrl : Controlled s T m A)
    (ha : ‖u‖ = M) (hk : ‖v‖ = 1) (orth : ⟪v,u⟫_ℝ = 0)
    (h₁ : entries (axes u v) (A s) 1 0 = 1)
    (hM : 100 ≤ M) (hm : 100 ≤ m) (hs : 1000*m^2*(T-s) ≤ 1) (le : s ≤ T) :
    ∃ a k, Node s s T M A a k ∧ a s = u ∧ k s = v := by
  have hc : ContinuousOn A (Icc s T) := by
    intro t ht
    obtain ⟨_,hd,_⟩ := ctrl.2 t ht
    exact hd.continuousWithinAt
  have hu : u ≠ 0 := norm_pos_iff.mp (by linarith only [ha,hM])
  have hv : v ≠ 0 := norm_pos_iff.mp (by linarith only [hk])
  obtain ⟨a,k,h,au,kv⟩ := exists_pair le hc hu hv orth
  exact ⟨a,k,root_node h ctrl (by rwa [au]) (by rwa [kv]) (by rwa [au,kv])
    hM hm hs le,au,kv⟩

end
end FractalPaper.Handover
