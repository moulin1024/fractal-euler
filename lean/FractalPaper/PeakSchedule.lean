import FractalPaper.PeakLock
import FractalPaper.StepSlack

/-! A common choice of the initial frequency for all steps and all
peak estimates. Specializing the two steps to the actual clock keeps
the same physical start and the same cutoff deadline. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T
open Branch.Polarization Transverse
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity}
open Branch.Series.Scheme StepTail
variable {ψ : Vec3 → ℝ} {Λ Q b B : ℝ} {P : Pressure} {d r : ℕ}
variable {σ : Symbol ψ} {G : Gate σ} {ε : ℝ}

variable {p₀ : ℕ} {Qi : ℝ} {W : ℕ → ℝ}

structure Ready (G : Gate σ) (p₀ : ℕ) (Qi : ℝ) (W : ℕ → ℝ) : Prop
    extends Tower G p₀ Qi W where
  cost : peakCost ≤ Real.log (p₀ * Qi)

/-- A larger common threshold is permitted, including for the tree. -/
theorem Gate.eventually_ready (g : Gate σ) (hp : 400^3 ≤ p₀)
    (hm : Monotone W) (hw : g.W ≤ W) :
    ∀ᶠ u : ℝ in atTop, Ready g p₀ u W := by
  have hp₁ : (0:ℝ) < p₀ := by exact_mod_cast (show 0 < p₀ by omega)
  have ht : Tendsto (fun u : ℝ => Real.log (p₀ * u)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hp₁)
  filter_upwards [g.eventually_tower_of_le hp hm hw,ht.eventually (eventually_ge_atTop peakCost)]
    with u h₁ h₂ using ⟨h₁,h₂⟩

/-- The time from which the packets of generation j have their full size. -/
def fullTime (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => Parameters.s q j + (Parameters.Ω q j)⁻¹

theorem fullTime_le {q : ℝ} (hq : 1000000 ≤ q) : ∀ j, fullTime q j ≤ Parameters.s q j
  | 0 => le_rfl
  | j+1 => (Parameters.nested hq j).1.le

namespace Ready

variable (A : Ready G p₀ Qi W)
local notation "q₀" => Real.log (p₀ * Qi)
local notation "M₀" => Parameters.M q₀
local notation "s₀" => Parameters.s q₀
local notation "T₀" => Parameters.T q₀
local notation "p" => scaleDeg p₀ Qi W
local notation "λ₀" => (fun i => Real.exp (scaleQ p₀ Qi W i))
local notation "h₀" => scaleh p₀ Qi W

include A
theorem budget (j : ℕ) : peakCost ≤ (M₀ j)^5 := by
  have hq : 1 ≤ q₀ := (by norm_num : (1:ℝ) ≤ 1000000).trans A.log
  have hσ : q₀ ≤ Parameters.sigma q₀ j :=
    (le_self_pow₀ hq (by decide : (3:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hq) _)
        (one_le_pow₀ (by norm_num)))
  exact (A.cost.trans (hσ.trans (show Parameters.sigma q₀ j ≤ M₀ j by
    unfold Parameters.M
    linarith only [Real.add_one_le_exp (Parameters.sigma q₀ j)]))).trans
    (le_self_pow₀ (A.schedule j).one (by decide))

variable [Fintype ι] [Nonempty ι]
variable {Hv : ℝ}
local notation "P₀" => Parameters.pressureLoss q₀

theorem root
    (input : InputStep (Real.exp Qi) (M₀ 0) (Hv+2) Hv (T₀ 0) p₀ U X P)
    (w : Packets (Real.exp Qi) (M₀ 0) (T₀ 0) 0 U X z κ a) (k : ∀ i, ‖κ i 0‖ ≤ 2) :
    ∃ (Y : Velocity) (Z : ℝ → Velocity) (pY : Pressure) (R : Velocity),
      Result (Real.exp Qi) (λ₀ 1) (M₀ 0) (T₀ 0) (p 1) U Y X Z P pY R ∧
      Locks (Real.exp Qi) (λ₀ 1) (M₀ 0) (h₀ 0) 0 0 (T₀ 0) U Y X Z z κ a ∧
      InputStep (λ₀ 1) (M₀ 1) (Hv+2) (Hv+P₀ 1) (T₀ 1) (p 1) Y Z pY ∧
      ∀ t ∈ I(T₀ 0), ∀ x, ‖fderiv ℝ (Y t - U t) x‖ ≤
        6*M₀ 0*(∑ i, (X 0 t '' packetSet (Real.exp Qi) ((M₀ 0)^10) (z i)).indicator
          (fun _ => (1:ℝ)) x) + (λ₀ 1)^(-(1/3:ℝ)) := by
  have e := input.tower_zero (W := W)
  obtain ⟨f,v,Z,c,hg⟩ := single_root (A.schedule 0) e w
  exact ⟨_,Z,_,_,c,locked f v (A.schedule 0) e w (A.budget 0) k c
    le_rfl w.stop le_rfl (fun _ _ => rfl) (Cut.root (one_le_pow₀ (A.schedule 0).one)),
    A.toTower.next_nested c e,hg⟩

theorem successor (j : ℕ)
    (input : InputStep (λ₀ (j+1)) (M₀ (j+1)) (Hv+2) (Hv+P₀ (j+1)) (T₀ (j+1))
      (p (j+1)) U X P)
    (w : Packets (λ₀ (j+1)) (M₀ (j+1)) (T₀ (j+1)) (s₀ j) U X z κ a)
    (k : ∀ i, ‖κ i (s₀ j)‖ ≤ 2)
    (small : ∀ i t, t ∈ Icc (s₀ j) (s₀ j + (Parameters.Ω q₀ j)⁻¹) →
      ‖a i t‖ ≤ (λ₀ (j+2))^(-40*(p (j+2):ℝ))) :
    ∃ (Y : Velocity) (Z : ℝ → Velocity) (pY : Pressure) (R : Velocity),
      Result (λ₀ (j+1)) (λ₀ (j+2)) (M₀ (j+1)) (T₀ (j+1)) (p (j+2)) U Y X Z P pY R ∧
      Locks (λ₀ (j+1)) (λ₀ (j+2)) (M₀ (j+1)) (h₀ (j+1)) (s₀ j) (fullTime q₀ (j+1))
        (T₀ (j+1)) U Y X Z z κ a ∧
      InputStep (λ₀ (j+2)) (M₀ (j+2)) (Hv+2) (Hv+P₀ (j+2)) (T₀ (j+2))
        (p (j+2)) Y Z pY ∧
      (∀ i ≤ p (j+1), ∀ t ∈ I(s₀ j),
        Weighted i 1 ((λ₀ (j+1))^(-(p (j+1):ℝ) + (i:ℝ) + 41/10)) (Y t - U t)) ∧
      ∀ t ∈ I(T₀ (j+1)), ∀ x, ‖fderiv ℝ (Y t - U t) x‖ ≤
        6*M₀ (j+1)*(if t ≤ s₀ j then 0 else
          ∑ i, (X 0 t '' packetSet (λ₀ (j+1)) ((M₀ (j+1))^10) (z i)).indicator
            (fun _ => (1:ℝ)) x) + (λ₀ (j+2))^(-(1/3:ℝ)) := by
  obtain ⟨hl,hu,_⟩ := Parameters.nested A.log j
  have hm := (A.schedule j).one
  have hm' : M₀ j ≤ M₀ (j+1) := by
    rw [Parameters.M_succ]
    exact le_self_pow₀ hm (by decide)
  have he : 1 / speed (M₀ j) = (Parameters.Ω q₀ j)⁻¹ := one_div _
  rw [← he] at hl small
  have pos := zero_lt_one.trans_le hm
  have ht := (hl.trans hu).le
  have hr := speed_pos pos
  have hs : laterStart (s₀ j) (M₀ j) ≤ s₀ j + 1 / speed (M₀ j) := (delay_lt hr le_rfl).le
  have q := A.schedule (j+1)
  obtain ⟨f,v,Z,c,hc,_,early,hg⟩ := single_successor q input w pos hm' ht small
  exact ⟨_,Z,_,_,c,locked f v q input w (A.budget (j+1)) k c
    (lt_delay _ hr).le (delay_lt hr ht) (by rw [fullTime,← he]; exact hs)
      (fun t h => hc t (by rwa [fullTime,← he] at h))
    (delay_cut hr (delay_rate q hm')),
    A.toTower.next_nested c input,early,hg⟩

end Ready

end
end FractalPaper.Control.Seed
