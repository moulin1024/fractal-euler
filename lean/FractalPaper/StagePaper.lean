import FractalPaper.StageFinish
import FractalPaper.StepTail

/-! Physical root and successor steps for a single fixed multiplier.
The delayed smooth switch gives the early estimate also when s = 0. -/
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

theorem dyadic_gate : Nonempty (Gate dyadic_symbol) := exists_gate dyadic_symbol

/-- The factor 2 in the switch rate still fits K, including the first successor. -/
theorem delay_rate {m : ℝ} (q : Schedule G L Λ M h d r) (hm : m ≤ M) :
    2 * Real.sqrt (2*m) ≤ M^10 := by
  have h₁ := q.one
  have h₀ := zero_lt_one.trans_le h₁
  calc
    _ ≤ 2 * Real.sqrt (2*M) := by gcongr
    _ ≤ 2 * M := by
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨h₀.le,by nlinarith [q.largeM]⟩
    _ ≤ M^2 := by nlinarith [q.largeM]
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

variable [Fintype ι] [Nonempty ι]

theorem root_step (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
    (w : Packets L M T 0 U X z κ a) :
    ∃ (f : Run σ L Λ M h H T 0 0 d r U X P z κ a (fun _ => 1))
      (v : f.Stage), f.Realizes v B := by
  obtain ⟨f⟩ := build (ε := 0) q pa w (Cut.root (one_le_pow₀ q.one))
    (Cut.root_small (fun j t => ‖a j t‖))
  have hl : 0 < Λ := by linarith [f.scale.two_le_freq]
  exact ⟨f,finish f q pa le_rfl (by positivity)⟩

variable {m : ℝ}

def speed (m : ℝ) := Real.sqrt (2*m)

def laterStart (τ m : ℝ) := delay τ (speed m)

def laterCut (τ m : ℝ) := waveSwitch (laterStart τ m) (2*speed m)

omit [Fintype ι] [Nonempty ι] in
theorem speed_pos (hm : 0 < m) : 0 < speed m := by unfold speed; positivity

/-- The selected graph and the actual truncated field stay available to the
flow argument. The switch is one by the original deadline. The label phase
is computed at the original time τ, even for the first successor. -/
theorem later_step (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
    (w : Packets L M T τ U X z κ a) (hm : 0 < m) (hm' : m ≤ M)
    (ht : τ + 1 / speed m ≤ T)
    (small : ∀ j t, t ∈ Icc τ (τ + 1 / speed m) → ‖a j t‖ ≤ Λ^(-40*(r:ℝ))) :
    ∃ (f : Run σ L Λ M h H T (laterStart τ m) (Λ^(-40*(r:ℝ))) d r U X P z κ a (laterCut τ m))
      (v : f.Stage),
      f.Realizes v B ∧
      (∀ t, τ + 1 / speed m ≤ t → laterCut τ m t = 1) ∧
      (∀ j x, ‖x - z j‖ ≤ 4*(L*(M^10)^32)⁻¹ →
        f.graph.φ ((2*π)⁻¹ • x) = ⟪pull X z τ κ j,x-z j⟫_ℝ / h / (2*π)) ∧
      (∀ i ≤ d, ∀ t ∈ I(τ), Weighted i 1 (L^(-(d:ℝ) + (i:ℝ) + 41/10))
        (Period.scale (2*π) v.velocity t - U t)) ∧
      ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (Period.scale (2*π) v.velocity t - U t) x‖ ≤
        6*M*(if t ≤ τ then 0 else
          ∑ j, (X 0 t '' packetSet L (M^10) (z j)).indicator (fun _ => (1:ℝ)) x) +
        Λ^(-(1/3:ℝ)) := by
  have hr := speed_pos hm
  have hτ : τ < laterStart τ m := lt_delay _ hr
  have hpos := w.start.trans_lt hτ
  have w' := w.restrict hτ.le (delay_lt hr ht)
  obtain ⟨f⟩ := build (ε := Λ^(-40*(r:ℝ))) (χ := laterCut τ m) q pa w'
    (delay_cut hr (delay_rate q hm')) (delay_small (β := fun j t => ‖a j t‖) hr small)
  have hl : 0 < Λ := by linarith [f.scale.two_le_freq]
  obtain ⟨v,hv⟩ := finish f q pa (by positivity) le_rfl
  have out := hv
  unfold Run.Realizes at out
  refine ⟨f,v,hv,fun _ => delay_one hr,?_,?_,?_⟩
  · intro j x hx
    have hk := q.lower.trans (le_self_pow₀ q.one (by decide : (10:ℕ) ≠ 0))
    have lay := Phase.paper_layout pa.bg.freq hk w.sep
    have he := paper_pull_eq pa.bg (by linarith [Real.pi_gt_three]) w.waves w.start
      (delay_mem hr ht)
    rw [f.phase,Phase.paper_affine f.u lay j hx,← he]
    rfl
  · intro i hi t h
    exact out.early hpos i hi t ⟨h.1,h.2.trans hτ.le⟩
  · intro t h x
    refine (out.gradient_bound t h x).trans ?_
    rw [← countAt_flow f.u h x]
    have hn := countAt_nonneg L (M^10) z (X t 0 x)
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by norm_num) (zero_le_one.trans q.one))) _
    split_ifs <;> first | exact le_rfl | exact hn | grind

end
end FractalPaper.Control.Seed
