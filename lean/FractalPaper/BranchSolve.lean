import FractalPaper.BranchInputs

/-! Simultaneous induction for velocity, pressure, completion and forcing. -/

open Set MeasureTheory TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {τ h D B Z : ℝ} {n : ℕ}
namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D)

variable (hn : n ∈ Finset.Icc 2 s.N)

theorem measured (i : ι) :
    s.W (p.win i) (order s.N n) (p.v n i) +
      h⁻¹ * p.P i (order s.N n) (s.wave c hn (s.supported c p.active hn) i).output.p ≤
    D * s.W (p.win i) (order s.N n) (s.piece c (s.supported c p.active hn) i) := by
  let d := p.control i n hn
  have he := s.oscillatory_step c p.active hn p.parent.pos i d
  dsimp only at he
  have hβ : d.β = p.β i := p.same i n hn
  rw [p.eq_wave hn i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.cost i n hn) (apply_nonneg _ _))
  have replace (β γ : ℝ → ℝ) (e : β = γ)
      (hc : ContinuousOn β (Icc τ T)) (hp : ∀ t ∈ Icc τ T, 0 < β t)
      (hc' : ContinuousOn γ (Icc τ T)) (hp' : ∀ t ∈ Icc τ T, 0 < γ t)
      (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
      amplitudeSeminorm (E := F) (k := k) False L⁻¹ 1 (order s.N n)
        s.d.bg.pos p.active.start p.active.stop.le β hc hp =
      amplitudeSeminorm (E := F) (k := k) False L⁻¹ 1 (order s.N n)
        s.d.bg.pos p.active.start p.active.stop.le γ hc' hp' := by subst γ; rfl
  rw [replace _ _ hβ d.cont d.pos (p.cont i) (p.pos i) Vec3,
      replace _ _ hβ d.cont d.pos (p.cont i) (p.pos i) ℝ] at he
  exact he

variable [Nonempty ι]
variable (hb : D ≤ B) (old : ∀ j, 1 ≤ j → j < n → p.Level j B)
  (u : Update s.N n K D B Z) (b : p.Seed)

include hn hb old b in
theorem solve (i : ι) :
    s.W (p.win i) (order s.N n) (p.v n i) +
      h⁻¹ * p.P i (order s.N n) (s.wave c hn (s.supported c p.active hn) i).output.p ≤
    D * sourceCost s.N n D u.A u.R * amp L h n := by
  rw [mul_assoc]
  exact (p.measured hn i).trans (mul_le_mul_of_nonneg_left (p.source_step hn hb old u b i) p.nonneg)

include hn hb old b in
theorem y_step (i : ι) : s.W (p.win i) (order s.N n) (p.y n i) ≤ u.Y * amp L h n := by
  have he : p.y n i = p.v n i + p.curl n i :=
    (p.yp n i).unique ((p.vp n i).add (p.curl_piece hn i))
  have hl := (Finset.mem_Icc.mp hn).1
  have ha := amp_nonneg s.d.bg.freq p.parent.pos n
  have hv := (le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr p.parent.pos.le) (apply_nonneg _ _))).trans (p.solve hn hb old u b i)
  have hc := (p.curl_bound hn (p.nonneg.trans hb)
    (old _ (by omega) (by omega)) i).trans (mul_le_mul_of_nonneg_right u.curl ha)
  rw [he]
  refine (map_add_le_add _ _ _).trans ((add_le_add hv hc).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right u.sum ha

end Series.Scheme
end
end FractalPaper.Branch
