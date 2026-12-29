import FractalPaper.BranchScheme
import FractalPaper.StressPiece

/-! The ABC curl budget uses a common bound for coframe rows and
potential coefficients. Even the resulting L² charge fits the four
powers reserved between consecutive levels. -/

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

omit [Fintype ι] in
theorem monoW (i : ι) {r m : ℕ} (hr : r ≤ m) (f : VP T k) :
    s.W (p.win i) r f ≤ s.W (p.win i) m f :=
  amplitudeSeminorm_mono_order False L⁻¹ 1 hr s.d.bg.pos p.active.start p.active.stop.le
    (p.β i) (p.cont i) (p.pos i) f

theorem monoU (s : Series T L K H U X k) {r m : ℕ} (hr : r ≤ m) (f : VP T k) :
    s.plain r f ≤ s.plain m f :=
  unweightedSeminorm_mono_order False L⁻¹ 1 hr s.d.bg.pos f

theorem pay (r : ℕ) {x : ℝ} (hh : 0 < h) (hl : 1 ≤ L) (hn : 2 ≤ n) (hb : 0 ≤ B)
    (hx : x ≤ B * amp L h (n-1)) :
    waveRelayOrderConstant r * (D*L)^2 * h * x ≤ relayCost r D * B * amp L h n := by
  have hw : weight n = weight (n-1) + 4 := by unfold weight; omega
  have hn' := Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hc : 0 ≤ waveRelayOrderConstant r := by unfold waveRelayOrderConstant; positivity
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  unfold relayCost amp
  rw [hw,pow_add L,show h^n = h^(n-1)*h by rw [← pow_succ, hn']]
  have he := pow_le_pow_right₀ hl (by decide : 2 ≤ 4)
  convert mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ waveRelayOrderConstant r * D^2 * B * h^(n-1) * h * L^weight (n-1))
    using 1 <;> ring

def curl (n : ℕ) (i : ι) := s.d.solvers.complete (p.v (n-1) i)

theorem v_zero (n : ℕ) (i : ι) : s.d.op.average (p.v n i) = 0 :=
  c.split_centered i _ _ _ (s.phase n).2.1

theorem curl_piece (hn : n ∈ Finset.Icc 2 s.N) (i : ι) :
    c.Piece i (s.u.C (n-1)) (p.curl n i) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  rw [s.completion (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
  exact (p.vp _ i).completion s.d (s.phase _).2.1 (p.v_zero _ i)

theorem curl_bound (hn : n ∈ Finset.Icc 2 s.N) (hb : 0 ≤ B)
    (l : p.Level (n-1) B) (i : ι) :
    s.W (p.win i) (order s.N n) (p.curl n i) ≤
      relayCost (order s.N n + 1) D * B * amp L h n := by
  obtain ⟨h₂,hN⟩ := Finset.mem_Icc.mp hn
  let r := order s.N n
  have hr : r + 1 ≤ order s.N 1 := by unfold r order; omega
  have hr' : r + 1 + 1 ≤ order s.N (n-1) := by unfold r order; omega
  have hc := Transverse.completion_bound s.d _ (p.v_zero (n-1) i) p.parent.pos (r+1)
    p.active.start p.active.stop.le (p.β i) (p.cont i) (p.pos i) (p.coeff _ hr)
  have h₀ := p.parent.pos
  have hw : 0 ≤ waveRelayOrderConstant (r+1) := by unfold waveRelayOrderConstant; positivity
  have he := (p.monoW i hr' _).trans (l.osc i)
  apply (p.monoW i (Nat.le_succ r) _).trans
  apply hc.trans
  refine le_trans ?_ (pay (D := D) (r+1) h₀ s.d.bg.freq h₂ hb he)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hw]) (sq_nonneg _)) h₀.le) (apply_nonneg _ _)

end Series.Scheme
end
end FractalPaper.Branch
