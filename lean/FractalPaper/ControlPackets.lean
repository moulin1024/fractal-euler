import FractalPaper.ControlPrepared
import FractalPaper.ControlDistance
import FractalPaper.ControlScheme

/-! The center hypotheses imply the actual transverse controls required by
the recursion. The weight, initial coordinates, support and duration are
independent of the solve order. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open Branch

variable {ι : Type*} {o : ι → Vec3} {τ h : ℝ} {κ a : ι → ℝ → Vec3}

/-- Subset of the wave inputs used in the transverse argument. -/
structure Waves (U : Velocity) (X : ℝ → Velocity) (o : ι → Vec3)
    (τ T K : ℝ) (κ a : ι → ℝ → Vec3) : Prop where
  covector : ∀ i t, t ∈ Icc τ T → HasDerivWithinAt (κ i)
    (-(fderiv ℝ (U t) (X 0 t (o i))).adjoint (κ i t)) (Icc τ T) t
  wave : ∀ i t, t ∈ Icc τ T → HasDerivWithinAt (a i)
    (affineWaveAmplitudeOperator (fderiv ℝ (U t) (X 0 t (o i))) (κ i t) (a i t)) (Icc τ T) t
  orthogonal : ∀ i t, t ∈ Icc τ T → ⟪κ i t,a i t⟫_ℝ = 0
  lower : ∀ i t, t ∈ Icc τ T → K⁻¹ ≤ ‖κ i t‖
  upper : ∀ i t, t ∈ Icc τ T → ‖κ i t‖ ≤ K
  pos : ∀ i t, t ∈ Icc τ T → 0 < ‖a i t‖
  ratio : ∀ i t, t ∈ Icc τ T → ∀ u ∈ Icc τ t, ‖a i u‖ / ‖a i t‖ ≤ K

def pull (X : ℝ → Velocity) (o : ι → Vec3) (τ : ℝ) (κ : ι → ℝ → Vec3) (j : ι) :=
  (F X τ (o j)).adjoint (κ j τ)

def propCost (K : ℝ) := Real.exp 1 * (K*(4*K^5)*K)

def packetCost (m : ℕ) (K : ℝ) := solveCost m K (initialCost m K) (propCost K)

theorem packet_growth (m : ℕ) : PolyGrowth (packetCost m) :=
  solve_growth m (initial_growth m) ((PolyGrowth.const (Real.exp 1)).mul
    ((PolyGrowth.id.mul ((PolyGrowth.const 4).mul (PolyGrowth.id.pow 5))).mul PolyGrowth.id))

namespace Prepared

variable {ρ : ℝ} {b : Bumps L K ρ o}
variable {s : Series T L K H U X k} {i : Initial s.d Two}
variable (p : Prepared b h (pull X o τ κ) i)
include p

theorem frame (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) (hx : X t 0 x ∈ ⋃ j, b.c.S j) :
    ∃ ξ : Vec3, ∀ᶠ y in 𝓝 x, field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ξ := by
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  refine ⟨h⁻¹ • pull X o τ κ j,?_⟩
  have h₀ := left_mem_Icc.mpr s.d.bg.pos.le
  obtain ⟨_,hl⟩ := exists_lipschitzWith_of_contDiffOn_periodic s.d.bg.pos
    (s.d.bg.smooth.of_le (by simp)) s.d.bg.periodic
  have cf := FlowJets.smooth_transition s.d.bg.pos s.d.bg.flow s.d.bg.smooth s.d.bg.periodic ht h₀
  filter_upwards [(cf.continuous.tendsto x).eventually (p.germ j _ hj)] with y hy
  unfold field
  refine (s.d.osc.covector_value (t,X t 0 y,0) ⟨ht,mem_univ _⟩).trans ?_
  change s.d.osc.covector t (X t 0 y) = _
  rw [cov_eq s.d ht,hy,G,(s.d.bg.flow.inverse hl h₀ ht).2 y]

theorem each (hh : 0 < h) (hτ : τ ∈ I(T)) (hK : Distance.threshold ≤ K)
    (hr : ρ ≤ (L*K^32)⁻¹)
    (w : Waves U X o τ T K κ a) (j : ι) (m : ℕ) :
    ∃ c : s.Control Two (b.c.S j) τ h m, c.β = (fun t => ‖a j t‖) ∧
      c.J = i.lift ∧ c.R = i.read ∧ c.B = propCost K ∧
      transverseSolveNormConstant m (T-τ) c.B (c.B*(T-τ)*c.C) c.CJ c.CR c.CA c.CB ≤
        packetCost m K := by
  have ref := reference_of_background s.d (o j) hτ.1 (w.covector j) (w.wave j)
    (w.orthogonal j) (w.lower j) (w.upper j) (w.pos j) (w.ratio j)
  obtain ⟨δ,cont,der⟩ := beta_derivative hτ.1 ref
  have hb : 0 ≤ propCost K := by
    have := zero_lt_one.trans_le s.d.bg.size
    unfold propCost
    positivity
  have he := (p.germ j _ (b.center j)).self_of_nhds
  have hi : h • s.d.osc.covector 0 (o j) = (F X τ (o j)).adjoint (κ j τ) := by
    rw [he,smul_inv_smul₀ hh.ne']
    rfl
  refine ⟨(p.budget m).toControl (s := s) (S := b.c.S j)
      hh hτ.1 (w.pos j) der cont hb (fun x hx =>
        i.near_packet hτ.1 hh (p.J _) (p.R _) ref hi hK
          (p.equal j x hx).1 (p.equal j x hx).2
          (((p.germ j x hx).self_of_nhds).trans he.symm) (by
            obtain ⟨n,hn⟩ := (b.ball j x).mp hx
            exact ⟨n,hn.trans hr⟩)),
    rfl,rfl,rfl,rfl,(p.budget m).cost hh hτ.1 hτ.2 hb le_rfl⟩

theorem family (hh : 0 < h) (hτ : τ ∈ I(T)) (hK : Distance.threshold ≤ K)
    (hr : ρ ≤ (L*K^32)⁻¹)
    (w : Waves U X o τ T K κ a) (peak : ∀ j t, t ∈ Icc τ T → ‖a j t‖ ≤ K) :
    Nonempty (Family s b.c τ h (fun j t => ‖a j t‖) packetCost) := by
  choose c hc using p.each hh hτ hK hr w
  exact ⟨⟨fun j => (HasDerivWithinAt.continuousOn (w.wave j)).norm,
    w.pos,peak,fun j n _ => c j (order s.N n),fun j n _ => (hc j _).1,
    fun j n _ => (hc j _).2.2.2.2⟩⟩

end Prepared

end
end FractalPaper.Control
