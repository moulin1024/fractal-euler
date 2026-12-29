import FractalPaper.Core
import FractalPaper.TreeEuler
import FractalPaper.TreeTerminal
import FractalPaper.TreeTrajectory
import FractalPaper.TreeVolume
import FractalPaper.TreeModulus
import FractalPaper.TreeDistance

/-! Every play supplies the Euler solution, terminal volume preserving
homeomorphism, and common time interval required by Theorem 2.1. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Handover
noncomputable section
open Parameters

set_option maxHeartbeats 850000

open Endpoint.Period
variable {p₀ : ℕ} {u H tEnd : ℝ} {W : ℕ → ℝ} {I : Labels}
  {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
  {seq : ∀ j, Position p₀ u H W j}

local notation "q₀" => Real.log (p₀*u)
local notation "T₀" => Parameters.T q₀
local notation "v∞" => Endpoint.Period.unit (2*π) (treeVelocity seq)
local notation "X∞" => Endpoint.Period.unit (2*π) (treeFlow seq)
local notation "G∞" => Endpoint.Period.unit (2*π) (treeInverse seq)
namespace Plays

variable (h : Plays S rule seq) (hp : 2 ≤ p₀) (hu : 10 ≤ u) (hT : ∀ j, tEnd ≤ Parameters.T (Real.log (p₀*u)) j)
include h hp hu hT

theorem unit_equivariant (t : ℝ) (ht : t ∈ Icc 0 tEnd) (n : Fin 3 → ℤ) (x : Vec3) :
    X∞ t (x + latticeVector n) = X∞ t x + latticeVector n := by
  have hc : 0 < 2*π := by positivity
  unfold Endpoint.Period.unit
  rw [smul_add,h.flow_equivariant hp hu hT t ht,smul_add,inv_smul_smul₀ hc.ne']

theorem unit_flow_terminal (hpos : 0 < tEnd) :
    TendstoUniformly X∞ (X∞ tEnd) (𝓝[<] tEnd) := by
  have hc : 0 < 2*π := by positivity
  have lim := terminal_equivariant hc hpos (h.flow_continuous hp hu hT)
    (h.flow_equivariant hp hu hT)
  exact unit_terminal lim

theorem unit_homeo (t : ℝ) (ht : t ∈ Icc 0 tEnd) : IsHomeomorph (X∞ t) := by
  obtain ⟨l,r⟩ := h.unit_inverse hp hu hT t ht
  obtain ⟨f,g⟩ := h.unit_continuous hp hu hT t ht
  exact isHomeomorph_iff_exists_inverse.mpr ⟨f,G∞ t,l,r,g⟩

theorem flow_bimodulus (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 tEnd, ∀ x y : Vec3,
    0 < ‖x - y‖ → ‖x - y‖ < r →
    Real.exp (-(C * Real.log (1 / ‖x - y‖) ^ ε)) * ‖x - y‖ ≤ ‖X∞ t x - X∞ t y‖ ∧
    ‖X∞ t x - X∞ t y‖ ≤ Real.exp (C * Real.log (1 / ‖x - y‖) ^ ε) * ‖x - y‖ := by
  obtain ⟨C,c,r,hr,est⟩ := tree_modulus W hp hu ε hε
  exact ⟨C,c,r,hr,fun t ht x y pos small =>
    est _ _ pos small (h.flow_distance hp hu hT t ht x y)⟩

theorem solution (hs : Tendsto (s q₀) atTop (𝓝 tEnd)) (hpos : 0 < tEnd) :
    ∃ p, Evolution v∞ p tEnd X∞ := by
  obtain ⟨p,hpde,_⟩ := h.euler hp hu hT hs hpos
  obtain ⟨initial,trajectory⟩ := h.unit_trajectories hp hu hT hpos
  have he : tEnd ∈ Icc 0 tEnd := right_mem_Icc.mpr hpos.le
  refine ⟨p,hpde,h.volume hp hu hT tEnd he,initial,
    fun x t ht => (trajectory t (Ico_subset_Icc_self ht) x).mono Ico_subset_Icc_self,
    h.unit_flow_terminal hp hu hT hpos,h.unit_equivariant hp hu hT tEnd he,
    h.unit_homeo hp hu hT tEnd he,?_,h.unit_velocity_terminal hp hu hT hpos⟩
  intro ε hε
  obtain ⟨C,c,r,hr,est⟩ := h.flow_bimodulus hp hu hT ε hε
  exact ⟨C,c,r,hr,est tEnd he⟩

end Plays

end
end FractalPaper.Handover
