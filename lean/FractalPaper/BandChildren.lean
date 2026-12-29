import FractalPaper.BandPull
import FractalPaper.BandTorus

/-! Legal choices for the synchronized tree. The observable data of
each edge retain the correspondence between a parent and its grid. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

variable {p₀ : ℕ} {u : ℝ} {W : ℕ → ℝ} {j : ℕ} {G : Grid}
local notation "R" => ρ p₀ u W j
local notation "r" => ρ p₀ u W (j+1)
local notation "B" => Real.exp (τ p₀ u j)
local notation "h₀" => scaleh p₀ u W j
local notation "μ" => Parameters.M (Real.log (p₀*u)) j
local notation "M₀" => m p₀ u W j
local notation "w₀" => w p₀ u W j
open Handover
variable {Hv : ℝ} {I : Labels} {L : Stage p₀ u Hv W j I}

theorem factor_eq (p₀ : ℕ) (u : ℝ) (j : ℕ) :
    bandFactor (Real.log (p₀*u)) j = Real.exp (τ p₀ u j) := by
  cases j with
  | zero => simp [bandFactor,τ]
  | succ j =>
    change Real.exp (scaleσ p₀ u j)^4 = Real.exp (4 * scaleσ p₀ u j)
    rw [← Real.exp_nat_mul]
    norm_num

def Supplied (L : Stage p₀ u Hv W j I) : Prop :=
  ∀ i, B⁻¹ ≤ ‖L.bandPull i‖ ∧ ‖L.bandPull i‖ ≤ 2*B

theorem separation (L : Stage p₀ u Hv W j I) :
    ∀ i i', i ≠ i' → ∀ v, 12*R ≤ ‖I.z i - I.z i' + (2*π) • latticeVector v‖ := by
  rw [radius_eq]
  exact L.packets.sep

def Attached (G : Grid) (C : Children L) : Prop :=
  ∃ e : I.Index × G.Site ≃ C.labels.Index,
    (∀ i k, C.parent (e (i,k)) = i) ∧
    ∀ i, Placed p₀ u W j G (L.bandPull i) (fun k => C.labels.z (e (i,k)) - I.z i)

theorem Admissible.children (a : Schedule p₀ u W) (h : Admissible p₀ u W j G)
    (hs : Supplied L) : ∃ C : Children L, Attached G C := by
  choose f hf using fun i => h.place a (hs i).1 (hs i).2
  have : NeZero G.count := ⟨G.pos.ne'⟩
  let J : Labels := ⟨I.Index × G.Site,inferInstance,inferInstance,
    fun x => I.z x.1 + f x.1 x.2⟩
  have sep : J.Separated (Real.exp (scaleQ p₀ u W (j+1)))
      (Parameters.M (Real.log (p₀*u)) (j+1)) := by
    unfold Labels.Separated
    rw [← radius_eq]
    exact grid_separation a (separation L) hf
  have eq (i : I.Index) (k : G.Site) : J.z (i,k) - I.z i = f i k := add_sub_cancel_left _ _
  have near (x : I.Index × G.Site) : ‖J.z x - I.z x.1‖ < R / 4 := by
    rw [eq x.1 x.2]
    linarith only [(hf x.1).near x.2,radius_pos p₀ u W j]
  rw [radius_eq] at near
  have half (x : I.Index × G.Site) : ∃ z : ℤ,
      |⟪L.bandPull x.1,J.z x - I.z x.1⟫_ℝ/h₀ - 2*π*z| ≤ (μ⁻¹)^110/2 := by
    rw [eq x.1 x.2]
    obtain ⟨z,hz⟩ := (hf x.1).half x.2
    exact ⟨z,hz.trans (div_le_div_of_nonneg_left
      (pow_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) _) (by norm_num) (by norm_num))⟩
  refine ⟨⟨J,Prod.fst,sep,near,half⟩,Equiv.refl _,fun _ _ => rfl,fun i => ?_⟩
  change Placed _ _ _ _ _ _ (fun k => J.z (i,k) - I.z i)
  simpa only [eq] using hf i

end
end FractalPaper.Bands
