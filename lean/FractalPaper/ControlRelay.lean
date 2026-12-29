import FractalPaper.ControlRelayPrice

/-! Feed the geometric jets and potential jets into ABC's exact
coefficient budget at the carrier scale used in the packet scheme. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 1000000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {d : Branch.Frame T L K H U X k}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open ContinuousLinearMap
local notation "End3" => Vec3 →L[ℝ] Vec3
variable {r m : ℕ} {D A B C h τ : ℝ}

open Relay

namespace Initial.Budget

variable {i : Initial d E} (b : i.Budget (m+1) h D)
include b

theorem relay_coeff (hh : 0 < h) (hτ : 0 ≤ τ) (hB : relayPrice m K D ≤ B)
    (r : ℕ) (hr : r ≤ m) :
    WaveRelayCoefficientBudget L⁻¹ 1 r (B*L)
      (fun (t : Icc τ T) x => d.G.val.val.val (t,x,0))
      (fun (t : Icc τ T) x => d.M.val.val.val (t,x,0))
      (fun (t : Icc τ T) x => h • d.κ.val.val.val (t,x,0)) := by
  have sub : Icc τ T ⊆ I(T) := Icc_subset_Icc_left hτ
  have hG : (fun (t : Icc τ T) x => d.G.val.val.val (t,x,0)) =
      (fun (t : Icc τ T) => G X t) :=
    funext fun t => funext fun x => d.coframe _ (sub t.property) x 0
  have hM : (fun (t : Icc τ T) x => d.M.val.val.val (t,x,0)) =
      (fun (t : Icc τ T) => d.osc.strain t) :=
    funext fun t => funext fun x => d.osc.strain_value (t,x,0) ⟨sub t.property,mem_univ _⟩
  have hκ : (fun (t : Icc τ T) x => h • d.κ.val.val.val (t,x,0)) =
      (fun (t : Icc τ T) x => h • d.osc.covector t x) :=
    funext fun t => funext fun x => congrArg (h • ·)
      (d.osc.covector_value (t,x,0) ⟨sub t.property,mem_univ _⟩)
  rw [hG,hM,hκ]
  have z := b.cap hh hB
  have hb : 0 ≤ B := (b.pB hh (left_mem_Icc.mpr d.bg.pos.le)).nonneg.trans z.pressureSource
  have hbl := le_mul_of_one_le_right hb d.bg.freq
  have hl := zero_le_one.trans d.bg.freq
  have hn := Nat.succ_le_succ hr
  have hn' := hr.trans (Nat.le_succ m)
  constructor
  · exact coefficients (f := fun t x => hierarchyRelayPotentialCoefficient (h • d.osc.covector t x))
      d.bg.pos d.bg.freq hτ (fun _ ht => (b.jet_B hh ht).potential)
      hn (z.pressureSource.trans hbl)
  · exact coefficients (f := fun t x => hierarchyRelayTimeAmplitudeCoefficient
      (d.osc.strain t x) (h • d.osc.covector t x))
      d.bg.pos d.bg.freq hτ (fun _ ht => b.jet_time hh ht) hn (z.time.trans hbl)
  · exact coefficients (f := fun t x => hierarchyRelayPressureAmplitudeCoefficient
      (d.osc.strain t x) (h • d.osc.covector t x))
      d.bg.pos d.bg.freq hτ (fun _ ht => b.jet_A hh ht) hn (z.pressureAmp.trans hbl)
  · exact coefficients (f := fun t x => hierarchyRelayPressureSourceCoefficient (h • d.osc.covector t x))
      d.bg.pos d.bg.freq hτ (fun _ ht => b.jet_B hh ht) hn (z.pressureSource.trans hbl)
  · intro j
    exact coefficients (f := fun t x => hierarchyRelayCurlRow L⁻¹ (G X t x) j)
      d.bg.pos d.bg.freq hτ (fun _ ht => (jet_G d (m+1) ht).curl hl j)
      hn' (mul_le_mul_of_nonneg_right z.geom hl)
  · intro j
    exact coefficients (f := fun t x => hierarchyRelayMaterialRow L⁻¹
        (G X t x) (d.osc.strain t x) j) d.bg.pos d.bg.freq hτ
      (fun _ ht => (jet_G d (m+1) ht).material (jet_M d (m+1) ht) hl j)
      hn' (mul_le_mul_of_nonneg_right z.material hl)
  · intro j
    exact coefficients (f := fun t x => hierarchyRelayPressureRow L⁻¹ (G X t x) j)
      d.bg.pos d.bg.freq hτ (fun _ ht => (jet_G d (m+1) ht).gradient hl j)
      hn' (mul_le_mul_of_nonneg_right z.geom hl)

end Initial.Budget

end
end FractalPaper.Control
