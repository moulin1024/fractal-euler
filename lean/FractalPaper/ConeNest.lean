import FractalPaper.BandPull
import FractalPaper.BandSchedule

/-! A transported child determines the packet and the locked peak of its
parent. Both statements use the same lift; the input and output inverse
maps differ by at most one twelfth of the parent radius. -/

open Set TorusEuler InnerProductSpace
open scoped Real InnerProductSpace

namespace FractalPaper.Handover
noncomputable section

open Parameters Control.Seed

set_option maxHeartbeats 850000

variable {p₀ : ℕ} {u H t : ℝ} {W : ℕ → ℝ} {j : ℕ} {I : Labels} {x : Vec3}
local notation "q₀" => Real.log (p₀*u)
local notation "L₀" => (fun k => Real.exp (scaleQ p₀ u W k))
local notation "M₀" => M q₀
local notation "s₀" => s q₀
local notation "T₀" => T q₀
local notation "R₀" => (fun k => (L₀ k * ((M₀ k)^10)^32)⁻¹)

namespace Stage
variable (B : Stage p₀ u H W j I)

abbrev packetAt (i : I.Index) (t : ℝ) : Set Vec3 :=
  B.X 0 t '' packetSet (L₀ j) ((M₀ j)^10) (I.z i)

/-- The peak condition concerns the *output* inverse label in a
periodic translate of the original peak. -/
def peakAt (i : I.Index) (t : ℝ) (x : Vec3) : Prop :=
  ∃ n, InPeak (L₀ j) (M₀ j) (scaleh p₀ u W j) (I.z i) (B.bandPull i)
    (B.Z t 0 x + (2*π) • latticeVector n)

theorem input_inverse (ht : t ∈ Icc 0 (T₀ j)) :
    Function.LeftInverse (B.X t 0) (B.X 0 t) ∧ Function.RightInverse (B.X t 0) (B.X 0 t) := by
  have hc : 0 < 2*π := by positivity
  obtain ⟨_,lip⟩ := exists_lipschitzWith_of_contDiffOn_periodic B.input.pos
    ((Endpoint.Period.unit_regular _ B.input.smooth).of_le (by simp))
    (fun s hs => Endpoint.Period.unit_periodic (B.input.periodic s hs))
  have inv := (Endpoint.Period.unit_flow hc B.input.flow).inverse lip
    (left_mem_Icc.mpr B.input.pos.le) ht
  constructor
  · intro y
    have e := inv.1 ((2*π)⁻¹ • y)
    simpa only [Endpoint.Period.unit,smul_inv_smul₀ hc.ne'] using congrArg (fun z : Vec3 => (2*π) • z) e
  · intro y
    have e := inv.2 ((2*π)⁻¹ • y)
    simpa only [Endpoint.Period.unit,smul_inv_smul₀ hc.ne'] using congrArg (fun z : Vec3 => (2*π) • z) e

theorem inverse_motion (ht : t ∈ Icc 0 (T₀ j)) (x : Vec3) :
    ‖B.X t 0 x - B.Z t 0 x‖ ≤ R₀ j / 12 := by
  have inv := B.result.stage.flow_inverse B.input.pos B.result.flow
    (left_mem_Icc.mpr B.input.pos.le) ht
  have e := B.result.motion (B.Z t 0 x) t ht
  rwa [inv.2 x] at e

theorem packet_of_peak (i : I.Index) (ht : t ∈ Icc 0 (T₀ j))
    (hp : B.peakAt i t x) : x ∈ B.packetAt i t := by
  obtain ⟨n,hn⟩ := hp
  refine ⟨B.X t 0 x,⟨n,?_⟩,(B.input_inverse ht).2 x⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (B.Z t 0 x + (2*π) • latticeVector n) _).trans ?_
  rw [add_sub_add_right_eq_sub]
  linarith only [B.inverse_motion ht x,hn.1,norm_nonneg (B.X t 0 x - B.Z t 0 x)]

theorem gradient_of_peak (i : I.Index) (ht : t ∈ Icc 0 (T₀ j)) (start : s₀ j ≤ t)
    (hp : B.peakAt i t x) :
    ‖fderiv ℝ (B.Y t) x - B.matrix i t - rankOne ℝ (B.a i t) (B.k i t)‖ ≤
      (M₀ j)^(-100:ℝ) := by
  obtain ⟨n,hn⟩ := hp
  have h₀ := left_mem_Icc.mpr B.input.pos.le
  have inv := B.result.stage.flow_inverse B.input.pos B.result.flow h₀ ht
  have eq := B.result.stage.flow_equivariant B.input.pos B.result.flow h₀ ht n (B.Z t 0 x)
  have periodic : fderiv ℝ (B.Y t) (x + (2*π) • latticeVector n) = fderiv ℝ (B.Y t) x := by
    have h := congrArg (fun f : Vec3 → Vec3 => fderiv ℝ f x)
      (funext (B.result.stage.periodic_velocity t ht n))
    simpa only [fderiv_comp_add_right] using h
  have bound := B.lock.gradient i _ hn t ⟨(fullTime_le (B.path i).large j).trans start,ht.2⟩
  rw [eq,inv.2 x,periodic] at bound
  exact bound

theorem packet_unique (ht : t ∈ Icc 0 (T₀ j)) {i k : I.Index}
    (hi : x ∈ B.packetAt i t) (hk : x ∈ B.packetAt k t) : i = k := by
  obtain ⟨y,⟨n,hn⟩,rfl⟩ := hi
  obtain ⟨z,⟨m,hm⟩,eq⟩ := hk
  have zy := (B.input_inverse ht).1.injective eq
  subst z
  by_contra ne
  have sep := B.packets.sep i k ne (m-n)
  have diff : latticeVector (m-n) = latticeVector m - latticeVector n := by
    ext; simp [latticeVector]
  rw [diff,smul_sub] at sep
  have d := norm_sub_le (y + (2*π) • latticeVector m - I.z k)
    (y + (2*π) • latticeVector n - I.z i)
  rw [show y + (2*π) • latticeVector m - I.z k - (y + (2*π) • latticeVector n - I.z i) =
    I.z i - I.z k + ((2*π) • latticeVector m - (2*π) • latticeVector n) by abel] at d
  have pos : 0 < R₀ j := by unfold M; positivity
  linarith only [pos,sep,d,hm,hn]

end Stage

variable {B : Position p₀ u H W j} {C : Children B.stage}
    {B' : Position p₀ u H W (j+1)}

namespace Moves
variable (h : Moves B C B')
include h

/-- The selected parent is on the transfer edge of this child. No time
restriction on the child is needed, since its input is the parent output. -/
theorem packet_ancestor (ht : t ∈ Icc 0 (T₀ j)) (i : B'.labels.Index)
    (hx : x ∈ B'.stage.packetAt i t) :
    ∃ k : B.labels.Index,
      ‖B'.labels.z i - B.labels.z k‖ < R₀ j / 4 ∧
      Passage q₀ j (B.stage.primary k) (B.stage.relative k)
        (B.stage.matrix k) (B'.stage.matrix i)
        (B.stage.a k) (B.stage.k k) (B'.stage.a i) (B'.stage.k i) ∧
      x ∈ B.stage.packetAt k t ∧ B.stage.peakAt k t x := by
  obtain ⟨N,edge,rfl⟩ := h
  change x ∈ N.X 0 t '' packetSet (L₀ (j+1)) ((M₀ (j+1))^10) (C.labels.z i) at hx
  rw [edge.flow] at hx
  obtain ⟨y,⟨n,hn⟩,rfl⟩ := hx
  have peak : B.stage.peakAt (C.parent i) t (B.stage.Z 0 t y) := by
    refine ⟨n,?_⟩
    have inv := B.stage.result.stage.flow_inverse B.stage.input.pos B.stage.result.flow
      (left_mem_Icc.mpr B.stage.input.pos.le) ht
    rw [inv.1 y]
    apply B.stage.lock.ball (C.parent i) (C.labels.z i) (C.near i).le (C.half i)
      _ (M_succ q₀ j)
    rw [Metric.mem_closedBall,dist_eq_norm]
    linarith only [hn,norm_nonneg (y + (2*π) • latticeVector n - C.labels.z i)]
  exact ⟨C.parent i,C.near i,edge.passage i,B.stage.packet_of_peak _ ht peak,peak⟩

theorem packet_parent (ht : t ∈ Icc 0 (T₀ j)) (i : B'.labels.Index)
    (hx : x ∈ B'.stage.packetAt i t) :
    ∃ k : B.labels.Index, x ∈ B.stage.packetAt k t ∧ B.stage.peakAt k t x := by
  obtain ⟨k,_,_,hp⟩ := h.packet_ancestor ht i hx
  exact ⟨k,hp⟩

/-- Two hits on consecutive levels necessarily lie on one actual edge.
The centre estimate has the normalization expected by unitPair_step. -/
theorem packet_near (ht : t ∈ Icc 0 (T₀ j))
    {i : B.labels.Index} {k : B'.labels.Index}
    (hi : x ∈ B.stage.packetAt i t) (hk : x ∈ B'.stage.packetAt k t) :
    dist (B'.labels.z k) (B.labels.z i) ≤ 2 * Bands.ρ p₀ u W j := by
  obtain ⟨parent,near,_,hit,_⟩ := h.packet_ancestor ht k hk
  have eq := B.stage.packet_unique ht hi hit
  subst parent
  rw [dist_eq_norm,Bands.radius_eq]
  linarith only [near,norm_nonneg (B'.labels.z k - B.labels.z i)]

end Moves

namespace Plays

variable {S : Stage p₀ u H W 0 I} {rule : Strategy p₀ u H W}
    {seq : ∀ j, Position p₀ u H W j} {n : ℕ} (h : Plays S rule seq)
include h

/-- All strict ancestors are locked peaks at the same space-time point.
Only membership in the terminal packet of this finite chain is assumed. -/
theorem packet_chain (ht : t ∈ Icc 0 (T₀ n)) (i : (seq n).labels.Index)
    (hx : x ∈ (seq n).stage.packetAt i t) :
    ∀ ℓ ≤ n, ∃ k : (seq ℓ).labels.Index, x ∈ (seq ℓ).stage.packetAt k t ∧
      (ℓ < n → (seq ℓ).stage.peakAt k t x) := by
  have large := ((seq n).stage.synced i).large
  have anti : StrictAnti T₀ := strictAnti_nat_of_succ_lt fun j => (nested large j).2.2
  intro ℓ le
  induction le using Nat.decreasingInduction with
  | self => exact ⟨i,hx,fun hn => (lt_irrefl _ hn).elim⟩
  | @of_succ ℓ lt ih =>
    obtain ⟨child,hit,_⟩ := ih
    obtain ⟨parent,mem,peak⟩ := (h.2 ℓ).packet_parent
      (Icc_subset_Icc_right (anti.antitone lt.le) ht) child hit
    exact ⟨parent,mem,fun _ => peak⟩

end Plays

end
end FractalPaper.Handover
