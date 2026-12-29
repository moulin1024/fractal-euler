import FractalPaper.SliceRemaining
import FractalPaper.SliceTheorem
import FractalPaper.TreeAmplitude
import FractalPaper.FourAxes

/-! Discard a single finite prefix before specifying any gauge. We keep
the original sample indices throughout so that frequency and placement
conditions attached to the diagonal are never changed. -/

open Filter Set TorusEuler
open scoped NNReal Real Topology InnerProductSpace

namespace FractalPaper.Bands

variable {p₀ : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3}

section Tail

variable {D : ℝ≥0}

/-- The bridge to the revised statement along any increasing choice of
samples, with the original pressure, flow, and geometric sets. -/
theorem Family.sequence_of_subsequence_remaining (F : Family p₀ W w z D)
    {φ : ℕ → ℕ} (mono : StrictMono φ)
    (terminal : ∀ n, ∃ a k, (F.sample (φ n)).Remaining a k) :
    Sequence w z D (F.U ∘ φ) (F.T ∘ φ) := by
  choose a k h using terminal
  have lim := mono.tendsto_atTop
  refine ⟨F.decreasing.comp_strictMono mono,F.time.comp lim,
    fun b hb γ hγ => (F.fixed_time_stealth b hb γ hγ).comp lim,
    F.P ∘ φ,F.X ∘ φ,F.S ∘ φ,a,k,fun n => (F.sample (φ n)).member (h n),?_⟩
  exact fun r hr => lim.eventually ((F.shrink r hr).mono (fun _ hx => hx.1))

/-- Every sufficiently late common tail works. In particular any other
finite list of eventual requirements can be imposed on its starting index. -/
theorem Family.eventually_sequence (F : Family p₀ W w z D)
    (terminal : ∀ᶠ n in atTop, ∃ a k, (F.sample n).Remaining a k) :
    ∀ᶠ N in atTop, Sequence w z D (fun n => F.U (n+N)) (fun n => F.T (n+N)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp terminal
  filter_upwards [eventually_ge_atTop N] with m hm
  exact F.sequence_of_subsequence_remaining (φ := fun n => n+m)
    (fun _ _ lt => Nat.add_lt_add_right lt m) (fun n => hN _ (hm.trans (Nat.le_add_left _ n)))

end Tail

open Handover
open NormedSpace (normalize normalize_smul_of_pos normalize_eq_self_of_norm_eq_one)

variable {D : ℝ} {n : ℕ}

private theorem seed_axes {u H t : ℝ} {a : Schedule p₀ u W} {c : ℕ → Pattern}
    {I : Labels} {V : Vec3 → Vec3} {f : Seed.Frame I V} {h : Realization a H f t c}
    (roots : RootsAt w z D h)
    (centers : ∀ i, ‖I.z i - (2*π) • z‖ ≤ (sliceIndex n)⁻¹) :
    ∃ e₁ e₂ : Vec3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁,e₂⟫_ℝ = 0 ∧
      ∀ o : I.Index, ‖f.e o - e₁‖ + ‖f.ν o - e₂‖ ≤ 16 * (sliceIndex n)⁻¹ := by
  cases roots with
  | @one V f h _ =>
    refine ⟨f.e (),f.ν (),f.axis (),f.normal (),f.ortho (),?_⟩
    intro o
    have eq : o = () := Subsingleton.elim (α := Unit) _ _
    rw [eq,sub_self,sub_self,norm_zero,add_zero]
    exact mul_nonneg (by norm_num) (inv_pos.mpr (sliceIndex_pos n)).le
  | @four b M r A h _ _ =>
    have sep := A.data.sep 0 1 (by decide) 0
    rw [show latticeVector 0 = 0 by ext; simp [latticeVector],smul_zero,add_zero] at sep
    have pair : ‖A.data.Z 0 - A.data.Z 1‖ ≤ (sliceIndex n)⁻¹ + (sliceIndex n)⁻¹ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((2*π) • z) _).trans (add_le_add (centers (0 : Fin 4)) ?_)
      rw [norm_sub_rev]
      exact centers (1 : Fin 4)
    refine ⟨b 0,b 1,b.norm_eq_one 0,b.norm_eq_one 1,
      b.orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),?_⟩
    intro i
    rw [A.axis,A.normal]
    obtain ⟨O,hn,hO,_⟩ := Four.rotate b A.data.scale i
    have near := hO 1
    rw [hn] at near
    linarith only [A.data.tilt i,near,sep,pair,A.data.scale]

/-- A common pair of directions for all roots and their descendants
on each active window of the chosen physical sample. -/
def Sample.ActiveTilt (s : Sample p₀ W w z D n) (δ : ℝ) : Prop :=
  ∃ e₁ e₂ : Vec3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁,e₂⟫_ℝ = 0 ∧
    ∀ j (i : (s.h.seq j).labels.Index),
      ∀ t ∈ Icc (Parameters.s (Real.log (p₀*s.u)) j) (Parameters.T (Real.log (p₀*s.u)) j),
        ‖normalize ((s.h.seq j).stage.a i t) - e₁‖ +
          ‖normalize ((s.h.seq j).stage.k i t) - e₂‖ ≤ δ

theorem Sample.active_tilt (s : Sample p₀ W w z D n) {δ : ℝ}
    (small : 352 * turn (Real.log (p₀*s.u)) 0 + 16 * (sliceIndex n)⁻¹ ≤ δ) : s.ActiveTilt δ := by
  obtain ⟨e₁,e₂,h1,h2,ho,close⟩ := seed_axes (n := n) s.roots s.centers
  refine ⟨e₁,e₂,h1,h2,ho,?_⟩
  intro j i t ht
  obtain ⟨o,path⟩ := s.h.play.from_root j i
  have ha := path.amplitude_active ht
  have hp : 0 < Parameters.M (Real.log (p₀*s.u)) 0 := Real.exp_pos _
  rw [(s.h.init.axes o).1, normalize_smul_of_pos hp, normalize_eq_self_of_norm_eq_one (s.f.axis o)] at ha
  have hk := path.normal s.h.init ht
  refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (s.f.e o) _)
    (norm_sub_le_norm_sub_add_norm_sub _ (s.f.ν o) _)).trans ?_
  linarith only [ha,hk,close o,small]

theorem Family.eventually_tilt (F : Family p₀ W w z D) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ n in atTop, (F.sample n).ActiveTilt δ := by
  have hp : 1 ≤ p₀ := le_trans (by decide : 1 ≤ (2:ℕ)) (F.sample 0).a.degree_two
  have tilt : Tendsto (fun n => 352 * turn (Real.log (p₀*(F.sample n).u)) 0 +
      16 * (sliceIndex n)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,add_zero] using
      (((turn_limit hp).comp F.scale).const_mul 352).add (sliceIndex_inv_tendsto.const_mul 16)
  filter_upwards [tilt.eventually (gt_mem_nhds pos)] with n hn
  exact (F.sample n).active_tilt (le_of_lt hn)

private theorem inner_of_close {v e : Vec3} (he : ‖e‖ = 1) (h : ‖v - e‖ ≤ 1 / 10) :
    9 / 10 ≤ ⟪e,v⟫_ℝ := by
  have hh := real_inner_le_norm e (e-v)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,he,norm_sub_rev e v] at hh
  linarith only [h,hh]

/-- At each singular point it suffices to approximate its oriented pair
at one active node. The same test directions then work for the whole set. -/
theorem Sample.ActiveTilt.common {s : Sample p₀ W w z D n} (tilt : s.ActiveTilt (1 / 40))
    {a k : Vec3 → Vec3} (cone : Limits.TerminalCone s.U s.X s.duration s.labels a k)
    (approx : ∀ y ∈ s.X s.duration '' s.labels,
      ∃ (j : ℕ) (i : (s.h.seq j).labels.Index),
        ∃ t ∈ Icc (Parameters.s (Real.log (p₀*s.u)) j) (Parameters.T (Real.log (p₀*s.u)) j),
          ‖a y - normalize ((s.h.seq j).stage.a i t)‖ +
            ‖k y - normalize ((s.h.seq j).stage.k i t)‖ ≤ 1 / 40) :
    Limits.CommonPair (s.U s.duration) (s.X s.duration '' s.labels) a k := by
  obtain ⟨e₁,e₂,h1,h2,ho,close⟩ := tilt
  have near : ∀ y ∈ s.X s.duration '' s.labels, ‖a y - e₁‖ + ‖k y - e₂‖ ≤ 1 / 20 := by
    intro y hy
    obtain ⟨j,i,t,ht,hb⟩ := approx y hy
    refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _
      (normalize ((s.h.seq j).stage.a i t)) _) (norm_sub_le_norm_sub_add_norm_sub _
      (normalize ((s.h.seq j).stage.k i t)) _)).trans ?_
    linarith only [hb,close j i t ht]
  refine ⟨e₁,e₂,h1,h2,ho,near,cone.common_direction s.evolution.euler s.evolution.terminal h1 h2
    fun y hy => ?_⟩
  have le := near y hy
  rw [real_inner_comm e₂ (k y)]
  exact ⟨inner_of_close h1 (by linarith only [le,norm_nonneg (k y - e₂)]),
    inner_of_close h2 (by linarith only [le,norm_nonneg (a y - e₁)])⟩

end FractalPaper.Bands
