import FractalPaper.BranchOscPressure
import FractalPaper.BranchLaunch
import FractalPaper.CarrierWave
import TorusEuler.FirstWaveDerivativeBudgets

/-! Local slow jets give the ABC mixed-word norm on each actual seed piece.
Only a germ of the product is needed at labels of the closed packet. -/

open Set Filter TorusEuler HierarchyTwistedProfile
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint Branch Transverse

set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {L A B T τ : ℝ} {β : ℝ → ℝ} {S : Set Vec3}
  {a : ℝ → Vec3 → E} {f : ℝ → ℝ} {k : Vec3}

def modPrice (m : ℕ) : ℝ := count m * 2^m

/-- Raw spatial jets of a single amplitude, only on its packet and active times. -/
structure Jets (m : ℕ) (L B τ T : ℝ) (β : ℝ → ℝ) (S : Set Vec3)
    (a : ℝ → Vec3 → E) : Prop where
  smooth : ∀ t ∈ Icc τ T, ContDiff ℝ ∞ (a t)
  bound : ∀ t ∈ Icc τ T, ∀ x ∈ S, ∀ n ≤ m,
    ‖iteratedFDeriv ℝ n (a t) x‖ ≤ B * β t * L^n

private theorem pull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : (Vec3 × ℝ) →L[ℝ] F) {g : F → E} (cg : ContDiff ℝ ∞ g)
    (p : Vec3 × ℝ) (n : ℕ) {b : ℝ} (hb : ‖P‖ ≤ b) :
    ‖iteratedFDeriv ℝ n (g ∘ P) p‖ ≤ ‖iteratedFDeriv ℝ n g (P p)‖ * b^n := by
  rw [P.iteratedFDeriv_comp_right cg p (by simp)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hb n) (norm_nonneg _))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ n g (P p))
      (fun _ => P)

private def label (L : ℝ) := L⁻¹ • ContinuousLinearMap.fst ℝ Vec3 ℝ

private theorem product (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (cf : ContDiff ℝ ∞ f) (hf : ∀ n ≤ m, ∀ θ, ‖iteratedDeriv n f θ‖ ≤ A)
    (ha : Jets m L B τ T β S a) {t : ℝ} (ht : t ∈ Icc τ T) (hb : 0 < β t)
    {p : Vec3 × ℝ} (hx : label L p ∈ S) {j : ℕ} (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun q : Vec3 × ℝ => f q.2 • a t (label L q)) p‖ ≤
      β t * (2^m * A * B) := by
  let P := ContinuousLinearMap.snd ℝ Vec3 ℝ
  have hp : ‖label L‖ ≤ L⁻¹ := by
    rw [label, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
    exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le _ _ _)
  have he (n : ℕ) (hn : n ≤ m) : ‖iteratedFDeriv ℝ n (f ∘ P) p‖ ≤ A := by
    refine (pull P cf p n (ContinuousLinearMap.norm_snd_le _ _ _)).trans ?_
    rw [one_pow, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hf n hn _
  have hs (n : ℕ) (hn : n ≤ m) :
      ‖iteratedFDeriv ℝ n (a t ∘ label L) p‖ ≤ B * β t := by
    refine (pull (label L) (ha.smooth t ht) p n hp).trans
      ((mul_le_mul_of_nonneg_right (ha.bound t ht _ hx n hn) (by positivity)).trans ?_)
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hL.ne', one_pow, mul_one]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ P) p‖ *
        ‖iteratedFDeriv ℝ (j-i) (a t ∘ label L) p‖ :=
      norm_iteratedFDeriv_smul_le (cf.comp P.contDiff)
        ((ha.smooth t ht).comp (label L).contDiff) p (by simp)
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * (B * β t) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (he i (hij.trans hj)) (Nat.cast_nonneg _))
        (hs _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^j * A * (B * β t) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ (2 : ℝ)^m * A * (B * β t) := by gcongr; norm_num
    _ = _ := by ring

/-- The gate to the ABC mixed-word theorem. No extension of the weighted
jet bound outside the selected packet is required. -/
theorem seminorm {u : HierarchyTwistedProfile T k E}
    (hT : 0 < T) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hβ : ContinuousOn β (Icc τ T))
    (hpos : ∀ t ∈ Icc τ T, 0 < β t) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (cf : ContDiff ℝ ∞ f) (hf : ∀ n ≤ m, ∀ θ, ‖iteratedDeriv n f θ‖ ≤ A)
    (ha : Jets m L B τ T β S a)
    (onPacket : ∀ t ∈ Icc τ T, ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∀ θ, val u t y θ = f θ • a t y)
    (offPacket : ∀ t ∈ Icc τ T, ∀ x ∉ S, ∀ᶠ y in 𝓝 x, ∀ θ, val u t y θ = 0) :
    amplitudeSeminorm False L⁻¹ 1 m hT hτ hτT β hβ hpos u ≤ modPrice m * A * B := by
  refine (amplitudeSeminorm_le_of_scaledJetBound hT hτ hτT hβ hpos
    (inv_ne_zero hL.ne') one_ne_zero (B := 2^m * A * B) (by positivity) ?_).trans ?_
  · intro t ht j hj p
    have hb := hpos t ht
    change ‖iteratedFDeriv ℝ j (scaledPhaseProfile L⁻¹ 1 (val u t)) p‖ ≤ _
    by_cases hx : label L p ∈ S
    · have he : scaledPhaseProfile L⁻¹ 1 (val u t) =ᶠ[𝓝 p]
          fun q => f q.2 • a t (label L q) := by
        filter_upwards [((label L).continuous.tendsto p).eventually
          (onPacket t ht _ hx)] with q hq
        change val u t (label L q) (1 * q.2) = _
        rw [one_mul, hq]
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
      exact product hL hA hB cf hf ha ht hb hx hj
    have he : scaledPhaseProfile L⁻¹ 1 (val u t) =ᶠ[𝓝 p] (0 : Vec3 × ℝ → E) := by
      filter_upwards [((label L).continuous.tendsto p).eventually
        (offPacket t ht _ hx)] with q hq
      exact hq (1 * q.2)
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity
  · unfold modPrice count
    exact le_of_eq (by ring)

variable {K H D h : ℝ} {U : Velocity} {X : ℝ → Velocity}
  {ι : Type*} [Fintype ι] {c : Cover ι} {i : ι}
  {s : Series T L K H U X k}
variable (p : s.Scheme c τ h D)

private theorem split {u v : HierarchyTwistedProfile T k E}
    (hoff : ∀ t ∈ Icc 0 T, ∀ x ∉ c.S i, ∀ θ, val u t x θ = 0)
    (hon : ∀ t ∈ Icc 0 T, ∀ x ∉ c.others i, ∀ θ, val v t x θ = val u t x θ)
    (hm : ∀ t ∈ Icc 0 T, ∀ x θ, val v t x θ = f θ • a t x)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (cf : ContDiff ℝ ∞ f) (hf : ∀ n ≤ m, ∀ θ, ‖iteratedDeriv n f θ‖ ≤ A)
    (ha : Jets m L B τ T (p.β i) (c.S i) a) :
    amplitudeSeminorm False L⁻¹ 1 m s.d.bg.pos p.active.start p.active.stop.le
      (p.β i) (p.cont i) (p.pos i) u ≤ modPrice m * A * B := by
  refine seminorm _ _ _ _ _ (zero_lt_one.trans_le s.d.bg.freq) hA hB cf hf ha ?_ ?_
  · intro t ht x hx
    have ht' : t ∈ Icc 0 T := ⟨p.active.start.trans ht.1,ht.2⟩
    filter_upwards [(c.closed_others i).isOpen_compl.eventually_mem
      (c.exclusive i hx)] with y hy
    exact fun θ => (hon t ht' y hy θ).symm.trans (hm t ht' y θ)
  intro t ht x hx
  filter_upwards [(c.closed i).isOpen_compl.eventually_mem hx] with y hy
  exact hoff t ⟨p.active.start.trans ht.1,ht.2⟩ y hy

/-- Applies both to the leading velocity and to its startup force. -/
theorem piece {a : Velocity} {u v : VP T k} (hu : c.Piece i v u)
    (hm : ∀ t ∈ Icc 0 T, ∀ x θ, val v t x θ = f θ • a t x)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (cf : ContDiff ℝ ∞ f) (hf : ∀ n ≤ m, ∀ θ, ‖iteratedDeriv n f θ‖ ≤ A)
    (ha : Jets m L B τ T (p.β i) (c.S i) a) :
    s.W (p.win i) m u ≤ modPrice m * A * B := by
  refine split p (u := u) ?_ ?_ hm hA hB cf hf ha
  · intro t ht x hx θ
    exact hu.1 (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inr hx⟩
  intro t ht x hx θ
  exact sub_eq_zero.mp (hu.2 (x := (t,x,θ)) ⟨⟨ht,mem_univ _⟩,.inr hx⟩)

/-- The pressure is the actual scalar piece, cut out of the selected series. -/
theorem pressure {a : ℝ → Vec3 → ℝ}
    (hm : ∀ t ∈ Icc 0 T, ∀ x θ, val (s.u.p 1) t x θ = f θ • a t x)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (cf : ContDiff ℝ ∞ f) (hf : ∀ n ≤ m, ∀ θ, ‖iteratedDeriv n f θ‖ ≤ A)
    (ha : Jets m L B τ T (p.β i) (c.S i) a) :
    p.P i m (s.leadP c p.active i) ≤ modPrice m * A * B := by
  refine split p (u := s.leadP c p.active i) ?_ ?_ hm hA hB cf hf ha
  · intro t _ x hx θ
    exact c.off_pressure i hx _ t θ
  intro t ht x hx θ
  rw [s.leading.2.1]
  change val s.seed.p t x θ = c.pressurePart i s.seed.p (t,x,θ)
  by_cases hy : x ∈ c.S i
  · exact (c.on_pressure i hy _ _ _).symm
  rw [c.off_pressure i hy]
  refine s.supported_pressure c p.active t ht x θ ?_
  intro h'
  obtain ⟨j,hj⟩ := mem_iUnion.mp h'
  by_cases e : i = j
  · exact hy (e.symm ▸ hj)
  exact hx (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)

theorem Jets.mono {C : ℝ} (ha : Jets m L B τ T β S a) (hL : 0 ≤ L)
    (hb : ∀ t ∈ Icc τ T, 0 < β t) (h : B ≤ C) : Jets m L C τ T β S a := by
  refine ⟨ha.smooth,fun t ht x hx n hn => (ha.bound t ht x hx n hn).trans ?_⟩
  have := hb t ht
  gcongr

/-- A time switch or its derivative costs no additional powers of L. -/
theorem Jets.smul {χ : ℝ → ℝ} {C : ℝ} (ha : Jets m L B τ T β S a)
    (hχ : ∀ t ∈ Icc τ T, ‖χ t‖ ≤ C) :
    Jets m L (C * B) τ T β S (fun t x => χ t • a t x) := by
  refine ⟨fun t ht => contDiff_const.smul (ha.smooth t ht),?_⟩
  intro t ht x hx n hn
  rw [iteratedFDeriv_const_smul_apply' ((ha.smooth t ht).contDiffAt.of_le (by simp)),
    norm_smul, mul_assoc C, mul_assoc C]
  exact mul_le_mul (hχ t ht) (ha.bound t ht x hx n hn) (norm_nonneg _)
    ((norm_nonneg _).trans (hχ t ht))

open Branch.Polarization

structure WaveJets (w : Wave) (m : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  velocity : ∀ n ≤ m, ∀ θ, ‖iteratedDeriv n w.f θ‖ ≤ A
  pressure : ∀ n ≤ m, ∀ θ, ‖iteratedDeriv n w.F θ‖ ≤ A

theorem carrier {M : ℝ} (hm : 1 ≤ M) (hk : M ≤ K) (m : ℕ) :
    WaveJets (Carrier.wave hm) m (Carrier.price m K) :=
  ⟨zero_le_one.trans (Carrier.one_le_price m (hm.trans hk)),
   fun _ hj => Carrier.velocity_jet hm hk hj,fun _ hj => Carrier.pressure_jet hm hk hj⟩

theorem growth (m : ℕ) {b : ℝ → ℝ} (hb : PolyGrowth b) :
    PolyGrowth (fun K => modPrice m * Carrier.price m K * b K) :=
  ((PolyGrowth.const (modPrice m)).mul (Carrier.growth m)).mul hb

/-- The modulation identities are those returned by the launch, in their
original order. The same constant B bounds both velocity factors after
removing h and the pressure factor after removing h². -/
theorem seed {s : Series T L K H U X 0} (p : s.Scheme c τ h D)
    {d : Frame T L K H U X 0} {V : Velocity} {χ : ℝ → ℝ} {w : Wave}
    (e : s.d = d)
    (hn : ∀ t ∈ Icc 0 T, ∀ x, ⟪d.osc.covector t x,V t x⟫_ℝ = 0)
    (hv : ∀ t ∈ Icc 0 T, ∀ x θ, val (s.u.V 1) t x θ = w.f θ • χ t • V t x)
    (hq : ∀ t ∈ Icc 0 T, ∀ x θ, val (s.u.p 1) t x θ =
      w.F θ • scalar d (fun z y => χ z • V z y) t x)
    (hj : ∀ t ∈ Icc 0 T, ∀ x θ, val s.startup t x θ = w.f θ • deriv χ t • V t x)
    (hw : WaveJets w (order s.N 1) A) (hB : 0 ≤ B)
    (sv : ∀ i, Jets (order s.N 1) L (B * h) τ T (p.β i) (c.S i)
      (fun z y => χ z • V z y))
    (sa : ∀ i, Jets (order s.N 1) L (B * h) τ T (p.β i) (c.S i)
      (fun z y => deriv χ z • V z y))
    (sq : ∀ i, Jets (order s.N 1) L (B * h^2) τ T (p.β i) (c.S i)
      (scalar d (fun z y => χ z • V z y)))
    (hcost : modPrice (order s.N 1) * A * B ≤ D) :
    p.Seed ∧ p.SeedPressure := by
  have hh := p.parent.pos
  have hvb : modPrice (order s.N 1) * A * (B * h) ≤ D * amp L h 1 := by
    rw [← mul_assoc]
    simpa [amp,weight] using mul_le_mul_of_nonneg_right hcost hh.le
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t ht x θ
    change ⟪s.d.κ.val.val.val (t,x,0),val s.seed.V t x θ⟫_ℝ = 0
    rw [← s.leading.1, hv t ht, e, d.osc.covector_value _ ⟨ht,mem_univ _⟩,
      real_inner_smul_right, real_inner_smul_right, hn t ht, mul_zero, mul_zero]
  · intro i
    exact (piece p (s.leading_piece c p.active i) hv hw.nonneg (by positivity)
      w.smooth hw.velocity (sv i)).trans hvb
  · intro i
    exact (piece p (p.startup_piece i) hj hw.nonneg (by positivity)
      w.smooth hw.velocity (sa i)).trans hvb
  intro i
  refine (mul_le_mul_of_nonneg_left
    (pressure p hq hw.nonneg (by positivity) w.primitive hw.pressure (sq i))
    (inv_nonneg.mpr hh.le)).trans ?_
  calc
    _ = modPrice (order s.N 1) * A * B * h := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost hh.le

end
end FractalPaper.Control.Seed
