import FractalPaper.TransverseTime
import FractalPaper.BranchGeometry

/-! Material derivatives of every oscillatory correction. Use the
pressure primitive from the preceding packet solve, including the
switch at level one. The source and pressure are never taken from
different solutions. -/

open Set TorusEuler HierarchyTwistedProfile
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Branch
noncomputable section
open Endpoint StepTail
set_option maxHeartbeats 1000000
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
variable {ι : Type*} [Fintype ι] {τ h D : ℝ} {n : ℕ}

namespace Series.Scheme
variable {s : Series T L K H U X k} {c : Cover ι}
variable (p : s.Scheme c τ h D) [Nonempty ι]

theorem previous (b : p.Seed) (hp : p.SeedPressure) (hn : n ∈ Finset.Icc 2 s.N) (i : ι) :
    ∃ q : SP T k, c.Piece i (s.relay n)
      (s.d.op.material (p.curl n i) + s.d.op.labelGrad q) ∧
      h⁻¹ * p.P i (order s.N (n-1)) q ≤ p.budget * amp L h (n-1) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  by_cases hh : n = 2
  · subst n
    refine ⟨s.leadP c p.active i,?_,(hp i).trans ?_⟩
    · have eq := (p.vp 1 i).unique (s.leading_piece c p.active i)
      change c.Piece i (s.relay 2)
        (s.d.op.material (s.d.solvers.complete (p.v 1 i)) + _)
      rw [eq]
      exact s.leading_relay_piece c p.active i
    · have hd : D ≤ p.budget :=
        (price_mono s.N s.d.bg.size p.nonneg).1 (Nat.zero_le s.N)
      change D * h ≤ p.budget * amp L h 1
      simpa only [amp,weight,Nat.sub_self,mul_zero,pow_zero,pow_one,mul_one] using
        mul_le_mul_of_nonneg_right hd p.parent.pos.le
  have hj : n-1 ∈ Finset.Icc 2 s.N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have l := p.uniform_level b (Finset.mem_Icc.mpr ⟨by omega,by omega⟩ :
    n-1 ∈ Finset.Icc 1 s.N)
  refine ⟨_,?_,l.pressure hj i⟩
  rw [curl,p.eq_wave hj i]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using s.relay_piece c p.active hj i

def dtCost (r : ℕ) (D B : ℝ) :=
  D*B + (relayCost r D * (B+B) + count r * (3*(2^r * D * B)) +
    D * (relayCost (r+1) D * B))

/-- The extra three fields are background matrix norms. -/
def TimeMatrices : Prop :=
  ∀ r ≤ order s.N 1, s.timeCost r s.timeCoeffs.velocity +
    s.timeCost r s.timeCoeffs.source ≤ D ∧ s.timeCost r s.d.M ≤ D

theorem corrections (b : p.Seed) (hp : p.SeedPressure)
    (ht : TimeMatrices (s := s) (D := D)) (hn : n ∈ Finset.Icc 2 s.N) (i : ι) :
    s.W (p.win i) (order s.N n) (s.dt (p.y n i)) ≤
      dtCost (order s.N n) D p.budget * amp L h n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  have hh := p.parent.pos
  have hL := s.d.bg.freq
  have hl' := zero_le_one.trans hL
  have hd : D ≤ p.budget := (price_mono s.N s.d.bg.size p.nonneg).1 (Nat.zero_le s.N)
  have hD := p.nonneg
  have hB := p.budget_nonneg
  let r := order s.N n
  have hr : r + 1 ≤ order s.N (n-1) := by unfold r order; omega
  obtain ⟨h₁,h₂⟩ := ht r (by unfold r order; omega)
  have prev := p.uniform_level b (Finset.mem_Icc.mpr ⟨by omega,by omega⟩ :
    n-1 ∈ Finset.Icc 1 s.N)
  have cur := p.uniform_level b (Finset.mem_Icc.mpr ⟨by omega,hu⟩ : n ∈ Finset.Icc 1 s.N)
  obtain ⟨q,hq,hq'⟩ := p.previous b hp hn i
  obtain ⟨g,hg,hg'⟩ := p.relay_bound b hn hd prev i
  have hP := (amplitudeSeminorm_mono_order False L⁻¹ 1 hr s.d.bg.pos p.active.start
    p.active.stop.le (p.β i) (p.cont i) (p.pos i) q).trans ((inv_mul_le_iff₀ hh).mp hq')
  have ha := amp_nonneg hL hh n
  have h₃ : (D*L)*p.P i (r+1) q ≤ D*p.budget * amp L h n := by
    refine (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ D*L)).trans ?_
    have loss := (relay_loss (L := L) (h := h) hl).le.trans (slow_le hL hh n)
    convert mul_le_mul_of_nonneg_left loss (by positivity : 0 ≤ D*p.budget) using 1
    ring
  have h₄ := mul_le_mul h₂ (p.curl_bound hn hB prev i) (apply_nonneg _ _) hD
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2:ℝ)^r)) (by norm_num : (0:ℝ) ≤ 3))
    (count_nonneg r)
  rw [← mul_assoc ((2:ℝ)^r) (D*L)] at h₅
  have h₆ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hB ha)
  rw [hg.unique hq] at hg'
  refine (p.time_y hn cur i q).trans ?_
  exact (add_le_add h₆ (add_le_add (add_le_add hg' h₅) h₄)).trans_eq (by
    change D * (p.budget * amp L h n) + (relayCost r D * (p.budget+p.budget) * amp L h n +
      count r * (3*(2^r*(D*p.budget * amp L h n))) +
      D*(relayCost (r+1) D*p.budget*amp L h n)) = dtCost r D p.budget * amp L h n
    unfold dtCost
    ring)

open Transverse Polarization
local notation "I(" T ")" => Icc (0 : ℝ) T

/- Differentiate the very first packet from the launch equation.
The activation force is retained, including on the switch interval. -/
variable {s₀ : Series T L K H U X 0} (p₀ : s₀.Scheme c τ h D)

omit [Nonempty ι] in
theorem first_ode {A J : Velocity} {w : Wave} (a : Polarized s₀.d A J)
    (hv : ∀ t ∈ I(T), ∀ x θ, val (s₀.u.V 1) t x θ = w.f θ • A t x)
    (hs : ∀ t ∈ I(T), ∀ x θ, val s₀.startup t x θ = w.f θ • J t x) (i : ι) :
    s₀.dt (s₀.leadV c p₀.active i) =
      applyField s₀.timeCoeffs.velocity (s₀.leadV c p₀.active i) + s₀.leadF c p₀.active i := by
  let V := s₀.leadV c p₀.active i
  let F := s₀.leadF c p₀.active i
  apply HierarchyTwistedProfile.ext
  rintro ⟨t,x,θ⟩ hx
  change (timeDerivative s₀.d.bg.pos V).val.val.val (t,x,θ) =
    (applyField s₀.timeCoeffs.velocity V).val.val.val (t,x,θ) + val F t x θ
  rw [timeDerivative_apply _ _ hx.1,applyField_eval _ _ hx,s₀.timeCoeffs.velocity_value t hx.1]
  have pc := p₀.startup_piece i
  by_cases hx' : x ∈ c.S i
  · have e (u) (hu : u ∈ I(T)) : V.val.val.val (u,x,θ) = w.f θ • A u x := by
      exact (c.on_label i hx' s₀.seed.V u θ).trans (by
        rw [← s₀.leading.1]
        exact hv _ hu _ _)
    have h₀ : val s₀.startup t x θ - val F t x θ = 0 :=
      pc.2 (x := (t,x,θ)) ⟨hx,.inr (c.exclusive i hx')⟩
    have dh := ((a.equation t hx.1 x).const_smul (w.f θ)).derivWithin
      (uniqueDiffOn_Icc s₀.d.bg.pos t hx.1)
    change derivWithin (fun u => w.f θ • A u x) I(T) t = _ at dh
    have he : derivWithin (fun u => V.val.val.val (u,x,θ)) I(T) t =
        derivWithin (fun u => w.f θ • A u x) I(T) t :=
      derivWithin_congr e (e t hx.1)
    rw [he,dh,← sub_eq_zero.mp h₀,hs t hx.1,e t hx.1,map_smul,smul_add]
  · have e (u) : V.val.val.val (u,x,θ) = 0 := c.off_label i hx' _ u θ
    have he : val F t x θ = 0 := pc.1 (x := (t,x,θ)) ⟨hx,.inr hx'⟩
    simp only [e,he,map_zero,add_zero]
    exact (hasDerivWithinAt_const _ _ (0 : Vec3)).derivWithin
      (uniqueDiffOn_Icc s₀.d.bg.pos t hx.1)

def atOrder (N n : ℕ) (D B : ℝ) :=
  if n = 1 then D*D+D else dtCost (order N n) D B

theorem material_all (b : p₀.Seed) (hp : p₀.SeedPressure)
    (ht : TimeMatrices (s := s₀) (D := D)) {A J : Velocity} {w : Wave}
    (a : Polarized s₀.d A J)
    (hv : ∀ t ∈ I(T), ∀ x θ, val (s₀.u.V 1) t x θ = w.f θ • A t x)
    (hs : ∀ t ∈ I(T), ∀ x θ, val s₀.startup t x θ = w.f θ • J t x)
    (hn : n ∈ Finset.Icc 1 s₀.N) (i : ι) :
    s₀.W (p₀.win i) (order s₀.N n) (s₀.dt (p₀.y n i)) ≤
      atOrder s₀.N n D p₀.budget * amp L h n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
  unfold atOrder
  split_ifs with h
  · subst n
    have eq : s₀.u.Y 1 = s₀.u.V 1 := by
      rw [HierarchyProfiles.Y, (s₀.zero (i := 1-1) (.inl rfl)).2.1, add_zero]
    have hy : p₀.y 1 i = s₀.leadV c p₀.active i :=
      (p₀.yp 1 i).unique (eq.symm ▸ s₀.leading_piece c p₀.active i)
    rw [hy,p₀.first_ode a hv hs i]
    have hC := (le_add_of_nonneg_right (s₀.timeCost_nonneg (order s₀.N 1)
      s₀.timeCoeffs.source)).trans (ht _ le_rfl).1
    rw [add_mul,mul_assoc]
    exact (map_add_le_add _ _ _).trans (add_le_add
      ((s₀.weighted_action _ _ _ _).trans
        (mul_le_mul hC (b.velocity i) (apply_nonneg _ _) p₀.nonneg)) (b.activation i))
  · exact p₀.corrections b hp ht (Finset.mem_Icc.mpr ⟨by omega,hu⟩) i

variable {ψ : Vec3 → ℝ} (σ : Symbol ψ) (f : ℕ → ℝ → ℝ)

def jointTime (N : ℕ) (K : ℝ) :=
  |costs σ f N K| + ∑ n ∈ Finset.Icc 1 N,
    |atOrder N n (f N K) (price N K (f N K) N)|

private theorem abs_poly {g : ℝ → ℝ} (hg : PolyGrowth g) : PolyGrowth (fun K => |g K|) := by
  obtain ⟨A,n,hA,h⟩ := hg
  exact ⟨A,n,hA,fun K hK => by rw [abs_abs]; exact h K hK⟩

theorem time_gate (hf : ∀ N, PolyGrowth (f N)) :
    Nonempty (GrowthGate (jointTime σ f)) := by
  apply exists_growth_gate
  intro N
  have hd := hf N
  have hb := price_growth N hd N
  have hdt (r : ℕ) : PolyGrowth (fun K => dtCost r (f N K) (price N K (f N K) N)) :=
    (hd.mul hb).add ((((relayCost_growth r hd).mul (hb.add hb)).add
      ((PolyGrowth.const (count r)).mul ((PolyGrowth.const 3).mul
        (((PolyGrowth.const (2^r)).mul hd).mul hb)))).add
        (hd.mul ((relayCost_growth (r+1) hd).mul hb)))
  have hat (n : ℕ) : PolyGrowth (fun K => atOrder N n (f N K) (price N K (f N K) N)) := by
    by_cases h : n = 1
    · simpa [atOrder,h] using (hd.mul hd).add hd
    · simpa [atOrder,h] using hdt (order N n)
  unfold jointTime
  apply (abs_poly (joint_growth σ hd N)).add
  generalize Finset.Icc 1 N = I
  induction I using Finset.induction_on with
  | empty => simpa using PolyGrowth.const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (abs_poly (hat i)).add ih

theorem time_gate_apply (G : GrowthGate (jointTime σ f)) {Q z : ℝ} {d r : ℕ}
    (hd : 400^3 ≤ d) (hr : r = d ∨ r = d+1) (hq : G.W d ≤ Q)
    (hz : 0 ≤ z) (hz' : z ≤ ((d:ℝ)*Q)^(1/3:ℝ)) :
    let L := Real.exp Q
    let Λ := Real.exp ((d:ℝ)*Q)
    let K := Real.exp (10*z)
    let N := 24*r
    let D := f N K
    Scale L Λ (Λ^(-(1/2:ℝ))) d r ∧
    totalCostAt σ N K D ≤ L^(1/10:ℝ) ∧
    Λ^(-(1/3:ℝ)) ≤ (Real.exp z)^(-100:ℝ) ∧
    ∀ n ∈ Finset.Icc 1 N, atOrder N n D (price N K D N) ≤ L^(1/10:ℝ) := by
  intro L Λ K N D
  have h := G.apply hr hq hz hz'
  let F (i : ℕ) := |atOrder N i D (price N K D N)|
  have hF (i : ℕ) (_ : i ∈ Finset.Icc 1 N) : 0 ≤ F i := abs_nonneg _
  change |totalCostAt σ N K D| + ∑ i ∈ Finset.Icc 1 N, F i ≤ L^(1/10:ℝ) at h
  refine ⟨G.scale hd hr hq, ?_, G.pressure (by omega) hq hz hz', ?_⟩
  · exact (le_abs_self _).trans ((le_add_of_nonneg_right (Finset.sum_nonneg hF)).trans h)
  · intro j hj
    exact (le_abs_self _).trans ((Finset.single_le_sum hF hj).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans h))

end Series.Scheme
end
end FractalPaper.Branch
