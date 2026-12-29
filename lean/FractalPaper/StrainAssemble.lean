import FractalPaper.StrainCentre
import FractalPaper.StrainInside
import FractalPaper.StrainSlab
import FractalPaper.PersistOsgood

/-! Every generation of a constructed solution satisfies the slab
estimates. The daughters are the packets of the next generation, and each
carries the constants of its parent. -/

open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology ContDiff

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Metric Handover Strain InnerProductSpace Parameters
variable {p₀ : ℕ} {u Hv t : ℝ} {W : ℕ → ℝ} {I : Labels}
    {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

local notation "q₀" => Real.log (p₀*u)

theorem cross_norm {k e : Vec3} (h : ⟪k,e⟫_ℝ = 0) : ‖cross3 k e‖ = ‖e‖*‖k‖ := by
  have h' : ⟪cross3 k e,cross3 k e⟫_ℝ = ⟪k,k⟫_ℝ * ⟪e,e⟫_ℝ - ⟪e,k⟫_ℝ * ⟪k,e⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,cross3,cross_dot_cross]
  rw [h,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by linarith only [h'])

namespace Realization
variable (h : Realization a Hv f t c)

include h in
theorem large (j : ℕ) : 1000000 ≤ q₀ :=
  ((h.seq j).stage.synced (Classical.choice (h.seq j).labels.populated)).large

/-- The maximal vorticity in normalized time. -/
def vortex (s : ℝ) := Persist.top (curl (h.velocity s))

/-- The maximal stretching in normalized time. -/
def tension (s : ℝ) := Persist.top (Persist.stretch (h.velocity s))

theorem smooth {s : ℝ} (hs : s ∈ Ico 0 t) : ContDiff ℝ ∞ (h.velocity s) :=
  h.evolution.euler.contDiff_velocity_slice hs

theorem vortex_ge {s : ℝ} (hs : s ∈ Ico 0 t) (y : Vec3) : ‖curl (h.velocity s) y‖ ≤ h.vortex s :=
  Persist.norm_le_top (Persist.curl_smooth (h.smooth hs)).continuous
    (spatiallyPeriodic_curl (h.evolution.euler.periodic_velocity s hs)) y

theorem tension_ge {s : ℝ} (hs : s ∈ Ico 0 t) (y : Vec3) :
    ‖Persist.stretch (h.velocity s) y‖ ≤ h.tension s :=
  Persist.norm_le_top (Persist.stretch_continuous (h.smooth hs))
    (Persist.stretch_periodic (h.smooth hs) (h.evolution.euler.periodic_velocity s hs)) y

omit h in
theorem attained {E : Type*} [NormedAddCommGroup E] {g : Vec3 → E} (hg : Continuous g) :
    ∃ y, Persist.top g = ‖g y‖ := by
  obtain ⟨z,_,e⟩ := (isCompact_centeredCell.image hg.norm).sSup_mem
    ⟨_,mem_image_of_mem _ (show (0 : Vec3) ∈ centeredCell by intro i; simp)⟩
  exact ⟨z,e.symm⟩

/-- The parent, the frozen amplitude and the constants of every daughter. -/
structure Lineage (j : ℕ) where
  par : (h.seq (j+1)).labels.Index → (h.seq j).labels.Index
  z : (h.seq (j+1)).labels.Index → ℝ → ℝ
  w : (h.seq (j+1)).labels.Index → ℝ → ℝ
  inside : ∀ v, ∀ s ∈ Icc 0 (T q₀ j), ∀ x ∈ (h.seq (j+1)).stage.packetAt v s,
    x ∈ (h.seq j).stage.packetAt (par v) s ∧ (h.seq j).stage.peakAt (par v) s x
  wave : ∀ v, Wave q₀ j ((h.seq j).stage.primary (par v)) ((h.seq j).stage.relative (par v))
    ((h.seq j).stage.matrix (par v)) ((h.seq j).stage.a (par v)) ((h.seq j).stage.k (par v))
    ((h.seq (j+1)).stage.a v) ((h.seq (j+1)).stage.k v) (z v) (w v)

theorem lineage (j : ℕ) : Nonempty (h.Lineage j) := by
  obtain ⟨par,hp⟩ := parent_map (h.play.2 j)
  have w (v : (h.seq (j+1)).labels.Index) := Strain.Passage.wave (hp v).2.1 (h.large j)
    ((h.seq j).stage.synced (par v)).bounds.1 ((h.seq j).stage.synced (par v)).bounds.2.1
    (relative_small (h.seq j) (par v)).2.1
  choose z w hw using w
  exact ⟨⟨par,z,w,fun v => (hp v).2.2,hw⟩⟩

namespace Lineage
variable {h} {j : ℕ} (l : h.Lineage j) (clock : Clock p₀ u t) {x : ℝ}

/-- The parameters of a daughter are those of its parent. -/
def b (v : (h.seq (j+1)).labels.Index) := (h.seq j).stage.primary (l.par v)
def κ (v : (h.seq (j+1)).labels.Index) := (h.seq j).stage.relative (l.par v)

/-- The speed of a daughter and its strength in terms of the final value. -/
def speed (v : (h.seq (j+1)).labels.Index) := transferSpeed (M q₀ j) (l.b v)
def power (v : (h.seq (j+1)).labels.Index) (x : ℝ) :=
  M q₀ (j+1)*(l.z v (l.speed v*x)/l.z v (l.speed v*lag q₀ j))
def pace (v : (h.seq (j+1)).labels.Index) (x : ℝ) :=
  l.speed v*frozenRate (l.κ v) (l.speed v*x) (l.w v (l.speed v*x)/l.z v (l.speed v*x))

/-- The strength of a daughter is its exact final value times the ratio of
the frozen amplitudes, up to the common relative error. -/
theorem strength_le (v : (h.seq (j+1)).labels.Index) (hx : x ∈ Icc 0 (lag q₀ j)) :
    let s := s q₀ j + x
    ‖(h.seq (j+1)).stage.a v s‖*‖(h.seq (j+1)).stage.k v s‖ ≤ (1+4*Strain.loss q₀ j)*l.power v x := by
  intro s
  let B := h.seq j
  have hm (y : ℝ) (hy : y ∈ Icc 0 (lag q₀ j)) : Parameters.s q₀ j + y ∈
      Icc (Parameters.s q₀ j) (Parameters.s q₀ (j+1)) := by
    unfold lag at hy
    exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have hc (y : ℝ) : Strain.clock B (l.par v) (Parameters.s q₀ j + y) = l.speed v*y := by
    unfold Strain.clock elapsed
    rw [add_sub_cancel_left,mul_comm]
    rfl
  have hl := lag_pos (h.large j) j
  have hΔ : lag q₀ j ∈ Icc 0 (lag q₀ j) := ⟨hl.le,le_rfl⟩
  obtain ⟨m₁,e₁⟩ := clock_mem B (l.par v) (hm x hx)
  obtain ⟨m₂,e₂⟩ := clock_mem B (l.par v) (hm _ hΔ)
  rw [hc] at m₁ e₁ m₂ e₂
  have st := (l.wave v).strength _ m₁
  have en := (l.wave v).strength _ m₂
  dsimp only at st en
  rw [e₁] at st
  have end' : Parameters.s q₀ j + lag q₀ j = Parameters.s q₀ (j+1) := by unfold lag; ring
  rw [e₂,end'] at en
  have hz₁ := (l.wave v).frozen.pos _ m₁
  have hz₂ := (l.wave v).frozen.pos _ m₂
  have hM : 0 < M q₀ j := Real.exp_pos _
  have node := ((h.seq (j+1)).stage.node v).terminal
  have loss₀ := loss_pos q₀ j
  have loss₁ := loss_small (h.large j) j
  obtain ⟨_,_,_,g₁⟩ := st
  obtain ⟨_,_,_,g₂⟩ := en
  rw [node] at g₂
  have up := (abs_le.mp g₁).2
  have low := (abs_le.mp g₂).1
  have p₁ := mul_pos hM hz₁
  have p₂ := mul_pos hM hz₂
  have u₁ : ‖(h.seq (j+1)).stage.a v s‖*‖(h.seq (j+1)).stage.k v s‖ ≤
      (1+Strain.loss q₀ j)*(M q₀ j*l.z v (l.speed v*x)) := by
    rw [← div_le_iff₀ p₁]
    linarith only [up]
  have u₂ : (1-Strain.loss q₀ j)*(M q₀ j*l.z v (l.speed v*lag q₀ j)) ≤ M q₀ (j+1) := by
    rw [← le_div_iff₀ p₂]
    linarith only [low]
  refine u₁.trans ?_
  have e : M q₀ j*l.z v (l.speed v*x) =
      M q₀ j*l.z v (l.speed v*lag q₀ j)*(l.z v (l.speed v*x)/l.z v (l.speed v*lag q₀ j)) := by
    field_simp
  let ϱ := l.z v (l.speed v*x)/l.z v (l.speed v*lag q₀ j)
  have hϱ : 0 < ϱ := div_pos hz₁ hz₂
  have u₃ : (1+Strain.loss q₀ j)*(M q₀ j*l.z v (l.speed v*lag q₀ j)) ≤
      (1+4*Strain.loss q₀ j)*M q₀ (j+1) := by
    have k₁ : 1+Strain.loss q₀ j ≤ (1+4*Strain.loss q₀ j)*(1-Strain.loss q₀ j) := by
      nlinarith only [loss₀,loss₁]
    refine (mul_le_mul_of_nonneg_right k₁ p₂.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left u₂ (by linarith only [loss₀])
  have := mul_le_mul_of_nonneg_right u₃ hϱ.le
  rw [e]
  unfold power
  linarith only [this]

include h in
theorem slab_time (hx : x ∈ Icc 0 (lag q₀ j)) :
    s q₀ j + x ∈ Icc (s q₀ j) (s q₀ (j+1)) ∧ s q₀ j + x ∈ Icc 0 (T q₀ j) := by
  have hq := h.large j
  have hs := (times hq j).1.trans (times hq j).2.1
  have hx' := hx.2
  unfold lag at hx'
  obtain ⟨_,h₁,h₂⟩ := nested hq j
  exact ⟨⟨by linarith only [hx.1],by linarith only [hx']⟩,add_nonneg hs hx.1,
    by linarith only [hx',h₁,h₂]⟩

include h clock in
theorem slab_open (hx : x ∈ Icc 0 (lag q₀ j)) : s q₀ j + x ∈ Ico 0 t := by
  have := slab_time (h := h) hx
  exact ⟨this.2.1,this.1.2.trans_lt (clock.bracket (j+1)).1⟩

include clock in
/-- The gradient of the limit, compared with the next stage. -/
theorem near (hx : x ∈ Icc 0 (lag q₀ j)) (y : Vec3) :
    ‖fderiv ℝ (h.velocity (s q₀ j + x)) y -
      fderiv ℝ ((h.seq (j+1)).stage.Y (s q₀ j + x)) ((2*π) • y)‖ ≤ 3 := by
  refine h.gradient_before clock (j+1) ⟨add_nonneg (h.turn_time clock j).1 hx.1,?_⟩ y
  have := hx.2
  unfold lag at this
  linarith only [this]

end Lineage

end Realization
end
end FractalPaper.Bands
