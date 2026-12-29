import FractalPaper.ControlChart

/-! One choice of coefficients for all packets, orders and series built
on the selected frame. In particular the choice precedes the seed. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

open Branch Period

variable {ι : Type*} {o : ι → Vec3} {τ h c M : ℝ} {κ a : ι → ℝ → Vec3}

structure Launch (L K H T : ℝ) (U : Velocity) (X : ℝ → Velocity) (k : Vec3)
    (o : ι → Vec3) (τ h ρ : ℝ) (κ a : ι → ℝ → Vec3) where
  b : Bumps L K ρ o
  d : Frame T L K H U X k
  i : Initial d Two
  prepared : Prepared b h (pull X o τ κ) i
  start : τ ∈ I(T)
  positive : 0 < h
  threshold : Distance.threshold ≤ K
  small : ρ ≤ (L*K^32)⁻¹
  waves : Waves U X o τ T K κ a
  peak : ∀ j t, t ∈ Icc τ T → ‖a j t‖ ≤ K

variable {ρ : ℝ}

theorem launch [Fintype ι] [Nonempty ι] (k : Vec3) (bg : Background T L K H U X)
    (hh : 0 < h) (hτ : τ ∈ I(T)) (hk : floorK ≤ K) (hc : c ∈ Icc (1:ℝ) 8)
    (sep : ∀ i j, i ≠ j → ∀ n, 12*radius c L K ≤ ‖o i - o j + latticeVector n‖)
    (w : Waves U X o τ T K κ a) (peak : ∀ j t, t ∈ Icc τ T → ‖a j t‖ ≤ K) :
    Nonempty (Launch L K H T U X k o τ h (radius c L K) κ a) := by
  obtain ⟨hp,hs,hi,hu⟩ := radius_bounds hc bg.freq hk
  obtain ⟨b⟩ := exists_bumps o (zero_lt_one.trans_le bg.freq) bg.size hp hs hi sep
  have he := left_mem_Icc.mpr hτ.2
  have hn (j) := pullback_bounds bg hτ (o j) (w.lower j τ he) (w.upper j τ he)
  obtain ⟨d,i,p⟩ := b.realize bg k hh (ν := pull X o τ κ)
    (fun j => (hn j).1) (fun j => (hn j).2)
  exact ⟨⟨b,d,i,p,hτ,hh,(le_max_right _ _).trans hk,hu,w,peak⟩⟩

abbrev paperChart (L K H T : ℝ) (U : Velocity) (X : ℝ → Velocity) (k : Vec3)
    (o : ι → Vec3) (τ h : ℝ) (κ a : ι → ℝ → Vec3) :=
  Launch L K H T (unit (2*π) U) (chartFlow (2*π) X) k (centers (2*π) o)
    τ h (radius (2*π) L K) κ a

/-- The nonzero period, the separation and the reference equations are
all in physical coordinates. The output uses the ABC unit chart. -/
theorem paper_launch [Fintype ι] [Nonempty ι] (k : Vec3) (bg : Input (2*π) T L (M^10) H U X)
    (hh : 0 < h) (hτ : τ ∈ I(T)) (hm : 2 ≤ M) (hk : floorK ≤ M^10)
    (sep : ∀ i j, i ≠ j → ∀ n, 12*(L*(M^10)^32)⁻¹ ≤
      ‖o i - o j + (2*π) • latticeVector n‖)
    (w : Waves U X o τ T (M^10) κ a) (amp : ∀ j t, t ∈ Icc τ T → ‖a j t‖ ≤ 4*M) :
    Nonempty (paperChart L (M^10) H T U X k o τ h κ a) := by
  have hc : 2*π ∈ Icc (1:ℝ) 8 := ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_lt_four]⟩
  have hp := zero_lt_one.trans_le hc.1
  exact launch k (chart_background bg hc.1) hh hτ hk hc (chart_sep hp sep)
    (w.chart hp) (fun j t ht => (amp j t ht).trans (peak_bound hm))

namespace Launch
variable (u : Launch L K H T U X k o τ h ρ κ a)

theorem controls (s : Series T L K H U X k) (e : s.d = u.d) :
    Nonempty (Family s u.b.c τ h (fun j t => ‖a j t‖) packetCost) ∧
    ∀ t ∈ I(T), ∀ x, X t 0 x ∈ ⋃ j, u.b.c.S j → ∃ ξ : Vec3, ∀ᶠ y in 𝓝 x,
      field X s.d.κ t y = (fderiv ℝ (X t 0) y).adjoint ξ := by
  obtain ⟨b,d,i,p,hτ,hh,hk,hr,w,peak⟩ := u
  change s.d = d at e
  subst d
  exact ⟨p.family (s := s) hh hτ hk hr w peak,p.frame (s := s)⟩

/-- Exact, unscaled center matching at every active time. -/
theorem center (j : ι) (t : ℝ) (ht : t ∈ Icc τ T) :
    h • u.d.osc.covector t (o j) = κ j t := by
  have w := u.waves
  have ref := reference_of_background u.d (o j) u.start.1 (w.covector j) (w.wave j)
    (w.orthogonal j) (w.lower j) (w.upper j) (w.pos j) (w.ratio j)
  refine match_pullback u.start.1 u.start.2 ref ?_ t ht
  rw [(u.prepared.germ j _ (u.b.center j)).self_of_nhds,smul_inv_smul₀ u.positive.ne']
  rfl

end Launch

end
end FractalPaper.Control
