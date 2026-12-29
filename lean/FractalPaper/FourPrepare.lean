import FractalPaper.FourLocal
import FractalPaper.FourSites
import FractalPaper.FourDemand
import FractalPaper.FourObserver
import FractalPaper.FourMatrix

/-! Four transverse roots realized by smooth, periodic, solenoidal
corrections. The four values and the four full gradients are prescribed by
local corrections with disjoint supports. The wave equations only use the
derivative in the longitudinal directions. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Four
noncomputable section

set_option maxHeartbeats 850000

open Endpoint.Period

structure Prepared (w : Field) (z : Vec3) (b : Roots.Frame) (M r : ℝ) where
  Z : Fin 4 → Vec3
  e : Fin 4 → Vec3
  c : ℝ
  d : ℝ
  u : Field
  μ : ℝ
  scale : 0 < r
  small : r ≤ 1
  near : ∀ i, ‖Z i - z‖ ≤ 4*r
  sep : ∀ i j, i ≠ j → ∀ n, r ≤ ‖Z i - Z j + (2*π) • latticeVector n‖
  length : 0 < d
  unit : ∀ i, ‖e i‖ = 1
  ortho : ∀ i, ⟪e i,Roots.normal b r i⟫_ℝ = 0
  tilt : ∀ i, ‖e i-b 0‖ ≤ 4*r
  cost : Cost r M u
  jet : ∀ i, fderiv ℝ (w+u) (Z i) (e i) = c • e i + d • Roots.normal b r i
  values : ∀ i, i ≠ 3 → (w+u) (Z i) = w (Z i)
  shift : ∃ t : ℝ, |t| = r^2 ∧ (w+u) (Z 3) = w (Z 3) + t • b 1
  matrix : MatrixMargin b r ((w+u) ∘ Z) μ
  margin : 0 < μ
  projection : ∀ y : Vec3, ∃ i, μ * (1+‖y‖) ≤ |⟪Roots.normal b r i, (w+u) (Z i)+y⟫_ℝ|

variable {w : Field} {z : Vec3} {b : Roots.Frame} {M r : ℝ}

theorem Prepared.observer (p : Prepared w z b M r) (y : Vec3) :
    ∃ i, Observed p.μ (Roots.normal b r i) ((w+p.u) (p.Z i)) y :=
  observer_root p.margin (Roots.normal_unit b r) p.projection y

theorem prepare (hw : ContDiff ℝ ∞ w) (hd : ∀ x, divergence w x = 0) (z : Vec3) :
    ∃ (b : Roots.Frame) (M : ℝ), 0 < M ∧ ∀ᶠ N in atTop,
      Nonempty (Prepared w z b M (mesh N)) := by
  obtain ⟨b,A,hA,ask⟩ := demand hw hd z
  obtain ⟨C,hC,build⟩ := interpolate
  let a : Vec3 := EuclideanSpace.single 0 1
  have ha : ‖a‖ = 1 := by simp [a]
  refine ⟨b,C*A,by positivity,?_⟩
  filter_upwards [mesh_limit.eventually (gt_mem_nhds zero_lt_one)] with N hn
  let r := mesh N
  let Z := sites z a r
  have hr : 0 < r := mesh_pos N
  have hs : r ≤ 1 := (show r < 1 from hn).le
  obtain ⟨inside,sep⟩ := site_bounds ha z hr hs
  obtain ⟨e,c,d,T,pos,unit,orth,tilt,trace,shear,der⟩ := ask hr hs Z inside
  obtain ⟨t,ht,gap⟩ := Roots.fourth_velocity b r (w (Z 0)) (w (Z 3))
  let P (i : Fin 4) := if i=3 then t • b 1 else 0
  have size (i : Fin 4) : ‖P i‖ ≤ A*r^2 := by
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg r) hA)
    unfold P
    split
    · rw [norm_smul,b.norm_eq_one,mul_one,Real.norm_eq_abs,ht]
    · rw [norm_zero]
      exact sq_nonneg _
  have free (i : Fin 4) : LinearMap.trace ℝ Vec3 (T i - fderiv ℝ w (Z i)).toLinearMap = 0 := by
    change LinearMap.trace ℝ Vec3 ((T i).toLinearMap - (fderiv ℝ w (Z i)).toLinearMap) = 0
    rw [map_sub,trace,← divergence_eq_trace_fderiv,hd,sub_zero]
  obtain ⟨u,price,jet⟩ := build hr hs sep free size der
  have first (i : Fin 4) (hi : i ≠ 3) : (w+u) (Z i) = w (Z i) := by
    change w (Z i) + u (Z i) = _
    rw [(jet i).1,show P i = 0 by simp [P,hi],add_zero]
  have last : (w+u) (Z 3) = w (Z 3) + t • b 1 := by
    change w (Z 3) + u (Z 3) = _
    rw [(jet 3).1]
    rfl
  have jump : r^2 ≤ |⟪b 1, (w+u) (Z 3) - (w+u) (Z 0)⟫_ℝ| := by
    rwa [last,first 0 (by decide)]
  obtain ⟨μ,mat,hμ,hproj⟩ := matrix_projection (b := b) (w := (w+u) ∘ Z) hr jump
  refine ⟨⟨Z,e,c,d,u,μ,hr,hs,inside,sep,pos,unit,orth,tilt,price,?_,first,
    ⟨t,ht,last⟩,mat,hμ,hproj⟩⟩
  intro i
  rw [deriv_add hw price.smooth,Pi.add_apply,(jet i).2,add_sub_cancel,shear]

end
end FractalPaper.Four
