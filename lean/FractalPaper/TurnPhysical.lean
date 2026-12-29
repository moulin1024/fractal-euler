import FractalPaper.ConeBridge

/-! Transfer failure of spatial Hölder control to physical time.
Each witness keeps its two spatial locations and its common time. -/
open Set TorusEuler
open NormedSpace (normalize normalize_smul_of_pos)

namespace FractalPaper

/-- Choose a radius admissible for both clocks. No restriction on the
size of the positive time scale is needed. -/
theorem NoSpatialHolder.physical {E : Type*} [PseudoMetricSpace E] {f : ℝ → Vec3 → E}
    {T l : ℝ} {Y : Set Vec3} (h : NoSpatialHolder f T Y) (hl : 0 < l) :
    NoSpatialHolder (fun s => f (s/l)) (l*T) Y := by
  intro y hy β hβ C hC r hr
  obtain ⟨t,ht,near,x,hx,z,hz,gap⟩ :=
    h y hy β hβ C hC (min r (r/l)) (lt_min hr (div_pos hr hl))
  refine ⟨l*t,⟨mul_nonneg hl.le ht.1,mul_lt_mul_of_pos_left ht.2 hl⟩,?_,
    x,Metric.ball_subset_ball (min_le_left _ _) hx,
    z,Metric.ball_subset_ball (min_le_left _ _) hz,?_⟩
  · have close := (sub_lt_comm.mp near).trans_le (min_le_right _ _)
    have scaled := (lt_div_iff₀' hl).mp close
    rw [mul_sub] at scaled
    exact sub_lt_comm.mp scaled
  · simpa only [mul_div_cancel_left₀ _ hl.ne'] using gap

namespace Bands.Sample

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
    (s : Sample p₀ W w z D n)

/-- Normalization cancels the positive inverse amplitude in both
the derivative and its curl. The terminal image is unchanged. -/
theorem physical_noSpatialHolder
    (grad : NoSpatialHolder (fun t x => normalize (fderiv ℝ (s.h.velocity t) x))
      s.t (s.h.flow s.t '' s.h.labels))
    (vort : NoSpatialHolder (fun t x => normalize (curl (s.h.velocity t) x))
      s.t (s.h.flow s.t '' s.h.labels)) :
    NoSpatialHolder (fun t x => normalize (fderiv ℝ (s.U t) x))
      s.duration (s.X s.duration '' s.labels) ∧
    NoSpatialHolder (fun t x => normalize (curl (s.U t) x))
      s.duration (s.X s.duration '' s.labels) := by
  rw [s.final_map]
  simpa only [labels,duration,U,curl,physicalVelocity_deriv,curlOfDerivative_smul,
    normalize_smul_of_pos (inv_pos.mpr s.positive)] using
      And.intro (grad.physical s.positive) (vort.physical s.positive)

end Bands.Sample
end FractalPaper
