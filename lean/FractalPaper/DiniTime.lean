import FractalPaper.DiniClosure

/-! The physical time change distorts space-time distance by at most
a fixed factor. This only changes the constants and cutoff in a
logarithmic modulus. -/
open Set TorusEuler
open NormedSpace (normalize normalize_smul_of_pos)

namespace FractalPaper

/-- A Lipschitz change of the source variables preserves all logarithmic
exponents. Taking the cutoff small absorbs the additive logarithmic loss. -/
theorem LogModulus.pullback {E F B : Type*} [PseudoMetricSpace E] [MetricSpace F]
    [PseudoMetricSpace B] {S : Set E} {g : E → F} {f : F → B}
    (hf : LogModulus f (g '' S)) {K : ℝ} (pos : 0 < K)
    (bound : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ K * dist x y) :
    LogModulus (fun x => f (g x)) S := by
  intro m hm
  obtain ⟨C,hC,r,hr,est⟩ := hf m hm
  refine ⟨C * (1/2:ℝ)^(-m),by positivity,
    min r (min (r/K) (Real.exp (-(2 * Real.log K)))),⟨lt_min hr.1
      (lt_min (div_pos hr.1 pos) (Real.exp_pos _)),lt_of_le_of_lt (min_le_left _ _) hr.2⟩,?_⟩
  intro x hx y hy d near
  obtain ⟨dr,small⟩ := lt_min_iff.mp near
  obtain ⟨ds,dt⟩ := lt_min_iff.mp small
  have lp : 0 < Real.log (Real.exp 1 / dist x y) := by
    rw [Real.log_div (Real.exp_pos _).ne' d.ne',Real.log_exp]
    linarith only [Real.log_neg d (dr.trans hr.2)]
  rcases eq_or_ne (g x) (g y) with same | ne
  · simp only [same,dist_self]
    positivity
  have D := dist_pos.mpr ne
  have DK := bound x hx y hy
  have smallD := DK.trans_lt ((lt_div_iff₀' pos).mp ds)
  have lower : (1/2:ℝ) * Real.log (Real.exp 1 / dist x y) ≤
      Real.log (Real.exp 1 / dist (g x) (g y)) := by
    have le := Real.log_le_log D DK
    have cut := Real.log_le_log d dt.le
    rw [Real.log_exp] at cut
    rw [Real.log_mul pos.ne' d.ne'] at le
    rw [Real.log_div (Real.exp_pos _).ne' d.ne',Real.log_div (Real.exp_pos _).ne' D.ne',
      Real.log_exp]
    linarith only [le,cut]
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1 / 2) lp.le]
  exact (est _ (mem_image_of_mem g hx) _ (mem_image_of_mem g hy) D smallD).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      lower (neg_nonpos.mpr hm.le)) hC.le)

/-- Convert a physical point to the internal clock without changing space. -/
noncomputable def physicalChart (l : ℝ) (z : ℝ × Vec3) := (z.1 / l,z.2)

variable {l : ℝ} {S : Set (ℝ × Vec3)}

theorem physicalChart_dist (hl : 0 < l) (x y : ℝ × Vec3) :
    dist (physicalChart l x) (physicalChart l y) ≤ max l⁻¹ 1 * dist x y := by
  simp only [physicalChart,Prod.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos hl]
  refine max_le ?_ ((le_max_right _ _).trans (le_mul_of_one_le_left
    (le_trans dist_nonneg (le_max_right _ _)) (le_max_right _ _)))
  rw [div_eq_inv_mul]
  exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (abs_nonneg _)
    (zero_le_one.trans (le_max_right _ _))

theorem LogModulus.physical_chart {B : Type*} [PseudoMetricSpace B] {f : ℝ × Vec3 → B}
    (hf : LogModulus f (physicalChart l '' S)) (hl : 0 < l) :
    LogModulus (fun z => f (physicalChart l z)) S :=
  hf.pullback (lt_max_of_lt_right one_pos) (fun x _ y _ => physicalChart_dist hl x y)

variable {G : ℝ × Vec3 → Vec3 →L[ℝ] Vec3}

theorem LogModulus.physical_normalize
    (hp : LogModulus (fun z => normalize (G z)) (physicalChart l '' S)) (hl : 0 < l) :
    LogModulus (fun z => normalize (l⁻¹ • G (physicalChart l z))) S := by
  simpa only [normalize_smul_of_pos (inv_pos.mpr hl)] using hp.physical_chart hl

theorem LogModulus.physical_inverse
    (hj : LogModulus (fun z => ‖G z‖⁻¹) (physicalChart l '' S)) (hl : 0 < l) :
    LogModulus (fun z => ‖l⁻¹ • G (physicalChart l z)‖⁻¹) S := by
  apply (hj.physical_chart hl).of_dist_le hl
  intro x _ y _
  simp only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hl.le),
    mul_inv,inv_inv,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hl]
  exact le_rfl

theorem physicalChart_slab (hl : 0 < l) (T : ℝ) (U : Set (ℝ × Vec3)) :
    physicalChart l '' (physicalChart l ⁻¹' U ∩ (Ico 0 (l*T) ×ˢ univ)) =
      U ∩ (Ico 0 T ×ˢ univ) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨hx.1,physicalTime_mem hl hx.2.1,mem_univ _⟩
  · intro hz
    have eq : physicalChart l (l*z.1,z.2) = z := by
      rw [physicalChart,mul_div_cancel_left₀ _ hl.ne']
    refine ⟨(l*z.1,z.2),⟨?_,⟨mul_nonneg hl.le hz.2.1.1,mul_lt_mul_of_pos_left hz.2.1.2 hl⟩,
      mem_univ _⟩,eq⟩
    rw [mem_preimage,eq]
    exact hz.1

namespace Bands.Sample

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}
    (s : Sample p₀ W w z D n)

local notation "G₀" => (fun b : ℝ × Vec3 => fderiv ℝ (s.h.velocity (Prod.fst b)) (Prod.snd b))
local notation "G₁" => (fun b : ℝ × Vec3 => fderiv ℝ (s.U (Prod.fst b)) (Prod.snd b))

theorem physical_normalize (hp : LogModulus (fun b => normalize (G₀ b))
    (physicalChart s.factor '' S)) :
    LogModulus (fun b => normalize (G₁ b)) S := by
  simpa only [U,physicalVelocity_deriv,physicalChart] using hp.physical_normalize s.positive

theorem physical_inverse (hj : LogModulus (fun b => ‖G₀ b‖⁻¹)
    (physicalChart s.factor '' S)) :
    LogModulus (fun b => ‖G₁ b‖⁻¹) S := by
  simpa only [U,physicalVelocity_deriv,physicalChart] using hj.physical_inverse s.positive

variable {O : Set (ℝ × Vec3)}
local notation "V₀" => O ∩ Set.prod (Ico 0 s.t) (univ : Set Vec3)

/-- The same preimage neighborhood serves for both estimates and every
logarithmic exponent, with exactly the original spatial labels. -/
theorem physical_interior (ho : IsOpen O)
    (covers : {s.t} ×ˢ (s.h.flow s.t '' s.h.labels) ⊆ O)
    (hp : LogModulus (fun b => normalize (G₀ b)) V₀)
    (hj : LogModulus (fun b => ‖G₀ b‖⁻¹) V₀) :
    ∃ U : Set (ℝ × Vec3), IsOpen U ∧ {s.duration} ×ˢ (s.X s.duration '' s.labels) ⊆ U ∧
      LogModulus (fun b => normalize (G₁ b)) (U ∩ (Ico 0 s.duration ×ˢ univ)) ∧
      LogModulus (fun b => ‖G₁ b‖⁻¹) (U ∩ (Ico 0 s.duration ×ˢ univ)) := by
  have chart : Continuous (physicalChart s.factor) :=
    (continuous_fst.div_const _).prodMk continuous_snd
  refine ⟨physicalChart s.factor ⁻¹' O,ho.preimage chart,?_,s.physical_normalize ?_,
    s.physical_inverse ?_⟩
  · rw [s.final_map]
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = s.duration at ht
    apply covers
    exact ⟨show t/s.factor = s.t by rw [ht,duration,mul_div_cancel_left₀ _ s.positive.ne'],hy⟩
  · rwa [duration,physicalChart_slab s.positive]
  · rwa [duration,physicalChart_slab s.positive]

/-- Internal-time estimates on the half-open slab give the physical
modulus all the way to the terminal slice. -/
theorem neighborhoodModulus_of_internal (ho : IsOpen O)
    (covers : {s.t} ×ˢ (s.h.flow s.t '' s.h.labels) ⊆ O)
    (hp : LogModulus (fun b => normalize (G₀ b)) V₀)
    (hj : LogModulus (fun b => ‖G₀ b‖⁻¹) V₀) :
    NeighborhoodModulus s.U s.duration (s.X s.duration '' s.labels) s.A s.K := by
  obtain ⟨U,op,mem,P,J⟩ := s.physical_interior ho covers hp hj
  exact s.neighborhoodModulus_of_logs op mem P J

end Bands.Sample
end FractalPaper
