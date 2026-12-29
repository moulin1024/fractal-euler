import FractalPaper.ControlGlue

/-! A periodic, quantitatively nondegenerate extension of the covectors.
The direction follows a great circle in each collar, independently of
the radial interpolation. Opposite directions cause no loss. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control
noncomputable section
open Endpoint

set_option maxHeartbeats 850000
local notation "I(" T ")" => Icc (0 : ℝ) T
variable {T L K H : ℝ} {U : Velocity} {X : ℝ → Velocity} {k : Vec3}

variable {ι : Type*} [Fintype ι] {ρ : ℝ} {o : ι → Vec3}
variable {ν : ι → Vec3} {a : ι → Arc} {h : ℝ}

def magCost (m : ℕ) (K : ℝ) := 1 + (K^2+1)*(BumpCost m*K^(32*m))

def turnCost (m : ℕ) (K : ℝ) := rotCost m (axisCost m (BumpCost m*K^(32*m)))

def headCost (m : ℕ) (K : ℝ) := 2^m * turnCost m K * 1

def vectorCost (m : ℕ) (K : ℝ) := 2^m * magCost m K * headCost m K

def initialCost (m : ℕ) (K : ℝ) := headCost m K + vectorCost m K + K^2

namespace Bumps
variable (b : Bumps L K ρ o)

def line (ν : ι → Vec3) (i : ι) (t : ℝ) := 1 + (‖ν i‖-1)*t

omit [Fintype ι] in
@[simp] theorem line_start (ν : ι → Vec3) (i : ι) : line ν i 0 = 1 := by simp [line]

def mag (ν : ι → Vec3) := b.paste 1 (line ν)

def axis (a : ι → Arc) := b.paste north (fun i => (a i).axis)

theorem axis_unit (a : ι → Arc) (x : Vec3) : ‖b.axis a x‖ = 1 := by
  obtain ⟨i,hi,_⟩ := b.paste_local (f := fun i => (a i).axis) (fun i => (a i).start) x
  rw [axis,hi.eq_of_nhds,Function.comp_apply,Arc.unit_axis]

theorem mag_low (hK : 1 ≤ K) (lo : ∀ i, 1 ≤ K^2*‖ν i‖) (x : Vec3) :
    1 ≤ K^2 * b.mag ν x := by
  obtain ⟨i,hi,_⟩ := b.paste_local (line_start ν) x
  rw [mag,hi.eq_of_nhds,Function.comp_apply,line]
  have h₁ := mul_le_mul_of_nonneg_right (lo i) (b.unit i x).1
  have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hK)
    (sub_nonneg.mpr (b.unit i x).2)
  linarith

theorem mag_pos (hK : 1 ≤ K) (lo : ∀ i, 1 ≤ K^2*‖ν i‖) (x : Vec3) :
    0 < b.mag ν x := pos_of_mul_pos_right (zero_lt_one.trans_le (b.mag_low hK lo x)) (sq_nonneg _)

theorem mag_jet (m : ℕ) (hl : 0 ≤ L) (up : ∀ i, ‖ν i‖ ≤ K^2) :
    ContDiff ℝ ∞ (b.mag ν) ∧ Weighted m L (magCost m K) (b.mag ν) := by
  apply b.paste_bounds (line_start ν)
  intro i
  have hw := b.weighted m i
  have c := (b.smooth i).const_smul (‖ν i‖-1)
  have he : ‖‖ν i‖-1‖ ≤ K^2+1 := by
    simpa using (norm_sub_le ‖ν i‖ (1 : ℝ)).trans
      (add_le_add (show ‖‖ν i‖‖ ≤ K^2 by simpa using up i) (by simp : ‖(1:ℝ)‖ ≤ 1))
  have hs := (hw.smul (b.smooth i) (‖ν i‖-1)).mono hl
    (mul_le_mul_of_nonneg_right he hw.nonneg)
  exact ⟨contDiff_const.add c,(wconst m hl (by simp : ‖(1:ℝ)‖ ≤ 1)).add hs contDiff_const c⟩

def rotation (a : ι → Arc) := turn ∘ b.axis a

theorem rotation_jet (m : ℕ) (a : ι → Arc) (hl : 0 ≤ L) :
    ContDiff ℝ ∞ (b.rotation a) ∧ Weighted m L (turnCost m K) (b.rotation a) := by
  have hw := b.paste_bounds (f := fun i => (a i).axis) (fun i => (a i).start)
    (fun i => axis_jet (a i) hl (b.smooth i) (b.unit i) (b.weighted m i))
  exact turn_jet hl hw.1 hw.2

def vector (a : ι → Arc) (ν : ι → Vec3) (x : Vec3) := b.mag ν x • b.rotation a x north

theorem vector_jet (m : ℕ) (a : ι → Arc) (hl : 0 ≤ L) (up : ∀ i, ‖ν i‖ ≤ K^2) :
    ContDiff ℝ ∞ (b.vector a ν) ∧ Weighted m L (vectorCost m K) (b.vector a ν) := by
  obtain ⟨c,w⟩ := b.rotation_jet m a hl
  obtain ⟨d,u⟩ := b.mag_jet m hl up
  have cv := c.clm_apply (contDiff_const (c := north))
  exact ⟨d.smul cv, wsmul u (w.apply (wconst m hl norm_north.le) hl c contDiff_const) hl d cv⟩

theorem rotation_core (a : ι → Arc) (i : ι) {x : Vec3} (hx : x ∈ b.c.S i) :
    b.rotation a =ᶠ[𝓝 x] fun _ => turn ((a i).axis 1) := by
  obtain ⟨j,hj,hj'⟩ := b.paste_local (f := fun i => (a i).axis) (fun i => (a i).start) x
  have he := hj' i hx
  subst j
  filter_upwards [hj,b.core i x hx] with y hy hy'
  simp only [rotation,Function.comp_apply,axis,hy,hy']

theorem vector_core (ha : ∀ i, ‖ν i‖ • turn ((a i).axis 1) north = ν i)
    (i : ι) {x : Vec3} (hx : x ∈ b.c.S i) :
    b.vector a ν =ᶠ[𝓝 x] fun _ => ν i := by
  obtain ⟨j,hj,hj'⟩ := b.paste_local (line_start ν) x
  have he := hj' i hx
  subst j
  filter_upwards [hj,b.core i x hx,b.rotation_core a i hx] with y hy hy' hr
  simp [vector,mag,hy,hr,hy',line,ha i]

theorem vector_norm (a : ι → Arc) (hK : 1 ≤ K) (lo : ∀ i, 1 ≤ K^2*‖ν i‖) (x : Vec3) :
    ‖b.vector a ν x‖ = b.mag ν x := by
  rw [vector,norm_smul,rotation,Function.comp_apply,turn_norm (b.axis_unit a x),norm_north,
    mul_one,Real.norm_of_nonneg (b.mag_pos hK lo x).le]

theorem vector_per (a : ι → Arc) (ν : ι → Vec3) :
    SpatiallyPeriodic (b.vector a ν) := by
  intro n x
  simp only [vector,rotation,Function.comp_apply,axis,mag,b.paste_periodic _ _ n x]

end Bumps

theorem initial_growth (m : ℕ) : PolyGrowth (initialCost m) := by
  have h := (PolyGrowth.const (BumpCost m)).mul (PolyGrowth.id.pow (32*m))
  have s : PolyGrowth (magCost m) :=
    (PolyGrowth.const 1).add (((PolyGrowth.id.pow 2).add (PolyGrowth.const 1)).mul h)
  have t : PolyGrowth (fun K => trigCost m (BumpCost m * K^(32*m))) :=
    (PolyGrowth.const _).mul (((PolyGrowth.const 1).add ((PolyGrowth.const π).mul h)).pow m)
  have p := ((PolyGrowth.const (2^m)).mul t).mul (PolyGrowth.const 1)
  have w : PolyGrowth (turnCost m) :=
    ((PolyGrowth.const ‖(2:ℝ)‖).mul (((PolyGrowth.const (2^m)).mul (p.add p)).mul
      (p.add p))).add (PolyGrowth.const 1)
  have j := ((PolyGrowth.const (2^m)).mul w).mul (PolyGrowth.const 1)
  exact (j.add (((PolyGrowth.const (2^m)).mul s).mul j)).add (PolyGrowth.id.pow 2)

end
end FractalPaper.Control
