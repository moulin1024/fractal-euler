import FractalPaper.FourTree
import FractalPaper.TreeDirection
import FractalPaper.TreeRegion

/-! A transverse root in every constant frame. All choices of frequency,
approximation and time horizon are independent of the observer. One
and the same selected root works for the entire tree and for every
pair of approximation indices in the moving-region estimate. -/
open Set Filter TorusEuler
open scoped ContDiff InnerProductSpace Real Topology

namespace FractalPaper.Four
noncomputable section

set_option maxHeartbeats 850000

open Handover Parameters
open NormedSpace (normalize)

variable {w : Field} {z : Vec3} {b : Roots.Frame} {M₀ r : ℝ}
    {p₀ : ℕ} {W : ℕ → ℝ} {u H tEnd : ℝ}

def Transverse (a : Forest p₀ W w z b M₀ r)
    (S : Stage p₀ u H W 0 a.data.labels) (seq : ∀ j, Position p₀ u H W j)
    (tEnd : ℝ) (c : Vec3) (o : Fin 4) :=
  let q := Real.log (p₀*u)
  let l := Seed.amplitude p₀ u a.frame.d
  let ξ := Roots.axis (a.values o) c
  let V := Roots.speed l (a.values o) c
  let α := Roots.aperture (a.values o) c (a.frame.ν o)
  let B := Roots.seedBound a.values
  ‖ξ‖ = 1 ∧ l*a.data.μ ≤ V ∧ V ≤ l*B ∧ a.data.μ/(4*B) ≤ α ∧
  (∀ j (i : (seq j).labels.Index), FromRoot S o (seq j).stage i →
    ∀ t ∈ Icc (s q j) (T q j),
      2*α ≤ |⟪ξ,normalize ((seq j).stage.k i t)⟫_ℝ|) ∧
  ∀ j k (t : ℝ), t ∈ Icc 0 tEnd → ∀ x, ‖x - a.data.Z o‖ ≤ 3*rootRadius p₀ u →
    let y := (seq k).stage.X 0 t x
    ‖(1+‖c‖)⁻¹ • ((seq j).stage.U t y + l • c) - V • ξ‖ ≤ α*V/2

theorem Forest.transverse {a : Forest p₀ W w z b M₀ r}
    {S : Stage p₀ u H W 0 a.data.labels} {rule : Strategy p₀ u H W}
    {seq : ∀ j, Position p₀ u H W j} {B : ℝ} {c : Vec3} {o : Fin 4}
    (init : Seed.Initialized a.frame S) (play : Plays S rule seq) (hp : 2 ≤ p₀)
    (hu : 10 ≤ u) (hH : 1 ≤ H) (hT : ∀ j, tEnd ≤ T (Real.log (p₀*u)) j)
    (hb : FieldBound B a.v)
    (head : 212*turn (Real.log (p₀*u)) 0 ≤ a.data.μ/(4*Roots.seedBound a.values))
    (near : regionError p₀ u H B a.frame.d ≤ 1/a.frame.d*a.data.μ/8)
    (obs : Observed a.data.μ (a.frame.ν o) (a.values o) c) :
    Transverse a S seq tEnd c o := by
  have hB := Roots.seedBound_le a.values o
  refine ⟨obs.unit,obs.lower _ init.positive,obs.upper hB _ init.positive,
    obs.aperture_lower hB,?_,?_⟩
  · intro j i origin t ht
    exact obs.direction hB _ ((origin.normal init ht).trans head)
  · intro j k t ht x hx y
    have pay := play.in_region hp hu hT init hH hb j k t ht x (a.data.Z o) hx
    refine obs.drift _ init.positive _ (pay.trans (near.trans ?_))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right init.lower a.data.margin.le) (by norm_num)

theorem Forest.all_frames (a : Forest p₀ W w z b M₀ r) (hp : 2 ≤ p₀) :
    ∃ H, 1 ≤ H ∧ ∀ᶠ u in atTop,
      let q := Real.log (p₀*u)
      Nonempty (Strategy p₀ u H W) ∧
      ∃ tEnd : ℝ, 0 < tEnd ∧ Tendsto (s q) atTop (𝓝 tEnd) ∧ Tendsto (T q) atTop (𝓝 tEnd) ∧
        (∀ j, s q j < tEnd ∧ tEnd < T q j) ∧
        ∃ S : Stage p₀ u H W 0 a.data.labels, Seed.Initialized a.frame S ∧
          (∀ rule : Strategy p₀ u H W, ∃ seq, Plays S rule seq) ∧
          ∀ c : Vec3, ∃ o : Fin 4, ∀ (rule : Strategy p₀ u H W) seq,
            Plays S rule seq → Transverse a S seq tEnd c o := by
  obtain ⟨H,hH,run⟩ := a.available
  obtain ⟨B,hb⟩ := field_bound a.valid
  have hp₁ : 1 ≤ p₀ := by omega
  have ht : Tendsto (fun u : ℝ => 212*turn (Real.log (p₀*u)) 0) atTop (𝓝 0) := by
    simpa only [mul_zero] using (turn_limit hp₁).const_mul 212
  have hμ := a.data.margin
  have hB := Roots.seedBound_pos a.values
  have hd := a.frame.pos
  have h₁ : 0 < a.data.μ/(4*Roots.seedBound a.values) := by positivity
  have h₂ : 0 < 1/a.frame.d*a.data.μ/8 := by positivity
  refine ⟨H,hH,?_⟩
  filter_upwards [run,eventually_ge_atTop (10:ℝ),ht.eventually (gt_mem_nhds h₁),
    (region_limit hp₁ H B a.frame.d).eventually (gt_mem_nhds h₂)] with u h hu head near
  obtain ⟨pop,tEnd,pos,ts,tT,br,S,init,gen⟩ := h
  refine ⟨pop,tEnd,pos,ts,tT,br,S,init,gen,fun c => ?_⟩
  obtain ⟨o,obs⟩ := a.observer c
  exact ⟨o,fun _ _ play => a.transverse init play hp hu hH (fun j => (br j).2.le)
    hb (le_of_lt head) (le_of_lt near) obs⟩

end
end FractalPaper.Four
