import FractalPaper.PhysicalBounds
import FractalPaper.PowerCost

/-! The quantitative fixed-endpoint inverse. The constant function is
chosen before any background, time, frequency, forcing or solution. The
solution and pressure normalization are chosen once for every order. -/

open TorusEuler Set MeasureTheory
open scoped ContDiff InnerProductSpace

namespace FractalPaper.Endpoint

noncomputable section

open JetIdentities

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "S(" T ")" => Set.prod I(T) (univ : Set Vec3)
variable {T D L H Λ B C : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

variable {K : ℝ} {U f : Velocity} {X : ℝ → Velocity}

private theorem rate_growth (m : ℕ) : PolyGrowth (rate m) :=
  (PolyGrowth.const (Bernstein.C (m+1))).mul PolyGrowth.id

private theorem flow_growth (m : ℕ) : PolyGrowth (flowCost m) :=
  (PolyGrowth.const (FlowJets.C (m+1))).mul ((rate_growth m).pow (9*(m+1)))

private theorem change_growth (m : ℕ) : PolyGrowth (changeCost m) :=
  (PolyGrowth.const (FlowBounds.C m)).mul ((flow_growth m).pow m)

theorem parent_growth (m : ℕ) : PolyGrowth (parentCost m) :=
  (flow_growth m).add ((change_growth m).mul (rate_growth m))

private theorem label_growth (m : ℕ) :
    PolyGrowth (fun K => labelCost m K K (parentCost (m+2) K)) := by
  let n := m+2
  have hc : PolyGrowth (fun K => coeffCost n (parentCost n K)) :=
    (PolyGrowth.const (2 * (2^n : ℝ)^2)).mul ((parent_growth n).pow 3)
  have he := ((PolyGrowth.const 2).mul (PolyGrowth.id.pow 2)).mul
    (((PolyGrowth.const 1).add PolyGrowth.id).pow 2)
  have hp := (PolyGrowth.const (4^n)).mul hc
  have hd := (PolyGrowth.const 2).mul hp
  have hv := (((PolyGrowth.const 1).add (he.mul hd)).pow (n+1)).mul he
  have ha := (((PolyGrowth.const 1).add ((PolyGrowth.id.pow 2).mul hd)).pow (n+1)).mul
    ((PolyGrowth.id.pow 2).mul (PolyGrowth.const 4))
  have ht := ha.mul ((PolyGrowth.const 1).add (hp.mul hv))
  have hs := ha.mul ((PolyGrowth.const 1).add (hp.mul ht))
  exact ((PolyGrowth.const (VectorEmbedding.C m)).mul (ht.add hs)).mul hc

theorem total_growth (m : ℕ) : PolyGrowth (totalCost m) := by
  have hp := parent_growth (m+2)
  have hx := (PolyGrowth.const (2^m)).mul hp
  have ht := ((PolyGrowth.const (FlowBounds.C m)).mul (hp.pow m)).mul (hx.add (hx.pow 2))
  have hm := (ht.mul (label_growth m)).mul (change_growth (m+2))
  have hr := (PolyGrowth.const 3).add ((PolyGrowth.const (2^m)).mul (rate_growth m))
  exact ((PolyGrowth.const 1).add (hr.mul hm)).mul (PolyGrowth.const (3^(m+2)))

def paperConstant (m : ℕ) : ℝ := Classical.choose (total_growth m).bound

theorem paperConstant_ge_one (m : ℕ) : 1 ≤ paperConstant m :=
  (Classical.choose_spec (total_growth m).bound).1

theorem total_le (m : ℕ) (hK : 1 ≤ K) :
    totalCost m K ≤ paperConstant m * K ^ paperConstant m :=
  (Classical.choose_spec (total_growth m).bound).2 _ hK

/-- Fixed endpoints for the displacement, with the weighted quantitative
estimate on the entire closed time interval. The angle variable is absent
for this ordinary (mean) equation. -/
theorem mean_inverse (h : Background T Λ K H U X)
    (hf : Regular T f) (hfp : ∀ t ∈ I(T), SpatiallyPeriodic (f t)) :
    ∃ (b ξ : Velocity) (q : Pressure),
      Regular T b ∧ Regular T ξ ∧ Regular T q ∧
      (∀ t ∈ I(T), SpatiallyPeriodic (b t) ∧ SpatiallyPeriodic (ξ t) ∧ SpatiallyPeriodic (q t)) ∧
      (∀ t ∈ I(T), (∫ x in centeredCell, q t x) = 0) ∧
      ξ 0 = 0 ∧ ξ T = 0 ∧
      (∀ t ∈ I(T), ∀ x, divergence (b t) x = 0 ∧ divergence (ξ t) x = 0 ∧
        terminalMaterialStep 0 T U b t x + fderiv ℝ (U t) x (b t x) + gradient (q t) x = f t x ∧
        terminalMaterialStep 0 T U ξ t x = fderiv ℝ (U t) x (ξ t x) + b t x) ∧
      ∀ m : ℕ, T⁻¹ * uniform T Λ m b + uniform T Λ m (terminalMaterialStep 0 T U b) +
        uniform T Λ m (fun t => gradient (q t)) ≤
          paperConstant m * K ^ paperConstant m * Λ^(3/2:ℝ) * uniform T Λ (m+2) f := by
  obtain ⟨p,hF,hM⟩ := exists_parent h.pos h.flow h.smooth h.periodic
    h.forward h.backward h.grad h.upper
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr h.pos.le
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic h.pos
    (h.smooth.of_le (by simp)) h.periodic
  have hg : Regular T (carried X f) :=
    hf.comp (contDiffOn_fst.prodMk (h.flow.contDiffOn_forwardLabelFlow h.pos h.smooth h.periodic))
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hgp (t : ℝ) (ht : t ∈ I(T)) : SpatiallyPeriodic (carried X f t) := by
    intro n x
    simp only [carried, Function.comp_apply,
      h.flow.add_latticeVector hLip h.periodic h₀ ht, hfp t ht n]
  obtain ⟨s⟩ := exists_solution h.pos h.small h.size (zero_le_one.trans h.size)
    p (carried X f) hg hgp
  obtain ⟨hb, hq, hp, hm⟩ :=
    s.eulerian_equation h.pos h.flow h.smooth h.periodic h.div hF hM
  obtain ⟨hd, hdp, hi, he, htraj⟩ :=
    s.eulerian_displacement h.pos h.flow h.smooth h.periodic hM
  obtain ⟨Q, hQ, hQp, hzero, hgQ⟩ := normalize_pressure h.pos hq (fun t ht => (hp t ht).2)
  have eq (t : ℝ) (ht : t ∈ I(T)) (x : Vec3) :
      terminalMaterialStep 0 T U (inSpace X s.b) t x +
        fderiv ℝ (U t) x (inSpace X s.b t x) + gradient (Q t) x = f t x := by
    rw [hgQ t ht x]
    exact (hm t ht x).2.trans (congrArg (f t) ((h.flow.inverse hLip h₀ ht).2 x))
  refine ⟨inSpace X s.b, inSpace X s.displacement, Q, hb, hd, hQ,
    fun t ht => ⟨(hp t ht).1, hdp t ht, hQp t ht⟩, hzero, hi, he, ?_, ?_⟩
  · intro t ht x
    refine ⟨(hm t ht x).1, ?_, eq t ht x, htraj t ht x⟩
    obtain ⟨a, rfl⟩ := (h.flow.inverse hLip h₀ ht).2.surjective x
    exact (pushforward_div p (b := s.displacement) h.pos h.flow h.smooth h.periodic h.div ht
      (hF t ht) s.hw (fun _ => rfl) a).trans (s.div_w h.pos ht a)
  · intro m
    exact (h.estimate hF hM hf hfp hg s eq m).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (total_le m h.size)
        (Real.rpow_nonneg (zero_le_one.trans h.freq) _))
        (uniform_nonneg h.pos h.freq _ hf hfp))

end
end FractalPaper.Endpoint
