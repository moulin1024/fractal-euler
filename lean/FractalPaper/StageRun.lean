import FractalPaper.StageGate
import FractalPaper.SeedParentData
import FractalPaper.SeedWindow

/-! The series, physical graph, geometry and material derivatives refer
to one orbit. None of the seed bounds are inputs to this construction. -/
open Set Filter TorusEuler HierarchyTwistedProfile InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint

set_option maxHeartbeats 1500000
variable {T L K H h τ ρ : ℝ} {U : Velocity} {X : ℝ → Velocity} {o x ν : Vec3}
variable {ι : Type*} {z : ι → Vec3} {κ a : ι → ℝ → Vec3}
open Branch Period
local notation "I(" T ")" => Icc (0 : ℝ) T
open Branch.Polarization Transverse
variable {M D : ℝ} {χ : ℝ → ℝ} {V : Velocity}
open Branch.Series.Scheme StepTail
variable {ψ : Vec3 → ℝ} {Λ Q b B : ℝ} {P : Pressure} {d r : ℕ}
variable {σ : Symbol ψ} {G : Gate σ} {ε : ℝ}

structure Packets (L M T τ : ℝ) (U : Velocity) (X : ℝ → Velocity)
    (z : ι → Vec3) (κ a : ι → ℝ → Vec3) : Prop where
  start : 0 ≤ τ
  stop : τ < T
  sep : ∀ i j, i ≠ j → ∀ n, 12*(L*(M^10)^32)⁻¹ ≤
    ‖z i - z j + (2*π) • latticeVector n‖
  waves : Waves U X z τ T (M^10) κ a
  peak : ∀ j t, t ∈ Icc τ T → ‖a j t‖ ≤ 4*M
  coupled : Slow.Coupled U X z τ T M (M^10) κ a

theorem Packets.restrict {t : ℝ} (w : Packets L M T τ U X z κ a) (lo : τ ≤ t) (hi : t < T) :
    Packets L M T t U X z κ a :=
  ⟨w.start.trans lo,hi,w.sep,restrictWaves w.waves lo,
    fun j r hr => w.peak j r ⟨lo.trans hr.1,hr.2⟩,restrictCoupled w.coupled lo⟩

variable [Fintype ι]

structure Run (σ : Symbol ψ) (L Λ M h H T τ ε : ℝ) (d r : ℕ) (U : Velocity) (X : ℝ → Velocity)
    (P : Pressure) (z : ι → Vec3) (κ a : ι → ℝ → Vec3) (χ : ℝ → ℝ) where
  hm : 1 ≤ M
  scale : Scale L Λ h d r
  small : Λ^(-(1/3:ℝ)) ≤ M^(-100:ℝ)
  u : paperChart L (M^10) H T U X 0 z τ h κ a
  V : Velocity
  s : Series T L (M^10) H (unit (2*π) U) (chartFlow (2*π) X) 0
  p : s.Scheme u.b.c τ h (charge s.N (M^10))
  depth : s.N = 24*r
  data : Data u hm χ V p
  center : ∀ j t, t ∈ Icc τ T → V t (centers (2*π) z j) = h • a j t
  graph : p.Graph
  phase : graph.φ = Phase.initial u
  pressure : graph.P = unitQ (2*π) P
  geometry : graph.Geometry M (1/2)
  seed : p.SeedPressure
  tiny : p.Tiny ε
  cost : totalCostAt σ s.N (M^10) (charge s.N (M^10)) ≤ L^(1/10:ℝ)
  material : ∀ n ∈ Finset.Icc 1 s.N, ∀ j,
    s.W (p.win j) (order s.N n) (s.dt (p.y n j)) ≤ L^(1/10:ℝ) * amp L h n

variable [Nonempty ι]

theorem build (q : Schedule G L Λ M h d r) (pa : Parent L M H B h T U X P)
    (w : Packets L M T τ U X z κ a) (sw : Cut τ T (M^10) χ)
    (tiny : ∀ j t, t ∈ Icc τ T → deriv χ t ≠ 0 → ‖a j t‖ ≤ ε) :
    Nonempty (Run σ L Λ M h H T τ ε d r U X P z κ a χ) := by
  have hm := q.one
  have hk := le_self_pow₀ hm (by decide : (10:ℕ) ≠ 0)
  have hc : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have hc' := zero_lt_one.trans_le hc
  have bg := Slow.parent pa.bg hm
  have lay := Phase.paper_layout pa.bg.freq (q.lower.trans hk) w.sep
  obtain ⟨sc,sm,u,V,s,p,e,n,β,orb,center,hv,hp,hj,tin,hf,tm,_,_,_,tc,dt⟩ :=
    paper_recursion σ reserve G.series q.degree q.next ((le_max_left _ _).trans q.large)
      q.floor q.cap q.freq q.high q.strength q.wave rfl bg w.start w.stop w.sep w.waves w.peak
      sw.toSwitch (Carrier.wave hm) _ pa.res_regular pa.res_periodic pa.small pa.res_band
  have b : Data u hm χ V p := ⟨e,β,orb,hv,hp,hj⟩
  obtain ⟨hφ,hs,hr⟩ := reserve_le s.N (M^10)
  obtain ⟨seed,press⟩ := estimates u lay p b w.stop hk sw hs
  have res : ∀ t ∈ I(T), momentumResidual I(T) (unit (2*π) U) (unitQ (2*π) P) t =
      field (chartFlow (2*π) X) s.R t := fun t ht =>
    (unit_residual hc' pa.bg.pos pa.bg.smooth pa.reg t ht).trans (hf t ht).symm
  have size : ∀ t ∈ I(T), ∀ x, ‖unit (2*π) U t x‖ ≤ M^10 := by
    intro t ht x
    rw [unit,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc'.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)).trans
      ((pa.size t ht _).trans ((le_self_pow₀ (Slow.scales hm).1
        (by decide : (25:ℕ) ≠ 0)).trans (Slow.scales hm).2))
  let g := Phase.graph u lay e p hφ _ (unitQ_regular hc' pa.reg)
    (fun t ht => unitQ_periodic hc' (pa.per t ht)) res size seed
  obtain ⟨strain,cp,pk⟩ := Slow.paper_pointwise u pa.bg hm w.coupled orb sw.toSwitch sw.unit
  let geo := geometry u lay b w.stop sw g rfl hr strain cp pk
  refine ⟨⟨hm,sc,sm,u,V,s,p,n,b,center,g,rfl,rfl,geo,press,tin ε tiny,tc,?_⟩⟩
  have pol : Polarized s.d (fun t x => χ t • V t x) (fun t x => deriv χ t • V t x) := by
    rw [e]
    exact activate u.d _ _ (u.seed_initial w.stop lay.pos lay.small) sw.toSwitch orb
  intro i hi j
  exact (p.material_all seed press tm (w := Carrier.wave hm) pol hv hj hi j).trans
    (mul_le_mul_of_nonneg_right (dt i hi) (amp_nonneg s.d.bg.freq sc.hpos _))

end
end FractalPaper.Control.Seed
