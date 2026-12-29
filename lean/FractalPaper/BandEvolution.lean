import FractalPaper.BandSlice
import FractalPaper.TreeSolution
import FractalPaper.FourSolution

/-! Selection and the Euler limit on the same play. The frequency and
limiting time are fixed before the choice of placement. -/
open Set Filter TorusEuler
open scoped Real InnerProductSpace Topology

namespace FractalPaper.Bands
noncomputable section

set_option maxHeartbeats 750000

open Handover
variable {p₀ : ℕ} {u Hv : ℝ} {W : ℕ → ℝ} {I : Labels}
    {A : Stage p₀ u Hv W 0 I} {V : Vec3 → Vec3} {f : Seed.Frame I V}
    {seq : ∀ j, Position p₀ u Hv W j} {rule : Strategy p₀ u Hv W}
    {a : Schedule p₀ u W} {c : ℕ → Pattern}

structure Clock (p₀ : ℕ) (u t : ℝ) : Prop where
  pos : 0 < t
  left : Tendsto (Parameters.s (Real.log (p₀*u))) atTop (𝓝 t)
  right : Tendsto (Parameters.T (Real.log (p₀*u))) atTop (𝓝 t)
  bracket : ∀ j, Parameters.s (Real.log (p₀*u)) j < t ∧ t < Parameters.T (Real.log (p₀*u)) j

structure Realization (a : Schedule p₀ u W) (Hv : ℝ) (f : Seed.Frame I V)
    (t : ℝ) (c : ℕ → Pattern) where
  start : Stage p₀ u Hv W 0 I
  init : Seed.Initialized f start
  rule : Strategy p₀ u Hv W
  chosen : Uses (grids a c) rule
  seq : ∀ j, Position p₀ u Hv W j
  play : Plays start rule seq
  built : Built a c seq
  P : Pressure
  solution : Evolution (Endpoint.Period.unit (2*π) (treeVelocity seq)) P t
    (Endpoint.Period.unit (2*π) (treeFlow seq))

theorem realize (hp : 400^3 ≤ p₀) (available : Seed.Available p₀ W f) :
    ∃ Hv, 1 ≤ Hv ∧ ∀ᶠ u in atTop, ∃ (a : Schedule p₀ u W) (t : ℝ), Clock p₀ u t ∧
      ∀ c, Nonempty (Realization a Hv f t c) := by
  obtain ⟨H,hH,run⟩ := available
  refine ⟨H,hH,?_⟩
  filter_upwards [run,eventual_schedule W hp] with u hu a
  obtain ⟨pop,t,pos,ts,tT,br,S₀,init,gen⟩ := hu
  refine ⟨a,t,⟨pos,ts,tT,br⟩,fun c => ?_⟩
  obtain ⟨rule,pick⟩ := a.strategy c pop
  obtain ⟨seq,play⟩ := gen rule
  obtain ⟨built⟩ := pick.built init play
  obtain ⟨P,sol⟩ := play.solution a.degree_two (by linarith only [a.hundred])
    (fun j => (br j).2.le) ts pos
  exact ⟨⟨S₀,init,rule,pick,seq,play,built,P,sol⟩⟩

open Four

theorem realize_four {w : Field} {z : Vec3} {b : Roots.Frame} {M r : ℝ}
    (hp : 400^3 ≤ p₀) (F : Forest p₀ W w z b M r) :
    ∃ Hv, 1 ≤ Hv ∧ ∀ᶠ u in atTop, ∃ (a : Schedule p₀ u W) (t : ℝ), Clock p₀ u t ∧
      ∀ c, ∃ h : Realization a Hv F.frame t c, ∀ y : Vec3, ∃ o : Fin 4,
        Transverse F h.start h.seq t y o ∧ Drift F h.seq t y o := by
  obtain ⟨H,hH,run⟩ := F.solutions (by omega)
  refine ⟨H,hH,?_⟩
  filter_upwards [run,eventual_schedule W hp] with u hu a
  obtain ⟨pop,t,pos,ts,tT,br,S₀,init,gen⟩ := hu
  refine ⟨a,t,⟨pos,ts,tT,br⟩,fun c => ?_⟩
  obtain ⟨rule,pick⟩ := a.strategy c pop
  obtain ⟨seq,play,P,sol,obs⟩ := gen rule
  obtain ⟨built⟩ := pick.built init play
  exact ⟨⟨S₀,init,rule,pick,seq,play,built,P,sol⟩,obs⟩

namespace Realization
variable {t : ℝ} (h : Realization a Hv f t c)

theorem roots : population h.seq 0 = Fintype.card I.Index := by
  rw [population,h.play.1]

def velocity : Velocity := Endpoint.Period.unit (2*π) (treeVelocity h.seq)
def flow : Velocity := Endpoint.Period.unit (2*π) (treeFlow h.seq)

theorem evolution : Evolution h.velocity h.P t h.flow := h.solution

end Realization

end
end FractalPaper.Bands
