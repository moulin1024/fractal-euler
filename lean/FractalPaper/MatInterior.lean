import FractalPaper.MatPointwise
import FractalPaper.MatLocal
import FractalPaper.MatJetLift
import FractalPaper.FarRegion
import FractalPaper.FarSlices

/-! Smooth limits of every material iterate away from a compact set. At
order n+1 the source of the pressure formula only uses the local jets
through order n, and its tail is controlled by the Lebesgue estimates. -/
open Set Filter MeasureTheory TorusEuler
open scoped ENNReal Topology ContDiff

namespace FractalPaper.Material
noncomputable section

set_option maxHeartbeats 750000

variable {T : ℝ} {Y : Set Vec3} {u : Velocity} {p : Pressure}

theorem material_local (e : IsEulerSolution T u p) (hY : IsCompact Y)
    (ho : IsOpen (periodize Y)ᶜ) (h0 : Tame T (fun s => fderiv ℝ (u s)))
    (j0 : ∃ v, Jets T (periodize Y)ᶜ u v) (j : ℕ) :
    ∃ v, Jets T (periodize Y)ᶜ (field T u j) v := by
  have pos := e.time_pos
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact j0
    | succ j =>
      have sm := fun t (ht : t ∈ Ico 0 T) => field_smooth e (j+1) ht
      have per := fun t (ht : t ∈ Ico 0 T) => field_periodic e ht (j+1)
      have tame := material_tame e h0 (j+1)
      obtain ⟨D,grad⟩ := jets_of_entries pos ho (V := field T u (j+1)) fun a b => by
        let c := coordinateDirection a
        let Q := (rowTensor b).comp (rowMap c)
        obtain ⟨_,src⟩ := row_jets e ho ih c
        have tail := (tame.linear pos Q).2 0
        obtain ⟨q,hq⟩ := pressure_jets pos hY ho (src.linear (rowTensor b) ho pos)
          (fun t ht m x => congrArg (rowTensor b) (rowSource_periodic (sm t ht) (per t ht) c m x)) (by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
              (.of_forall fun _ => bot_le) ((early₂ pos).mono fun z hz => ?_)
            have : IsProbabilityMeasure torusMeasure := ⟨torusMeasure_univ⟩
            have cq (s : ℝ) (hs : s ∈ Ico 0 T) : Continuous fun x => Q (matrices T u s x (j+1)) :=
              Q.continuous.comp ((sm s hs).continuous_fderiv (by simp))
            simp only [rowMap_eq]
            exact eLpNorm_le_eLpNorm_of_exponent_le Fact.out
              ((cq _ hz.1).sub (cq _ hz.2)).aestronglyMeasurable)
        exact ⟨q,hq.replace pos fun _ ht => pressure_row (sm _ ht) (per _ ht) a b⟩
      obtain ⟨v,lim⟩ := local_limit pos ho sm per (fun _ ht => field_mean e ht j) tame grad
      exact ⟨v,jets_of_fderiv pos ho sm lim grad⟩

end
end FractalPaper.Material

namespace FractalPaper.Bands
open Material Handover

variable {p₀ n : ℕ} {W : ℕ → ℝ} {w : Vec3 → Vec3} {z : Vec3} {D : ℝ}

theorem Sample.material_local (s : Sample p₀ W w z D n) (j : ℕ) :
    ∃ v, Jets s.duration (periodize (s.X s.duration '' s.labels))ᶜ (field s.duration s.U j) v := by
  have e := s.evolution.euler
  have g := s.geometry.2
  refine Material.material_local e g.compact g.periodize_closed.isOpen_compl
    (Tame.of_trace e.time_pos (fun _ ht => (e.contDiff_velocity_slice ht).continuous_fderiv (by simp))
      fun p hp => (s.regularity.2 p hp).1) ?_ j
  obtain ⟨smooth,jets⟩ := s.far_spatial
  exact ⟨s.U s.duration,smooth _ (right_mem_Icc.mpr s.time_pos.le),
    fun _ ht => e.contDiff_velocity_slice ht,fun _ hK sub => terminal_jets s.time_pos jets hK sub⟩

end FractalPaper.Bands
