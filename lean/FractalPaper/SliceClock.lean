import FractalPaper.Core

/-! Return to physical time without changing spatial coordinates.
The time derivative of the velocity, advection, and the pressure gradient
all acquire the same factor. The terminal map is unchanged. -/

open Filter MeasureTheory Set TorusEuler
open scoped ContDiff Topology

namespace FractalPaper

noncomputable def physicalVelocity (l : ℝ) (u : Velocity) : Velocity :=
  fun s x => l⁻¹ • u (s/l) x

noncomputable def physicalPressure (l : ℝ) (P : Pressure) : Pressure :=
  fun s x => (l⁻¹)^2 * P (s/l) x

noncomputable def physicalFlow (l : ℝ) (X : Velocity) : Velocity :=
  fun s => X (s/l)

variable {u X : Velocity} {P : Pressure} {T l : ℝ}

theorem physicalTime_mem (hl : 0 < l) : MapsTo (fun s => s/l) (Ico 0 (l*T)) (Ico 0 T) :=
  fun _ hs => ⟨div_nonneg hs.1 hl.le,(div_lt_iff₀ hl).mpr (by rw [mul_comm]; exact hs.2)⟩

theorem physicalTime_tendsto (hl : 0 < l) :
    Tendsto (fun s => s/l) (𝓝[<] (l*T)) (𝓝[<] T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := (continuous_id.div_const l).continuousWithinAt
      (x := l*T) (s := Iio (l*T)) |>.tendsto
    simpa only [id_eq,mul_div_cancel_left₀ _ hl.ne'] using h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (div_lt_iff₀ hl).mpr (by rw [mul_comm]; exact hs)

theorem physicalVelocity_deriv (l : ℝ) (u : Velocity) (s : ℝ) (x : Vec3) :
    fderiv ℝ (physicalVelocity l u s) x = l⁻¹ • fderiv ℝ (u (s/l)) x := by
  change fderiv ℝ (l⁻¹ • u (s/l)) x = _
  rw [fderiv_const_smul_field]
  rfl

theorem physicalPressure_gradient (l : ℝ) (P : Pressure) (s : ℝ) (x : Vec3) :
    gradient (physicalPressure l P s) x = (l⁻¹)^2 • gradient (P (s/l)) x := by
  change gradient ((l⁻¹)^2 • P (s/l)) x = _
  rw [gradient,gradient,fderiv_const_smul_field,Pi.smul_apply,map_smul]

private theorem physical_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × Vec3 → E} (hl : 0 < l)
    (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => f (z.1/l,z.2)) (Ico 0 (l*T) ×ˢ univ) :=
  hf.comp ((contDiff_fst.div_const l).prodMk contDiff_snd).contDiffOn
    (fun _ hz => ⟨physicalTime_mem hl hz.1,hz.2⟩)

private theorem physical_derivative {f : ℝ → Vec3} {v : Vec3} {s : ℝ} (hl : 0 < l)
    (hd : HasDerivWithinAt f v (Ico 0 T) (s/l)) :
    HasDerivWithinAt (fun r => f (r/l)) (l⁻¹ • v) (Ico 0 (l*T)) s := by
  have h := hd.scomp s ((hasDerivAt_id' s).div_const l).hasDerivWithinAt (physicalTime_mem hl)
  rw [one_div] at h
  exact h

theorem physical_euler (ev : IsEulerSolution T u P) (hl : 0 < l) :
    IsEulerSolution (l*T) (physicalVelocity l u) (physicalPressure l P) where
  time_pos := mul_pos hl ev.time_pos
  smooth_velocity := (physical_smooth hl ev.smooth_velocity).const_smul l⁻¹
  smooth_pressure := (physical_smooth hl ev.smooth_pressure).const_smul ((l⁻¹)^2)
  periodic_velocity s hs n x :=
    congrArg (l⁻¹ • ·) (ev.periodic_velocity _ (physicalTime_mem hl hs) n x)
  periodic_pressure s hs n x :=
    congrArg ((l⁻¹)^2 * ·) (ev.periodic_pressure _ (physicalTime_mem hl hs) n x)
  mean_zero_pressure s hs := by
    unfold physicalPressure
    rw [integral_const_mul,ev.mean_zero_pressure _ (physicalTime_mem hl hs),mul_zero]
  momentum s hs x := by
    have old := physicalTime_mem hl hs
    have hd := (physical_derivative hl (ev.hasDerivWithinAt_velocity old x)).const_smul l⁻¹
    have ht : timeDerivative (l*T) (physicalVelocity l u) s x =
        l⁻¹ • l⁻¹ • timeDerivative T u (s/l) x :=
      hd.derivWithin (uniqueDiffOn_Ico 0 (l*T) s hs)
    rw [ht,physicalVelocity_deriv,physicalPressure_gradient]
    simp only [physicalVelocity,smul_apply,map_smul,smul_smul,← sq,← smul_add,
      ev.momentum _ old x,smul_zero]
  incompressible s hs x := by
    have h := ev.incompressible _ (physicalTime_mem hl hs) x
    unfold divergence at *
    simp only [physicalVelocity_deriv,smul_apply,PiLp.smul_apply,← Finset.smul_sum,h,smul_zero]

theorem physicalFlow_terminal (hl : 0 < l) (X : Velocity) (T : ℝ) :
    physicalFlow l X (l*T) = X T := by rw [physicalFlow,mul_div_cancel_left₀ _ hl.ne']

theorem Evolution.physical (ev : Evolution u P T X) (hl : 0 < l) :
    Evolution (physicalVelocity l u) (physicalPressure l P) (l*T) (physicalFlow l X) := by
  have eq := physicalFlow_terminal hl X T
  have limit := physicalTime_tendsto (T := T) hl
  refine ⟨physical_euler ev.euler hl,eq.symm ▸ ev.volume_preserving,?_,?_,?_,
    ?_,eq.symm ▸ ev.flow_terminal_homeo,?_,?_⟩
  · intro x
    rw [physicalFlow,zero_div,ev.flow_zero]
  · intro x s hs
    exact physical_derivative hl (ev.flow_deriv x _ (physicalTime_mem hl hs))
  · rw [eq]
    exact fun V hV => limit.eventually (ev.flow_terminal V hV)
  · rw [eq]
    exact ev.flow_terminal_equivariant
  · rw [eq]
    exact ev.bimodulus
  · have hu : UniformContinuous (fun x : Vec3 => l⁻¹ • x) := uniformContinuous_const_smul l⁻¹
    have h := hu.comp_tendstoUniformly ev.terminal
    have he : physicalVelocity l u (l*T) = fun x => l⁻¹ • u T x := by
      unfold physicalVelocity
      rw [mul_div_cancel_left₀ _ hl.ne']
    rw [he]
    exact fun V hV => limit.eventually (h V hV)

end FractalPaper
