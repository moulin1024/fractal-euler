import FractalPaper.ExtendGlobal
import FractalPaper.ExtendPressure
import FractalPaper.ExtendPeriodic
import FractalPaper.ExtendDivergence
import FractalPaper.ExtendCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The forced problem on the torus which continues the flow near K. Let v
extend χu smoothly in time. The drift d carries the part θ div v of its
divergence, and the force is θ(∂ₜv + v·∇v + ∇(χP)) - (∂ₜd + d·∇d). Before T
the factor θ changes nothing, since both quantities vanish where χ = 1, and
w = v - d solves the forced equation. At all times θ = 0 on U. Hence w + d
solves the unforced equation there for every solution w, also after T. -/
open Set Filter MeasureTheory TorusEuler
open scoped ContDiff Topology InnerProductSpace

namespace FractalPaper.Extend
noncomputable section

/-- One on t ≤ T and zero on t ≥ T+1. -/
def clock (T t : ℝ) : ℝ := Real.smoothTransition (T+1-t)

theorem clock_smooth (T : ℝ) : ContDiff ℝ ∞ (clock T) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem clock_early {T t : ℝ} (h : t ≤ T) : clock T t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem clock_late {T t : ℝ} (h : T+1 ≤ t) : clock T t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Smooth global data for the forced equation. On (a,T) the field w solves
it and w + d is the given velocity on U. The last two fields say that near K
the drift and the force cancel at every time. -/
structure Drift (T a : ℝ) (u : Velocity) (K : Set Vec3) where
  (U : Set Vec3) (d f w : Velocity) (q : Pressure)
  isOpen : IsOpen U
  subset : K ⊆ U
  shift : ∀ n, ∀ x ∈ U, x + latticeVector n ∈ U
  smooth_d : Global d
  smooth_f : Global f
  smooth_w : Global w
  smooth_q : Global q
  periodic_d : ∀ t, SpatiallyPeriodic (d t)
  periodic_f : ∀ t, SpatiallyPeriodic (f t)
  periodic_w : ∀ t, SpatiallyPeriodic (w t)
  periodic_q : ∀ t, SpatiallyPeriodic (q t)
  mean_q : ∀ t, (∫ x in centeredCell, q t x) = 0
  late : ∀ t, T+1 < t → d t = 0 ∧ f t = 0
  momentum : ∀ t ∈ Ioo a T, ∀ x, rate w t x + jac w t x (w t x + d t x) +
    jac d t x (w t x) + gradient (q t) x = f t x
  div_w : ∀ t ∈ Ioo a T, ∀ x, divergence (w t) x = 0
  agree : ∀ t ∈ Ioo a T, ∀ x ∈ U, w t x + d t x = u t x
  cancel : ∀ t, ∀ x ∈ U, f t x + rate d t x + jac d t x (d t x) = 0
  div_d : ∀ t, ∀ x ∈ U, divergence (d t) x = 0

theorem exists_drift {T a : ℝ} (ha : 0 < a) (haT : a < T) {u : Velocity} {p : Pressure}
    (e : IsEulerSolution T u p) {K Y : Set Vec3} (hK : IsCompact K) (hY : IsCompact Y)
    (ne : Y.Nonempty) (cl : IsClosed (periodize Y)) (hd : Disjoint K (periodize Y))
    (jets : ∀ j, ∃ v, Material.Jets T (periodize Y)ᶜ (Material.field T u j) v) :
    Nonempty (Drift T a u K) := by
  have ho := cl.isOpen_compl
  obtain ⟨χ,θ,O,U,⟨sχ,pχ,subχ⟩,⟨sθ,pθ,posθ⟩,⟨oO,χ1,θ1⟩,oU,KU,shiftU,UO,θ0⟩ :=
    nested_cutoffs hK hY ne hd
  obtain ⟨q₀,tq,pq,gq⟩ := local_pressure e ho jets
  have ico {t : ℝ} (ht : t ∈ Ioo a T) : t ∈ Ico a T := Ioo_subset_Ico_self ht
  have inT {t : ℝ} (ht : t ∈ Ioo a T) : t ∈ Ico 0 T := ⟨(ha.trans ht.1).le,ht.2⟩
  obtain ⟨v,sv,pv,ev⟩ := cutoff_extension ha haT ho
    (tame_of_tower e.time_pos ho (field_smooth e 0) fun j => field_tower e ho jets j 0)
    (fun t ht => e.periodic_velocity t (Ioo_subset_Ico_self ht)) sχ pχ subχ
  obtain ⟨π,sπ,pπ,eπ⟩ := cutoff_extension ha haT ho tq pq sχ pχ subχ
  replace sv : Global v := sv
  replace sπ : Global π := sπ
  have vu {t : ℝ} (ht : t ∈ Ioo a T) {x : Vec3} (hx : x ∈ O) : v t x = u t x := by
    rw [ev t (ico ht) x,χ1 x hx,one_smul]
    rfl
  have v_near {t : ℝ} (ht : t ∈ Ioo a T) {x : Vec3} (hx : x ∈ O) : v t =ᶠ[𝓝 x] u t :=
    eventually_of_mem (oO.mem_nhds hx) fun y hy => vu ht hy
  let h : ℝ → Vec3 → ℝ := fun t => divergence (v t)
  have sh : Global h := global_divergence sv
  have ph (t : ℝ) : SpatiallyPeriodic (h t) := by
    intro n x
    have j := sv.periodic_jac pv t n x
    change fderiv ℝ (v t) _ = fderiv ℝ (v t) _ at j
    simp only [h,divergence,j]
  have h0 {t : ℝ} (ht : t ∈ Ioo a T) {x : Vec3} (hx : x ∈ O) : h t x = 0 := by
    have i := e.incompressible t (inT ht) x
    simp only [h,divergence,(v_near ht hx).fderiv_eq] at i ⊢
    exact i
  let M := ∫ x in centeredCell, θ x
  let m : ℝ → ℝ := fun t => ∫ x in centeredCell, θ x * h t x
  have sm : ContDiff ℝ ∞ m := smooth_integral isCompact_centeredCell
    (f := fun z : ℝ × Vec3 => θ z.2 * h z.1 z.2) ((sθ.comp contDiff_snd).mul sh)
  let k : ℝ → Vec3 → ℝ := fun t x => θ x * (h t x - m t / M)
  have sk : Global k := (sθ.comp contDiff_snd).mul
    (ContDiff.sub sh ((sm.comp contDiff_fst).div_const M))
  have pk (t : ℝ) : SpatiallyPeriodic (k t) := by
    intro n x
    simp only [k,pθ n x,ph t n x]
  have mean_k (t : ℝ) : (∫ x in centeredCell, k t x) = 0 := by
    have c1 : IntegrableOn (fun x => θ x * h t x) centeredCell :=
      (sθ.continuous.mul (sh.slice t).continuous).continuousOn.integrableOn_compact
        isCompact_centeredCell
    have c2 : IntegrableOn (fun x => θ x * (m t / M)) centeredCell :=
      (sθ.continuous.mul continuous_const).continuousOn.integrableOn_compact isCompact_centeredCell
    simp only [k,mul_sub]
    rw [integral_sub c1 c2,integral_mul_const]
    change m t - M * (m t / M) = 0
    rw [mul_div_cancel₀ _ posθ.ne',sub_self]
  have k_early {t : ℝ} (ht : t ∈ Ioo a T) (x : Vec3) : k t x = h t x := by
    have eq (y : Vec3) : θ y * h t y = h t y := by
      by_cases hy : y ∈ O
      · rw [h0 ht hy,mul_zero]
      · rw [θ1 y hy,one_mul]
    have mz : m t = 0 := by
      simp only [m,eq]
      exact integral_divergence_centeredCell_eq_zero ((sv.slice t).of_le (by simp)) (pv t)
    simp only [k,mz,zero_div,sub_zero,eq]
  obtain ⟨d₀,sd₀,pd₀,div₀⟩ := antidivergence sk pk
  replace sd₀ : Global d₀ := sd₀
  let d : Velocity := fun t x => clock T t • d₀ t x
  have sd : Global d := ((clock_smooth T).comp contDiff_fst).smul sd₀
  have pd (t : ℝ) : SpatiallyPeriodic (d t) := fun n x => congrArg (clock T t • ·) (pd₀ t n x)
  have div_d (t : ℝ) (x : Vec3) : divergence (d t) x = clock T t * k t x := by
    have c := divergence_smul (clock T t) ((sd₀.slice t).differentiable (by simp) x)
    rw [div₀,mean_k,sub_zero] at c
    exact c
  have late_d (t : ℝ) (ht : T+1 ≤ t) : d t = 0 := by
    funext x
    simp only [d,clock_late ht,zero_smul,Pi.zero_apply]
  let g : Velocity := fun t x => rate v t x + jac v t x (v t x) + gradient (π t) x
  have sg : Global g := (ContDiff.add sv.rate (sv.jac.clm_apply sv)).add (global_gradient sπ)
  have pg (t : ℝ) : SpatiallyPeriodic (g t) := by
    intro n x
    simp only [g,periodic_rate pv t n x,sv.periodic_jac pv t n x,pv t n x,
      (pπ t).gradient ((sπ.slice t).differentiable (by simp)) n x]
  have g0 {t : ℝ} (ht : t ∈ Ioo a T) {x : Vec3} (hx : x ∈ O) : g t x = 0 := by
    have r : rate v t x = timeDerivative T u t x := by
      rw [timeDerivative,derivWithin_of_mem_nhds (Ico_mem_nhds (ha.trans ht.1) ht.2)]
      apply EventuallyEq.deriv_eq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using vu hs hx
    have gr : gradient (π t) x = gradient (p t) x := by
      by_cases hS : x ∈ (periodize Y)ᶜ
      · rw [← gq t x hS]
        have near : π t =ᶠ[𝓝 x] q₀ t := by
          filter_upwards [oO.mem_nhds hx] with y hy
          rw [eπ t (ico ht) y,χ1 y hy,one_smul]
        simp only [gradient,near.fderiv_eq]
      · exact (zero_ne_one ((image_eq_zero_of_notMem_tsupport
          fun hs => hS (subχ hs)).symm.trans (χ1 x hx))).elim
    have j : jac v t x = fderiv ℝ (u t) x := (v_near ht hx).fderiv_eq
    change rate v t x + jac v t x (v t x) + gradient (π t) x = 0
    rw [r,gr,j,vu ht hx]
    exact e.momentum t (inT ht) x
  let f : Velocity := fun t x =>
    (clock T t * θ x) • g t x - rate d t x - jac d t x (d t x)
  have sf : Global f :=
    ((((((clock_smooth T).comp contDiff_fst).mul (sθ.comp contDiff_snd)).smul sg).sub
      sd.rate).sub (sd.jac.clm_apply sd))
  let w : Velocity := fun t x => v t x - d t x
  have sw : Global w := ContDiff.sub sv sd
  let q : Pressure := fun t x => π t x - ∫ y in centeredCell, π t y
  have sq : Global q := ContDiff.sub sπ
    ((smooth_integral (P := ℝ) isCompact_centeredCell sπ).comp contDiff_fst)
  refine ⟨{
    U := U, d := d, f := f, w := w, q := q
    isOpen := oU, subset := KU, shift := shiftU
    smooth_d := sd, smooth_f := sf, smooth_w := sw, smooth_q := sq
    periodic_d := pd
    periodic_f := fun t n x => by
      simp only [f,pθ n x,pg t n x,periodic_rate pd t n x,sd.periodic_jac pd t n x,pd t n x]
    periodic_w := fun t n x => by simp only [w,pv t n x,pd t n x]
    periodic_q := fun t n x => by simp only [q,pπ t n x]
    mean_q := ?_, late := ?_, momentum := ?_, div_w := ?_, agree := ?_, cancel := ?_
    div_d := fun t x hx => by simp only [div_d,k,θ0 x hx,zero_mul,mul_zero] }⟩
  · intro t
    have c : IntegrableOn (π t) centeredCell :=
      (sπ.slice t).continuous.continuousOn.integrableOn_compact isCompact_centeredCell
    have one : (volume : Measure Vec3).real centeredCell = 1 := by
      have m := torusMeasure_univ
      rw [torusMeasure,Measure.restrict_apply_univ] at m
      rw [Measure.real,m,ENNReal.toReal_one]
    simp only [q]
    rw [integral_sub c (continuous_const.continuousOn.integrableOn_compact isCompact_centeredCell),
      setIntegral_const,one,one_smul,sub_self]
  · intro t ht
    refine ⟨late_d t ht.le,?_⟩
    funext x
    have r : rate d t x = 0 := by
      have near : (fun r => d r x) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
        rw [late_d s (le_of_lt hs)]
        rfl
      exact near.deriv_eq.trans (deriv_const t 0)
    simp only [f,clock_late ht.le,r,late_d t ht.le,zero_mul,zero_smul,Pi.zero_apply,map_zero,sub_zero]
  · intro t ht x
    have rw : rate w t x = rate v t x - rate d t x :=
      ((sv.hasRate t x).sub (sd.hasRate t x)).deriv
    have jw : jac w t x = jac v t x - jac d t x := ((sv.hasJac t x).sub (sd.hasJac t x)).fderiv
    have gw : gradient (q t) x = gradient (π t) x := by
      simp only [gradient,q,fderiv_sub_const]
    have gt : (clock T t * θ x) • g t x = g t x := by
      rw [clock_early ht.2.le,one_mul]
      by_cases hx : x ∈ O
      · rw [g0 ht hx,smul_zero]
      · rw [θ1 x hx,one_smul]
    simp only [f,gt,rw,jw,gw,w,g,sub_add_cancel,_root_.sub_apply,map_sub]
    abel
  · intro t ht x
    rw [show divergence (w t) x = _ from divergence_sub ((sv.slice t).differentiable (by simp) x)
      ((sd.slice t).differentiable (by simp) x),div_d,clock_early ht.2.le,one_mul,k_early ht x]
    exact sub_self _
  · intro t ht x hx
    simp only [w,sub_add_cancel]
    exact vu ht (UO hx)
  · intro t x hx
    simp only [f,θ0 x hx,mul_zero,zero_smul]
    abel

end
end FractalPaper.Extend
