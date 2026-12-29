import FractalPaper.SeedParentData
import FractalPaper.StageGate

/-! Raw physical input of a single step. The pressure ceiling can be
tightened to the least upper bound before starting the step. The
identity transition recovers the lower bound on the deformation budget. -/

open Set TorusEuler
open scoped InnerProductSpace Real

namespace FractalPaper.Control.Seed
noncomputable section
open Endpoint StepTail

local notation "I(" T ")" => Icc (0 : ℝ) T
variable {L Λ M H B T h : ℝ} {d r : ℕ} {U : Velocity} {X : ℝ → Velocity} {P : Pressure}

def HessUpper (T : ℝ) (P : Pressure) (B : ℝ) : Prop :=
  ∀ t ∈ I(T), ∀ x w, ⟪fderiv ℝ (gradient (P t)) x w,w⟫_ℝ ≤ B * ‖w‖^2

def curvature (T : ℝ) (P : Pressure) : ℝ := sInf {B | HessUpper T P B}

theorem curvature_spec (hT : 0 < T) (hb : HessUpper T P B) :
    HessUpper T P (curvature T P) ∧ curvature T P ≤ B := by
  let S := {C | HessUpper T P C}
  have lo : BddBelow S := by
    refine ⟨⟪fderiv ℝ (gradient (P 0)) 0 north,north⟫_ℝ,?_⟩
    intro C hc
    simpa only [norm_north,one_pow,mul_one] using hc 0 (left_mem_Icc.mpr hT.le) 0 north
  refine ⟨?_,csInf_le lo hb⟩
  intro t ht x w
  by_cases hw : w = 0
  · simp [hw]
  have hp := pow_pos (norm_pos_iff.mpr hw) 2
  rw [← div_le_iff₀ hp]
  exact le_csInf (show S.Nonempty from ⟨B,hb⟩)
    (fun C hc => (div_le_iff₀ hp).mpr (hc t ht x w))

structure InputStep (L M H B T : ℝ) (d : ℕ) (U : Velocity) (X : ℝ → Velocity)
    (P : Pressure) : Prop where
  pos : 0 < T
  short : T ≤ 1
  small : H*T^2 ≤ 1
  slack : B + 1 ≤ H
  flow : IsLabelFlowOn U X I(T)
  smooth : Regular T U
  reg : Regular T P
  periodic : ∀ t ∈ I(T), Period.periodic (2*π) (U t)
  per : ∀ t ∈ I(T), Period.periodic (2*π) (P t)
  div : ∀ t ∈ I(T), ∀ x, divergence (U t) x = 0
  poisson : ∀ t ∈ I(T), ∀ x, divergence (gradient (P t)) x =
    -LinearMap.trace ℝ Vec3 ((fderiv ℝ (U t) x).comp (fderiv ℝ (U t) x)).toLinearMap
  band : ∀ t ∈ I(T), ChartBand (2*π) L (U t)
  hess : HessUpper T P B
  size : ∀ t ∈ I(T), ∀ x, ‖U t x‖ ≤ M^(1/100:ℝ)
  grad : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (U t) x‖ ≤ M^(1/100:ℝ)
  forward : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ M^(1/100:ℝ)
  backward : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (X t 0) x‖ ≤ M^(1/100:ℝ)
  residual : ∀ t ∈ I(T), ∀ x, ‖momentumResidual I(T) U P t x‖ ≤ L^(-2*(d:ℝ))
  resgrad : ∀ t ∈ I(T), ∀ x, ‖fderiv ℝ (momentumResidual I(T) U P t) x‖ ≤ L^(-2*(d:ℝ))

namespace InputStep

theorem residual_scale (sc : Scale L Λ h d r) : L^(-2*(d:ℝ)) = h^4 := by
  rw [sc.wave_base, ← Real.rpow_mul_natCast sc.pos.le]
  congr 1
  push_cast
  ring

variable (a : InputStep L M H B T d U X P)
include a

theorem one : 1 ≤ M^(1/100:ℝ) := by
  have h₀ : (0 : ℝ) ∈ I(T) := left_mem_Icc.mpr a.pos.le
  have he : X 0 0 = id := funext (a.flow.initial 0 h₀)
  have hb := a.forward 0 h₀ 0
  rwa [he,fderiv_id,ContinuousLinearMap.norm_id] at hb

theorem parent (sc : Scale L Λ h d r) : Parent L M H (curvature T P) h T U X P := by
  obtain ⟨hess,hb⟩ := curvature_spec a.pos a.hess
  have hr := a.residual
  have hd := a.resgrad
  rw [residual_scale sc] at hr hd
  have bound : curvature T P + h^4 ≤ H :=
    (add_le_add hb (pow_le_one₀ sc.hpos.le sc.h_le)).trans a.slack
  exact {
    bg := {
      pos := a.pos
      short := a.short
      freq := sc.one_le
      size := a.one
      small := a.small
      flow := a.flow
      smooth := a.smooth
      per := a.periodic
      div := a.div
      band := a.band
      grad := a.grad
      forward := a.forward
      backward := a.backward
      upper := curvature_upper_of_residual a.pos a.flow a.smooth a.reg
        (fun _ _ _ => rfl) hess hd bound }
    reg := a.reg
    per := a.per
    size := a.size
    hess := hess
    small := hr
    poisson := a.poisson }

end InputStep
end
end FractalPaper.Control.Seed
