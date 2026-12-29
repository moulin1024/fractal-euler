import FractalPaper.ControlCenter
import TorusEuler.CurlProjection
import TorusEuler.AffinePropagation

/-! Physical and moving coordinates in the finite-shear transfer.
Indices 0,1,2 denote the amplitude, covector and cross-product axes. -/
open Set Filter TorusEuler InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Real

namespace FractalPaper.Handover
noncomputable section

set_option maxHeartbeats 850000

abbrev Mat := Fin 3 → Fin 3 → ℝ
abbrev Col := Fin 3 → ℝ
abbrev Axes := Fin 3 → Vec3
abbrev Op := Vec3 →L[ℝ] Vec3

def axes (a k : Vec3) : Axes :=
  ![NormedSpace.normalize a, NormedSpace.normalize k,
    cross3 (NormedSpace.normalize a) (NormedSpace.normalize k)]

def entries (o : Axes) (A : Op) : Mat := fun i j => ⟪o i,A (o j)⟫_ℝ

def spin (A : Mat) : Mat :=
  ![![0, -A 1 0, A 2 0], ![A 1 0, 0, A 1 2], ![-A 2 0, -A 1 2, 0]]

def stretch (l : ℝ) : Col := ![l,1,1]

def conj (l Ω : ℝ) (A : Mat) : Mat := fun i j =>
  A i j * stretch l j / (Ω * stretch l i)

def frozenB (κ : ℝ) : Mat := ![![0,1,0], ![0,0,0], ![κ,0,0]]
def frozenD : Mat := ![![0,1,0], ![1,0,0], ![0,0,0]]

def shearEntry (G : ℝ) : Mat := ![![0,G,0], ![0,0,0], ![0,0,0]]

def mv (A : Mat) (v : Col) : Col := fun i => ∑ j, A i j * v j
def dot (u v : Col) : ℝ := ∑ i, u i * v i
def tr (A : Mat) : Mat := fun i j => A j i

structure Pair (I : Set ℝ) (A : ℝ → Op) (a k : ℝ → Vec3) : Prop where
  covector : ∀ t ∈ I, HasDerivWithinAt k (-(A t).adjoint (k t)) I t
  wave : ∀ t ∈ I, HasDerivWithinAt a (affineWaveAmplitudeOperator (A t) (k t) (a t)) I t
  ortho : ∀ t ∈ I, ⟪k t,a t⟫_ℝ = 0
  apos : ∀ t ∈ I, 0 < ‖a t‖
  kpos : ∀ t ∈ I, 0 < ‖k t‖

structure Rotating (I : Set ℝ) (o : ℝ → Axes) (C : ℝ → Mat) : Prop where
  orth : ∀ t ∈ I, Orthonormal ℝ (o t)
  skew : ∀ t ∈ I, ∀ i j, C t i j = -C t j i
  rate : ∀ t ∈ I, ∀ i, HasDerivWithinAt (fun u => o u i) (∑ j, C t j i • o t j) I t

structure Close (A B : Mat) (δ : ℝ) : Prop where
  bound : ∀ i j, |A i j - B i j| ≤ δ

def zeta (l : ℝ) (o : Axes) (k : Vec3) : Col := fun i => stretch l i * ⟪o i,k⟫_ℝ
def amp (l M : ℝ) (o : Axes) (a : Vec3) : Col := fun i => l/M * ⟪o i,a⟫_ℝ / stretch l i
def metric (l : ℝ) (p : Col) : Col := fun i => p i / (stretch l i)^2
def rhs (l : ℝ) (B D : Mat) (p y : Col) : Col := fun i =>
  -mv D y i + dot p (mv (B+D) y) / dot p (metric l p) * metric l p i

structure Scaled (T l : ℝ) (B D : ℝ → Mat) (p y : ℝ → Col) : Prop where
  covector : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun u => p u i) (-mv (tr (B t)) (p t) i) (Icc 0 T) t
  wave : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun u => y u i) (rhs l (B t) (D t) (p t) (y t) i) (Icc 0 T) t
  ortho : ∀ t ∈ Icc 0 T, dot (p t) (y t) = 0

end
end FractalPaper.Handover
