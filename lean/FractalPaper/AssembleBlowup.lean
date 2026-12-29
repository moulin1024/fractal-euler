import FractalPaper.ExistMain
import FractalPaper.ExtendSample

/-! Theorem 2.1 without remaining hypotheses. The family is the one of the
physical construction, the continuation across the regular region uses the
forced local theory. -/
open Set Filter TorusEuler
open scoped NNReal

namespace FractalPaper
open Bands

theorem prescribed_dimension : PrescribedDimension := by
  intro v hv z D hD
  have hd : (D:ℝ) ∈ Icc (0:ℝ) 3 := ⟨D.2,by exact_mod_cast hD⟩
  obtain ⟨p₀,W,_,_,⟨F⟩⟩ := exists_family hv z hd
  obtain ⟨N,hN⟩ := (F.sequence_of_local_theory Exist.forced_local_existence
    Exist.forced_uniqueness).exists
  exact ⟨_,_,hN⟩

end FractalPaper
