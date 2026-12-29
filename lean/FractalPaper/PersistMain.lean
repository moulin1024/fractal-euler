import FractalPaper.PersistDecay
import FractalPaper.PersistMoments
import FractalPaper.Program
import FractalPaper.ExistMain

/-! The continuation criteria of the paper: the Osgood criterion for the
stretching integral, the dyadic criterion, the global moments and the adaptive
moment. The first theorem isolates the use of the local theory. The second one
inserts the local existence and uniqueness theorems. -/

namespace FractalPaper

/-- The continuation criteria from local existence and uniqueness. -/
theorem continuation_inputs (ex : ForcedLocalExistence) (un : ForcedUniqueness) :
    ContinuationInputs where
  osgood := Persist.osgood_continuation ex un
  dyadic := Persist.dyadic_continuation ex un
  global_moments := Persist.global_continuation ex un
  adaptive := Persist.adaptive_continuation ex un

/-- The continuation criteria without any hypothesis. -/
theorem continuation_inputs_proved : ContinuationInputs :=
  continuation_inputs Exist.forced_local_existence Exist.forced_uniqueness

end FractalPaper
