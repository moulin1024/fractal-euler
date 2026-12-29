import FractalPaper
import TorusEuler.MainTheorem

/-! Reject extra axioms and theorem dependencies on untrusted constants.
The counters include generated auxiliary declarations. They do not measure
how many paper statements have been verified. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut paper : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`FractalPaper).isPrefixOf m then
      for c in env.header.moduleData[i]!.constNames do
        match env.find? c with
        | some (.axiomInfo _) => bad := bad.push (c, #[c])
        | some (.thmInfo _) =>
          paper := paper + 1
          let ax ← liftCoreM (collectAxioms c)
          if ax.any (!allowed.contains ·) then bad := bad.push (c, ax)
        | _ => pure ()
  let up ← liftCoreM (collectAxioms ``TorusEuler.theorem11)
  if up.any (!allowed.contains ·) then bad := bad.push (``TorusEuler.theorem11, up)
  if paper == 0 then throwError "empty local module group"
  if bad.isEmpty then
    logInfo m!"axiom gate passed: FractalPaper {paper}, TorusEuler.theorem11"
  else throwError "axiom gate failed: {bad}"
