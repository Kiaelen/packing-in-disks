import Lean
import Lean.Replay

/-!
Offline audit in a second invocation of Lean's own kernel.
Import only SquareGrid's external dependencies. Rebuild all six modules
from their declaration data in dependency order, rejecting axioms, unsafe
or partial constants and declarations already present in the environment.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := ["SquareGrid","GridBounds","IntegerGrid","GridCutoff","ElevenData","Eleven"]
  let (first, _) ← readModuleData (← findOLean "SquareGrid".toName)
  let mut env ← importModules first.imports {}
  let mut total := 0
  for file in modules do
    let (md, _) ← readModuleData (← findOLean file.toName)
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for c in md.constants do
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"unexpected non-kernel declaration {c.name}"
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"unexpected axiom {c.name}"
      if env.contains c.name || batch.contains c.name then
        throw <| IO.userError s!"duplicate declaration {c.name}"
      batch := batch.insert c.name c
    env ← Environment.replay batch env
    total := total + batch.size
    IO.println s!"PASS {file} ({batch.size} declarations)"
  for theoremName in ["SquareGrid.all_dyadic_levels", "SquareGrid.monotone_grid",
      "SquareGrid.rectangular_cutoff", "Eleven.certified", "Eleven.strict_upper"] do
    if !env.contains theoremName.toName then
      throw <| IO.userError s!"missing result {theoremName}"
  IO.println s!"PASS kernel replay: {total} declarations, no skips"

