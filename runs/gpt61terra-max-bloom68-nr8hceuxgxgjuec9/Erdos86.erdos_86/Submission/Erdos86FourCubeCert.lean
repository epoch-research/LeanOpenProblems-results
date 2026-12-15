import Mathlib.Tactic.Sat.FromLRAT
/-!
# LRAT proof reconstruction

The command uses Mathlib's `fromLRATAux` to reconstruct an ordinary Lean
propositional proof from untrusted strings.  The reconstructed proof is checked
by the kernel.  There is no `native_decide` or native-checker axiom.
-/
open Lean Lean.Elab Lean.Elab.Command Lean.Elab.Term

/-- Build a kernel proof of `ctx.proof []` from an LRAT trace. -/
elab "lrat_unsat " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let cnf ← unsafe evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (mkConst ``String) lrat
    let (_, ctx, _, proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf lrat name
    let formulaName := name ++ `formula
    addDecl <| Declaration.defnDecl {
      name := formulaName, levelParams := [], type := mkConst ``Sat.Fmla,
      value := ctx, hints := .abbrev, safety := .safe }
    let type ← Lean.Meta.inferType proof
    addDecl <| Declaration.thmDecl { name := name, levelParams := [], type, value := proof }
