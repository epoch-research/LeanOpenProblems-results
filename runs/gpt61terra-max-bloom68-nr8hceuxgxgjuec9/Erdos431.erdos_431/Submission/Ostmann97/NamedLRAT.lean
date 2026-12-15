import Mathlib.Tactic.Sat.FromLRAT

/-!
An LRAT proof generator that names small subformulas of the input CNF.
These names keep the membership proofs for individual input clauses small.
Every emitted definition and theorem is checked by the Lean kernel; the input
CNF and LRAT trace are untrusted.
-/
open Lean Elab Term Command
open Mathlib.Tactic.Sat

namespace OstmannNamedLRAT

inductive FormulaTree where
  | leaf (start stop : Nat) (name expanded : Expr)
  | branch (start stop : Nat) (name : Expr) (left right : FormulaTree)

def FormulaTree.expr : FormulaTree → Expr
  | .leaf _ _ e _ => e
  | .branch _ _ e _ _ => e

partial def makeTree (proofName : Name) (arr : Array (Array Int))
    (start stop : Nat) (top : Bool) : MetaM FormulaTree := do
  let id := if top then proofName ++ `cnf
    else proofName ++ Name.mkSimple s!"sub_{start}_{stop}"
  let len := stop - start
  if len == 0 then throwError "empty subtree"
  if len ≤ 32 then
    let expanded := buildConj arr start stop
    addDecl <| Declaration.defnDecl {
      name := id, levelParams := [], type := mkConst ``Sat.Fmla,
      value := expanded, hints := .abbrev, safety := .safe }
    return .leaf start stop (Lean.mkConst id) expanded
  else
    let mid := start + len / 2
    let l ← makeTree proofName arr start mid false
    let r ← makeTree proofName arr mid stop false
    let expanded := mkApp2 (mkConst ``Sat.Fmla.and) l.expr r.expr
    addDecl <| Declaration.defnDecl {
      name := id, levelParams := [], type := mkConst ``Sat.Fmla,
      value := expanded, hints := .abbrev, safety := .safe }
    return .branch start stop (Lean.mkConst id) l r

partial def makeDatabase (proofName : Name) (arr : Array (Array Int))
    (ctx : Expr) (tree : FormulaTree) (p : Expr)
    (acc : Nat × Std.HashMap Nat Mathlib.Tactic.Sat.Clause) : MetaM
      (Nat × Std.HashMap Nat Mathlib.Tactic.Sat.Clause) := do
  match tree with
  | .leaf start stop _ expanded =>
    let leafName := proofName ++ Name.mkSimple s!"leaf_{start}_{stop}"
    addDecl <| Declaration.thmDecl {
      name := leafName, levelParams := [],
      type := mkApp2 (mkConst ``Sat.Fmla.subsumes) ctx expanded, value := p }
    return buildClauses arr ctx start stop expanded (Lean.mkConst leafName) acc
  | .branch _ _ _ left right =>
    let pl := mkApp4 (mkConst ``Sat.Fmla.subsumes_left) ctx left.expr right.expr p
    let pr := mkApp4 (mkConst ``Sat.Fmla.subsumes_right) ctx left.expr right.expr p
    let acc ← makeDatabase proofName arr ctx left pl acc
    makeDatabase proofName arr ctx right pr acc

elab "named_lrat_proof " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let cnf ← unsafe evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (mkConst ``String) lrat
    let Std.Internal.Parsec.ParseResult.success _ (_, arr) :=
      Mathlib.Tactic.Sat.Parser.parseDimacs ⟨_, cnf.startPos⟩
      | throwError "parse CNF failed"
    let Std.Internal.Parsec.ParseResult.success _ steps :=
      Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_, lrat.startPos⟩
      | throwError "parse LRAT failed"
    if arr.isEmpty then throwError "empty CNF"
    let tree ← makeTree name arr 0 arr.size true
    let ctx := tree.expr
    let initial := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
    let mut db := (← makeDatabase name arr ctx tree initial default).2
    let mut done := false
    for step in steps do
      match step with
      | .del ids => db := ids.foldl (·.erase ·) db
      | .add id lits hints =>
        let clause := buildClause lits
        let proof ← match buildProofStep db lits hints ctx clause with
          | .ok e => pure e
          | .error msg => throwError "LRAT step {id}: {msg}"
        let decl := if lits.isEmpty then name else name ++ Name.mkSimple s!"step_{id}"
        addDecl <| Declaration.thmDecl {
          name := decl, levelParams := [],
          type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx clause, value := proof }
        if lits.isEmpty then
          done := true
          break
        db := db.insert id { lits := lits, expr := clause, proof := Lean.mkConst decl }
    unless done do throwError "LRAT proof did not derive the empty clause"

end OstmannNamedLRAT
