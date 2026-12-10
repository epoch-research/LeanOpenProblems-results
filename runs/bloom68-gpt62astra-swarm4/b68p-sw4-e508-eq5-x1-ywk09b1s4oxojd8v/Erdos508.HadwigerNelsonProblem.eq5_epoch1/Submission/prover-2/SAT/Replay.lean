import Submission.SAT.Encoding

/-!
# Embedded RUP replay

`patch_refutation` reads geometric input rules and LRAT addition lines. It
emits a proof of `Entails mode []`, not a proposition about running a checker.
Each source clause is an application of `Encoding.given`, with `rfl` checking
the geometric side condition. Each derived clause is a named kernel theorem.
The proof-term construction for a RUP step below is adapted from Mario
Carneiro's `Mathlib.Tactic.Sat.FromLRAT` (Apache 2.0); here its context is
`Start mode`, and earlier derivations are referenced by name to bound sharing.
-/

namespace SAT.Replay
open Lean Meta Encoding
open Std (HashMap)

private structure Line where
  lits : Array Int
  expr : Expr
  proof : Expr

/-- Assume all literals of the new clause false. Follow the hints, using their
clause proofs as functions, until a fully falsified clause yields `False`. -/
private def rup (db : HashMap Nat Line) (mode : Expr) (ns pf : Array Int) (goal : Expr) :
    Except String Expr := do
  let mut lams := #[]
  let mut args := #[]
  let mut refs : HashMap Nat (Line × Nat) := {}
  for i in pf do
    if i ≤ 0 then throw "RAT is not a RUP hint"
    let id := i.toNat
    let some cl := db[id]? | throw s!"unknown clause {id}"
    unless refs.contains id do
      lams := lams.push (mkApp2 (mkConst ``Entails) mode cl.expr)
      args := args.push cl.proof
      refs := refs.insert id (cl,args.size)
  let n := args.size
  let mut close :=
    (mkAppN · args) ∘ lams.foldr (mkLambda `cl default) ∘
    mkLambda `v default (mkConst ``Sat.Valuation) ∘
    mkLambda `hyp default (mkApp2 (mkConst ``Start) mode (mkBVar 0))
  let v d := mkBVar (d+1)
  let mut clause := goal
  let mut depth := 0
  let mut assigned : HashMap Int Nat := {}
  lams := #[]
  for x in ns do
    let lit := clause.appFn!.appArg!
    clause := clause.appArg!
    lams := lams.push (mkApp2 (mkConst ``Sat.Valuation.neg) (v depth) lit)
    depth := depth+1
    assigned := assigned.insert x depth
  close := close ∘ lams.foldr (mkLambda `h default)
  for i in pf do
    let some (cl,level) := refs[i.toNat]? | throw "missing reference"
    let mut unit := none
    for x in cl.lits do
      unless assigned.contains x do
        if unit.isSome then throw s!"not unit, hint {i}"
        depth := depth+1
        unit := some x
    let mut pr := mkApp2 (mkBVar (depth+n+2-level)) (v depth) (mkBVar depth)
    for x in cl.lits do
      pr := mkApp pr (mkBVar (match assigned[x]? with | some k => depth-k | none => 0))
    let some x := unit | return close pr
    let lit := toExpr (Sat.Literal.ofInt x)
    let opp := toExpr (Sat.Literal.ofInt (-x))
    let w := v (depth-1)
    let app := mkApp3 (mkConst ``Sat.Valuation.by_cases) w opp
      (mkLambda `h default (mkApp2 (mkConst ``Sat.Valuation.neg) w lit) pr)
    let dom := mkApp2 (mkConst ``Sat.Valuation.neg) w opp
    close := fun e => close (mkApp app (mkLambda `h default dom e))
    assigned := assigned.insert (-x) depth
  throw "hints exhausted without reaching False"

private def readRule : List Nat → Except String (Rule × Expr)
  | [0,t,p] => .ok (.cover t p, mkApp2 (mkConst ``Rule.cover) (toExpr t) (toExpr p))
  | [1,p,b] => .ok (.rich p b, mkApp2 (mkConst ``Rule.rich) (toExpr p) (toExpr b))
  | [2,t,p,q,c] => .ok (.apart t p q c, mkApp4 (mkConst ``Rule.apart) (toExpr t) (toExpr p) (toExpr q) (toExpr c))
  | [3,j,b] => .ok (.anchor j b, mkApp2 (mkConst ``Rule.anchor) (toExpr j) (toExpr b))
  | [4,t,p,b] => .ok (.zone t p b, mkApp3 (mkConst ``Rule.zone) (toExpr t) (toExpr p) (toExpr b))
  | _ => .error "unknown input rule"

private def prove (name : Name) (m : Nat) (src trace : String) : MetaM Unit := do
  let mode := mkRawNatLit m
  let mut db : HashMap Nat Line := {}
  let mut id := 0
  let save (nm : Name) (cl pr : Expr) := addDecl <| .thmDecl {
    name := nm, levelParams := [], type := mkApp2 (mkConst ``Entails) mode cl, value := pr }
  let tt ← mkEqRefl (mkConst ``Bool.true)
  for line in src.splitOn "\n" do
    unless line.isEmpty do
      let some nums := (line.splitOn " ").mapM String.toNat? | throwError "bad rule data"
      let .ok (r,e) := readRule nums | throwError "bad rule"
      let lits := (r.clause m).toArray.map fun
        | .pos n => (n+1 : Nat)
        | .neg n => -((n+1 : Nat) : Int)
      let cl := Mathlib.Tactic.Sat.buildClause lits
      id := id+1
      let nm := (name ++ `input).appendIndexAfter id
      save nm cl (mkApp3 (mkConst ``given) mode e tt)
      db := db.insert id ⟨lits,cl,mkConst nm⟩
  let .success _ steps := Mathlib.Tactic.Sat.Parser.parseLRAT ⟨_, trace.startPos⟩
    | throwError "invalid LRAT"
  for step in steps do
    match step with
    | .del ids => db := ids.foldl (·.erase ·) db
    | .add k lits hints =>
      let cl := Mathlib.Tactic.Sat.buildClause lits
      let .ok pr := rup db mode lits hints cl | throwError m!"invalid RUP at clause {k}"
      if lits.isEmpty then save name cl pr; return
      let nm := (name ++ `rup).appendIndexAfter k
      save nm cl pr
      db := db.insert k ⟨lits,cl,mkConst nm⟩
  throwError "no contradiction"

open Elab Command in
elab "patch_refutation " nm:ident m:num inputs:str proof:str : command => do
  let name := (← getCurrNamespace) ++ nm.getId
  liftTermElabM do prove name m.getNat inputs.getString proof.getString

end SAT.Replay
