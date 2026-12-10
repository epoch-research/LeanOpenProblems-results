import Submission.Hexagon.KernelBase
import Submission.Hexagon.Data
import Submission.Hexagon.Packed
import Lean

/-! An untrusted LRUP proof compiler for the **ordinary Lean kernel**. A named
lemma is introduced for each input or derived clause. Each proof is small and
may use only geometric inputs or earlier lemmas. No native decider/axiom.
The deletion rows only controlled solver memory and are not needed here. -/
set_option autoImplicit true

open Lean Elab Command
namespace Hexshort.Kernel
namespace Build

private def nameOf (id : Nat) := Name.str `Hexshort.Kernel s!"c{id}"

/-- The hypothesis that this signed, one-based DIMACS literal is false. -/
private def wrong (l : Int) (depth : Nat) : Expr :=
  mkApp2 (mkConst (if l > 0 then ``Neg else ``Pos)) (mkBVar depth) (mkRawNatLit (l.natAbs-1))

private def close (lam : Bool) (c : Array Int) (body : Expr) : Expr := Id.run do
  let bind := if lam then mkLambda else mkForall
  let mut e := body
  for h in [:c.size] do
    let j := c.size-1-h
    e := bind `h default (wrong (c.getD j 0) j) e
  return bind `s default (mkConst ``Model) e

/-- Apply the proved row to falsity hypotheses in its actual (not sorted)
order. Conversion of this little closed row is checked by definitional equality. -/
private def baseProof (key : List Int) (c : Array Int) : Except String Expr := do
  let raw := L.clause (row key)
  let mut e := mkApp2 (mkConst ``input) (mkBVar c.size) (toExpr key)
  for (v,b) in raw do
    let l : Int := if b then (v+1 : Nat) else -(v+1 : Nat)
    let some h := c.idxOf? l | throw s!"missing literal {l} at row {key}"
    e := mkApp e (mkBVar (c.size-1-h))
  return close true c e

private def wrap (c : Array Int) (locals : Array (Expr × Expr)) (body : Expr) : Expr :=
  close true c (locals.foldr (fun (ty,pr) e => mkLet `h ty pr e true) body)

/-- Under the falsified conclusion, walk through the LRUP hints. A unit
produces a new local falsity hypothesis for its opposite literal. -/
private def step (db : Array (Array Int)) (id : Nat) (c : Array Int) (hs : List Nat) : Except String Expr := do
  let mut atDepth : Std.HashMap Int Nat := {}
  let mut depth := 0
  for l in c do
    depth := depth+1; atDepth := atDepth.insert l depth
  let mut locals := #[]
  for h in hs do
    if h == 0 || h >= id then throw s!"bad antecedent {h}"
    let d := db.getD (h-1) #[]
    if d.any (fun l => atDepth.contains (-l)) then continue
    let holes := d.filter (!atDepth.contains ·)
    if holes.size > 1 then throw s!"non-unit antecedent {h}"
    let scope := depth + holes.size
    let mut e := mkApp (mkConst (nameOf h)) (mkBVar scope)
    for l in d do
      e := mkApp e <| mkBVar (scope - atDepth.getD l scope)
    if holes.isEmpty then return wrap c locals e
    let u := holes.getD 0 0
    let f := mkLambda `h default (wrong u depth) e
    let f := if u > 0 then mkApp3 (mkConst ``force) (mkBVar depth) (mkRawNatLit (u.natAbs-1)) f else f
    locals := locals.push (wrong (-u) depth,f)
    depth := depth+1; atDepth := atDepth.insert (-u) depth
  throw "hints did not derive a conflict"

private def ints (s : String) : List Int := (s.splitOn " ").filterMap String.toInt?

elab "hex_chunk " first:num jobsText:str : command => do
  let decode (s : String) : CommandElabM (Array String) := do
    match Hexshort.Build.unpack s with
    | .ok data => return ((data.splitOn "\n").filter (· != "")).toArray
    | .error msg => throwError "hex_chunk: {msg}"
  -- Keep empty lines in the clause database: the last row is the empty clause.
  let db ← match Hexshort.Build.unpack Hexshort.Build.clausesPacked with
    | .ok data => pure ((data.splitOn "\n").toArray.map fun v => (ints v).toArray)
    | .error msg => throwError "hex_chunk: {msg}"
  let jobs ← decode jobsText.getString
  let mut id := first.getNat
  for line in jobs do
    let c := db.getD (id-1) #[]
    let f := ints line
    let res := if line.startsWith "i " then baseProof f c else step db id c (f.map Int.natAbs)
    let p ← match res with | .ok p => pure p | .error s => throwError "hex_clause {id}: {s}"
    liftCoreM <| addDecl <| .thmDecl { name := nameOf id, levelParams := [], type := close false c (mkConst ``False), value := p }
    id := id+1

end Build
end Hexshort.Kernel
