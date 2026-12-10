import Submission.Tables.Resolution
import Lean

/-! # Proof-producing certificate reader

One line per clause, numbered from zero. In the first five forms the initial
number selects a `Source` constructor in declaration order. Relation IDs
pack the kind and coordinates in radices 2,7,6,2,6. For return edges the
slot field selects hub/back/next/prev. `5 j l h ...` starts at line `j`,
then resolves successively with line `h` at atom `l/2`; the low bit gives
its polarity in the accumulator. These are backward resolution chains from
trimmed CaDiCaL RUP proofs. The proofs use no SAT oracle in Lean.

The reader only constructs ordinary theorem declarations. Each initial
clause must typecheck by `source_claim`, and each inference by
`resolve_claim`, at the claimed *concrete* bitsets. The last clause has to
be empty. Thus parsing, packing and the original search are all untrusted.
-/

namespace Erdos508.Tables.Checked
open Lean Elab Command

private def siteOf (s : Nat) : Site :=
  if s < 7 then .fixed (Fin.ofNat 7 s)
  else if s < 91 then .cell (Fin.ofNat 2 ((s-7)/42)) (Fin.ofNat 7 ((s-7)/6)) (Fin.ofNat 6 (s-7))
  else .selector

private def unpack (r : Nat) :=
  (r/1008, Fin.ofNat 2 (r/504), r/72%7, Fin.ofNat 6 (r/12), Fin.ofNat 2 (r/6), Fin.ofNat 6 r)

private def edgeOf (r : Nat) : Edge := Id.run do
  let (kind,a,i,k,b,l) := unpack r
  let i₆ := Fin.ofNat 6 i
  let ret : Return := match k.val with
    | 0 => .hub i₆ | 1 => .back i₆ | 2 => .next i₆ | _ => .prev i₆
  return match kind with
    | 0 => .pin a (Fin.ofNat 7 i) k
    | 1 => .row a (Fin.ofNat 7 i) k
    | 2 => .rim a i₆ k
    | 3 => .spoke a i₆ k
    | 4 => .inclusion a ret
    | 5 => .menu a ret b l
    | _ => .hubCone a k

private def tripleOf (r : Nat) : Triple := Id.run do
  let (kind,a,i,k,_,_) := unpack r
  return match kind with
    | 0 => .cone a (Fin.ofNat 6 i) k | 1 => .change k | _ => .diverse a

private def input : List Nat → Option Source
  | [0,s] => some (.domain (siteOf s))
  | [1,r,m,n] => some (.ban₂ (edgeOf r) (Fin.ofNat 32 m) (Fin.ofNat 32 n))
  | [2,r,d,m] => some (.support₂ (edgeOf r) (d != 0) (Fin.ofNat 32 m))
  | [3,r,p,m,n] => some (.ban₃ (tripleOf r) (Fin.ofNat 32 p) (Fin.ofNat 32 m) (Fin.ofNat 32 n))
  | [4,r,d,p,m] => some (.support₃ (tripleOf r) (d != 0) (Fin.ofNat 32 p) (Fin.ofNat 32 m))
  | _ => none

private structure Fact where
  clause : Clause
  proof : Expr

private def chain (q : Bool) (facts : Array Fact) (curr : Fact) : List Nat → CommandElabM Fact
  | [] => pure curr
  | l :: j :: rest => do
    let some old := facts[j]? | throwError "missing resolution parent {j}"
    let (pos, neg) := if l % 2 = 0 then (curr, old) else (old, curr)
    let i := l/2
    let proof := mkAppN (mkConst ``resolve_claim) #[toExpr q, toExpr i, toExpr pos.clause,
      toExpr neg.clause, pos.proof, neg.proof]
    chain q facts ⟨resolve i pos.clause neg.clause, proof⟩ rest
  | [_] => throwError "incomplete resolution step"

elab "sweep_proof " n:ident qnum:num txt:str : command => do
  let name := (← getCurrNamespace) ++ n.getId
  let aux := mkPrivateName (← getEnv) name
  let lines := txt.getString.splitOn "\n"
  let count := lines.length
  let q := qnum.getNat != 0
  let mut facts : Array Fact := #[]
  for line in lines do
    let some ns := (line.splitOn " ").mapM String.toNat? | throwError "non-numeric certificate line"
    let f ← match ns with
      | 5 :: j :: rest => do
        let some start := facts[j]? | throwError "missing first resolution parent {j}"
        chain q facts start rest
      | _ => do
        let some s := input ns | throwError "unknown input clause"
        pure ⟨s.clause q, mkApp2 (mkConst ``source_claim) (toExpr q) (toExpr s)⟩
    let i := facts.size
    let last := i+1 == count
    let declName := if last then name else Name.num aux i
    if last && (f.clause.pos != 0 || f.clause.neg != 0) then throwError "final clause is not empty"
    let type := mkApp2 (mkConst ``Claim) (toExpr q) (toExpr (if last then ⟨0,0⟩ else f.clause : Clause))
    liftCoreM <| addDecl (.thmDecl {name := declName, levelParams := [], type, value := f.proof})
    facts := facts.push ⟨f.clause, mkConst declName⟩

end Erdos508.Tables.Checked
