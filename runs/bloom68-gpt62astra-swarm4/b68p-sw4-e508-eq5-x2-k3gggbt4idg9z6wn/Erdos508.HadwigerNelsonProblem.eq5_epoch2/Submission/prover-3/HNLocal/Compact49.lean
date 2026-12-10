import Submission.HNLocal.Compact49Kernel

namespace HNLocal.Stencil.Compact49
open Lean

-- Untrusted search heuristic. Its entire output is a tree of site numbers;
-- no computed negative answer, edge, or omitted case is taken on trust.
private structure Info where
  opts : Array (List Nat)
  neighbors : List Nat
  demand : Nat
  deriving Inhabited

private def info : Array Info := (Array.range 49).map fun i =>
  ⟨(Array.range 32).map (fun b => choices (b <<< (5*i)) i),
   (List.range 49).filter (fun j => (adj i).testBit (5*j)),
   if (choices 0 i).length == 5 then 1 else 2⟩
private def pops := #[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5]
private def block (s i : Nat) := (s >>> (5*i)) % 32

private def pressure (s active i : Nat) := Id.run do
  let d := 31 - block s i
  let mut w := 0
  for j in info[i]!.neighbors do
    if active.testBit j then
      let t := 31 - block s j
      w := w + (pops[d &&& t]! * info[j]!.demand * info[i]!.demand * 30) / (pops[t]! * pops[d]!)
  return w

private def best (s active : Nat) (todo : List Nat) := Id.run do
  let mut n := 11
  let mut site := 49
  let mut w := 0
  for i in todo do
    let p := info[i]!.opts[block s i]!.length
    if p == 0 then return i
    if p ≤ n then
      let q := if p == 1 then 0 else pressure s active i
      if p < n || w < q then
        site := i; n := p; w := q
  return site

private structure Hint where
  tree : Expr
  used : Nat

-- Dependencies let the generator discard a split whose child proof didn't
-- need it. `check` still checks the resulting tree from the *weaker* state.
private def build (nil cons node : Expr) : Nat → Nat → Nat → List Nat → List (Nat × Nat) → Except String Hint
  | 0, _, _, _, _ => .error "search exhausted depth"
  | fuel+1, s, active, todo, path => do
    let i := best s active todo
    if i == 49 then throw "unrefuted branch"
    let mut used := 0
    let mut blocked := block s i
    for (j,x) in path do
      if blocked &&& x != 0 && (adj i).testBit (5*j) then
        used := used ||| (1 <<< j)
        blocked := blocked ^^^ (blocked &&& x)
    let mut kids := []
    for x in info[i]!.opts[block s i]! do
      let h ← build nil cons node fuel (put s i x) (active ^^^ (1 <<< i)) (todo.erase i) (path ++ [(i,x)])
      if !h.used.testBit i then return h
      used := used ||| (h.used ^^^ (1 <<< i))
      kids := h.tree :: kids
    return ⟨mkApp2 node (mkRawNatLit i) (kids.foldl (fun ts t => mkApp2 cons t ts) nil),used⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private noncomputable def guide : Tree := by
  run_tac
    let t := mkConst ``Tree
    let nil := mkApp (mkConst ``List.nil [.zero]) t
    let cons := mkApp (mkConst ``List.cons [.zero]) t
    let ids := ((List.range 49).erase 4).erase 8
    match build nil cons (mkConst ``Tree.node) 49 start (2^49-1-2^4-2^8) ids [(4,3),(8,12)] with
    | .ok h => Elab.Tactic.closeMainGoalUsing `compact49 fun _ _ => pure h.tree
    | .error e => throwError "{e}"

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checked : check 49 start guide = true := by decide +kernel

end HNLocal.Stencil.Compact49

namespace HNLocal.Stencil

/-- The physical f54 stencil admits no five-ink assignment with the rim demands. -/
theorem no_assignment_compact (D : Site → Finset Ink) : ¬ Assignment D :=
  Compact49.no_assignment_of_dead (Compact49.sound 49 _ _ Compact49.checked) D

end HNLocal.Stencil
