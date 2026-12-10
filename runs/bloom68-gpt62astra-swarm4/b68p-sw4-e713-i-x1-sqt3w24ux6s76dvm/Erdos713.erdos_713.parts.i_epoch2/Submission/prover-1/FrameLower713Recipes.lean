import Submission.FrameLower713Counting

/-!
# Exceptional configurations in an ordered quadrangle

The three layers construct the six sides, three diagonal points, then the two
lines of `J` respectively. A failed construction names a missing ordered pair.
A collinear triple names the omitted corner. A collision names the equal point
and line. For each of these faults `recipes` has a short reconstruction program.
`recipes_valid` checks every prerequisite and incidence, including **distinctness
of the inputs at every forced join/meet**. All finite checks use kernel reduction.
-/

namespace FrameLower713
open Fano713.Label hiding D
open Finset

/-- An input pair for each constructed label. Inputs at corners are unused. -/
def inputs (i : Lab) : Lab × Lab :=
  match i.val with
  | 7 => (A,B) | 8 => (A,C) | 9 => (A,Fano713.Label.D)
  | 10 => (B,C) | 11 => (B,Fano713.Label.D) | 12 => (C,Fano713.Label.D)
  | 4 => (AB,CD) | 5 => (AC,BD) | 6 => (AD,BC)
  | 13 => (X,Y) | 14 => (Y,Z) | _ => (A,A)

def layer (i : Lab) : ℕ :=
  if i.val < 4 then 0 else if i.val < 7 then 2 else if i.val < 13 then 1 else 3

/-- Directed construction dependence, then its undirected incidence closure. -/
def Feeds (u : ℕ) (i j : Lab) : Prop :=
  0 < layer j ∧ layer j ≤ u ∧ (i = (inputs j).1 ∨ i = (inputs j).2)

instance {u i j} : Decidable (Feeds u i j) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Edge (u : ℕ) (i j : Lab) : Prop := Feeds u i j ∨ Feeds u j i

instance {u i j} : Decidable (Edge u i j) := inferInstanceAs (Decidable (_ ∨ _))

theorem edge_three_iff_J (i j : Lab) : Edge 3 i j ↔ Fano713.J.Adj i j := by decide +revert

inductive Fault where
  | missing (target : Lab)
  | collinear (omitted : Lab)
  | clash (point line : Lab)
  deriving DecidableEq, Repr

namespace Fault

/-- Incidences available at a fault. We use `XY` as a spare slot to store the
line witnessing a collinear triple: no diagonal has been requested in that case. -/
def Available : Fault → Lab → Lab → Prop
  | missing t, i, j => Edge (layer t - 1) i j
  | collinear t, i, j => i = XY ∧ j.val < 4 ∧ j ≠ t
  | clash .., i, j => Edge 3 i j

instance (t : Fault) (i j : Lab) : Decidable (t.Available i j) := by
  cases t <;> unfold Available <;> infer_instance

/-- Only these same-role inequalities are used for reconstruction. -/
def Apart : Fault → Lab → Lab → Prop
  | missing t, i, j => layer t = 3 ∧ i ≠ j ∧ layer i = 1 ∧ layer j = 1
  | collinear _, _, _ => False
  | clash .., i, j => i ≠ j ∧ ((i.val < 7 ∧ j.val < 7) ∨ (layer i = 1 ∧ layer j = 1))

instance (t : Fault) (i j : Lab) : Decidable (t.Apart i j) := by
  cases t <;> unfold Apart <;> infer_instance

/-- Exactly the local hypotheses consumed by an instruction. -/
def Supports (t : Fault) : Cmd → Prop
  | .free _ => True
  | .miss i j => match t with
    | missing k => (i,j) = inputs k
    | _ => False
  | .near i j => t.Available i j
  | .cross i j k => t.Apart i j ∧ t.Available i k ∧ t.Available j k
  | .copy i j => t = clash i j ∨ t = clash j i

instance (t : Fault) (c : Cmd) : Decidable (t.Supports c) := by
  cases c <;> cases t <;> unfold Supports <;> infer_instance

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (L : Lab → V) (t : Fault)
open DesignTrim713

/-- Semantic content of the fault, independent of any particular program. -/
structure Holds : Prop where
  adj : ∀ i j, t.Available i j → G.Adj (L i) (L j)
  ne : ∀ i j, t.Apart i j → L i ≠ L j
  extra : match t with
    | missing k => (L (inputs k).1, L (inputs k).2) ∈ missingPairs G
    | collinear _ => True
    | clash i j => L i = L j

variable {t G L}

theorem Holds.cmd (h : t.Holds G L) {c : Cmd} (hs : t.Supports c) : c.Holds G L := by
  cases c with
  | free _ => trivial
  | miss i j =>
    cases t with
    | missing k =>
      have e : i = (inputs k).1 := congrArg Prod.fst hs
      have d : j = (inputs k).2 := congrArg Prod.snd hs
      unfold Cmd.Holds; rw [e,d]; exact h.extra
    | collinear _ | clash _ _ => exact False.elim hs
  | near i j => exact h.adj i j hs
  | cross i j k => exact ⟨h.ne i j hs.1, h.adj i k hs.2.1, h.adj j k hs.2.2⟩
  | copy i j =>
    rcases hs with rfl | rfl
    · exact h.extra
    · exact Eq.symm h.extra

end Fault

open Cmd Fano713.Label

-- Each template below describes one case *before* relabeling. In particular,
-- the two hard templates only record the neighbor choices explicitly listed.
-- In template arguments a,b,c,d denote the local ordered corners; r,s the
-- opposite sides through x; u,v the opposite sides through y.

private def missingSide (t c d : Lab) :=
  (Fault.missing t, [miss (inputs t).1 (inputs t).2, free c, free d])

private def collinear (a b c d : Lab) :=
  (Fault.collinear d, [free XY, near XY a, near XY b, near XY c, free d])

private def missingMeet (x r s a b c d : Lab) :=
  (Fault.missing x, [miss r s, near r a, near r b, near s c, near s d])

private def missingLast (k x y r s u v a b c d : Lab) :=
  (Fault.missing k, [miss x y, near x r, near x s, near y u, near y v,
    cross r u a, cross r v b, cross s u c, cross s v d])

private def cornerSide (p s a b d : Lab) :=
  (Fault.clash p s, [free a, free b, cross a b s, copy s p, free d])

private def diagonalSide (x u r s a b c d : Lab) :=
  (Fault.clash x u, [free x, copy x u, near x r, near x s, near r b, near s d,
    cross r u a, cross s u c])

private def cornerLast (a k x y r s u v b c d : Lab) :=
  (Fault.clash a k, [free a, copy a k, near k x, near k y, cross a x r, cross a y u,
    near x s, near y v, cross r v b, cross s u c, cross s v d])

/-- For `z = k`, the other corners are recovered from `az` and `dy`.
The extra side `w` is the side joining `a,d`. -/
private def diagonalLast (z k x y r s u v w a b c d : Lab) :=
  (Fault.clash z k, [free z, copy z k, near k x, near k y, near x r, near x s, near y u,
    cross r u a, cross s u c, cross a z w, cross w s d, cross d y v, cross v r b])

/-- All the required relabelings of the eight reconstruction templates. -/
def recipes : List (Fault × List Cmd) := [
  missingSide AB C D, missingSide AC B D, missingSide AD B C,
  missingSide BC A D, missingSide BD A C, missingSide CD A B,
  collinear A B C D, collinear A B D C, collinear A C D B, collinear B C D A,
  missingMeet X AB CD A B C D, missingMeet Y AC BD A C B D, missingMeet Z AD BC A D B C,
  missingLast XY X Y AB CD AC BD A B C D, missingLast YZ Y Z AC BD AD BC A C D B,
  cornerSide C AB A B D,
  cornerSide D AB A B C,
  cornerSide B AC A C D,
  cornerSide D AC A C B,
  cornerSide B AD A D C,
  cornerSide C AD A D B,
  cornerSide A BC B C D,
  cornerSide D BC B C A,
  cornerSide A BD B D C,
  cornerSide C BD B D A,
  cornerSide A CD C D B,
  cornerSide B CD C D A,
  diagonalSide X AC AB CD A B C D,
  diagonalSide X AD AB CD A B D C,
  diagonalSide X BC AB CD B A C D,
  diagonalSide X BD AB CD B A D C,
  diagonalSide Y AB AC BD A C B D,
  diagonalSide Y AD AC BD A C D B,
  diagonalSide Y BC AC BD C A B D,
  diagonalSide Y CD AC BD C A D B,
  diagonalSide Z AB AD BC A D B C,
  diagonalSide Z AC AD BC A D C B,
  diagonalSide Z BD AD BC D A B C,
  diagonalSide Z CD AD BC D A C B,
  cornerLast A XY X Y AB CD AC BD B C D,
  cornerLast B XY X Y AB CD BD AC A D C,
  cornerLast C XY X Y CD AB AC BD D A B,
  cornerLast D XY X Y CD AB BD AC C B A,
  cornerLast A YZ Y Z AC BD AD BC C D B,
  cornerLast B YZ Y Z BD AC BC AD D C A,
  cornerLast C YZ Y Z AC BD BC AD A B D,
  cornerLast D YZ Y Z BD AC AD BC B A C,
  diagonalLast Z XY X Y AB CD AC BD AD A B C D,
  diagonalLast X YZ Y Z AC BD AD BC AB A C D B]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem recipes_valid : ∀ r ∈ recipes, covers ∅ r.2 = true ∧ ∀ c ∈ r.2, r.1.Supports c := by
  decide

set_option maxRecDepth 32768 in
theorem recipes_missing (i : Lab) (hi : 0 < layer i) : Fault.missing i ∈ recipes.map Prod.fst := by
  decide +revert

set_option maxRecDepth 32768 in
theorem recipes_collinear (i : Lab) (hi : i.val < 4) : Fault.collinear i ∈ recipes.map Prod.fst := by
  decide +revert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem recipes_clash (p l : Lab) (hp : p.val < 7) (hl : 7 ≤ l.val) (he : ¬ Edge 3 p l) :
    Fault.clash p l ∈ recipes.map Prod.fst := by decide +revert

/-- The exact sum of the bounds. Missing frame joins include coincident frame
points (the diagonal is charged to `M`). Only two diagonal joins are needed. -/
def frameError (n D M : ℕ) : ℕ :=
  6*M*n^2 + 4*n^2*D^3 + 5*M*D^4 + 12*n^3 + 20*n*D^4 + 2*n*D^5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem recipes_cost (n d m : ℕ) :
    (recipes.map fun r => cost n d m r.2).sum = frameError n d m := by
  dsimp only [recipes, missingSide, collinear, missingMeet, missingLast, cornerSide, diagonalSide,
    cornerLast, diagonalLast, cost, Cmd.cost, List.map, List.prod, List.sum, List.foldr, frameError]
  ring

end FrameLower713
