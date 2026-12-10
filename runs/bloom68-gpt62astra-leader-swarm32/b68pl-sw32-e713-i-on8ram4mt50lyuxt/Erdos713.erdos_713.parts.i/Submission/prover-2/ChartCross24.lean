import Submission.ChartCore28

/-! # Cross-role coincidences in an ordinary non-Fano quadrangle

In a linear incidence graph realized on a single vertex type, an incidence
diagram that is injective on points and injective on lines need not be
injective on their disjoint union.  We bound all such collisions by
`63 n³ Δ` records.  For each specified point-line equality, three selected
points and one selected line through the first point determine the whole
record.  The finite list of join/meet reconstruction certificates below is
kernel-checked and independent of the host graph.
-/

namespace Erdos713.CrossChart

open Finset SimpleGraph

private abbrev Rows := Chart28.Rows

/-- A forward deduction: join two known points, meet two known lines, or
transport the fixed point-line coincidence. -/
private inductive Cmd
  | join (p q : Fin 7) (l : Fin 9)
  | meet (l m : Fin 9) (p : Fin 7)
  | toL | toP
  deriving DecidableEq

private abbrev St := List (Fin 7) × List (Fin 9)

private def step (i : Fin 7) (j : Fin 9) (s : St) : Cmd → St
  | .join p q l => if p ≠ q ∧ p ∈ Rows l ∧ q ∈ Rows l ∧ p ∈ s.1 ∧ q ∈ s.1
                    then (s.1, l::s.2) else s
  | .meet l m p => if l ≠ m ∧ p ∈ Rows l ∧ p ∈ Rows m ∧ l ∈ s.2 ∧ m ∈ s.2
                    then (p::s.1, s.2) else s
  | .toL => if i ∈ s.1 then (s.1,j::s.2) else s
  | .toP => if j ∈ s.2 then (i::s.1,s.2) else s

private def trace (i : Fin 7) (j : Fin 9) : List Cmd → St → St
  | [], s => s
  | c::r, s => trace i j r (step i j s c)

private structure Key where
  a : Fin 7
  b : Fin 7
  c : Fin 7
  z : Fin 9
  cmds : List Cmd

private abbrev Checks (i : Fin 7) (j : Fin 9) (k : Key) :=
  k.a ∈ Rows k.z ∧ ∀ p : Fin 7, p ∈ (trace i j k.cmds ([k.a,k.b,k.c],[k.z])).1

private def keys : Fin 7 → Fin 9 → Key :=
  ![![
    ⟨2,0,3,3, [.toL, .meet 0 3 1, .join 0 2 1, .join 0 3 2, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,3,3, [.toL, .meet 1 3 2, .join 0 1 0, .join 0 3 2, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,2,4, [.toL, .meet 2 4 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,3,1, [.toL, .meet 1 3 2, .join 0 1 0, .join 0 3 2, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.toL, .meet 2 4 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.toL, .meet 2 5 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 1 3 4, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .meet 0 6 4, .join 0 2 1, .join 1 2 3, .join 2 4 5, .meet 1 6 5, .join 1 5 4, .meet 4 5 3, .join 0 3 2, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .meet 0 7 4, .join 0 2 1, .join 1 2 3, .join 2 4 5, .meet 3 7 6, .join 0 6 2, .meet 2 5 3, .join 1 3 4, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .join 0 2 1, .join 1 2 3, .meet 1 8 5, .meet 3 8 6, .join 0 6 2, .join 1 5 4, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩],
  ![
    ⟨0,2,3,0, [.toP, .join 0 2 1, .join 0 3 2, .join 1 2 3, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,3,3, [.toL, .meet 1 3 2, .join 0 1 0, .join 0 3 2, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,2,4, [.toL, .meet 2 4 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,3,1, [.toL, .meet 1 3 2, .join 0 1 0, .join 0 3 2, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.toL, .meet 2 4 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.toL, .meet 2 5 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 1 3 4, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .meet 0 6 4, .join 0 2 1, .join 1 2 3, .join 2 4 5, .meet 1 6 5, .join 1 5 4, .meet 4 5 3, .join 0 3 2, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .meet 0 7 4, .join 0 2 1, .join 1 2 3, .join 2 4 5, .meet 3 7 6, .join 0 6 2, .meet 2 5 3, .join 1 3 4, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .join 0 2 1, .join 1 2 3, .meet 1 8 5, .meet 3 8 6, .join 0 6 2, .join 1 5 4, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩],
  ![
    ⟨0,1,3,0, [.toP, .join 0 2 1, .join 0 3 2, .join 1 2 3, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,3,1, [.toP, .join 0 1 0, .join 0 3 2, .join 1 2 3, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,2,4, [.toL, .meet 2 4 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,3,3, [.toP, .join 0 1 0, .join 0 2 1, .join 0 3 2, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.toL, .meet 2 4 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.toL, .meet 2 5 3, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 1 3 4, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .meet 0 6 4, .join 0 2 1, .join 1 2 3, .join 2 4 5, .meet 1 6 5, .join 1 5 4, .meet 4 5 3, .join 0 3 2, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .meet 0 7 4, .join 0 2 1, .join 1 2 3, .join 2 4 5, .meet 3 7 6, .join 0 6 2, .meet 2 5 3, .join 1 3 4, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.toL, .join 0 2 1, .join 1 2 3, .meet 1 8 5, .meet 3 8 6, .join 0 6 2, .join 1 5 4, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩],
  ![
    ⟨0,1,2,0, [.toP, .join 0 2 1, .join 0 3 2, .join 1 2 3, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.join 0 2 1, .join 1 2 3, .toP, .join 0 3 2, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.toP, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,2,0, [.join 0 2 1, .join 1 2 3, .toP, .join 0 3 2, .join 1 3 4, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,2,4, [.toP, .join 0 1 0, .join 0 2 1, .join 0 3 2, .join 1 2 3, .join 2 3 5, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨2,0,1,5, [.toP, .join 0 1 0, .join 0 2 1, .join 0 3 2, .join 1 2 3, .join 1 3 4, .meet 0 5 4, .meet 1 4 5, .meet 2 3 6, .join 4 5 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,3,0, [.toL, .meet 0 6 4, .join 0 3 2, .join 1 3 4, .join 3 4 5, .meet 4 6 5, .join 0 5 1, .meet 1 5 2, .join 1 2 3, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨0,1,3,0, [.toL, .meet 0 7 4, .join 0 3 2, .join 1 3 4, .join 3 4 5, .meet 2 7 6, .join 1 6 3, .meet 3 5 2, .join 0 2 1, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,3,0, [.toL, .join 0 3 2, .join 1 3 4, .meet 4 8 5, .meet 2 8 6, .join 0 5 1, .join 1 6 3, .meet 1 3 2, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩],
  ![
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 2 3 6, .join 2 4 5, .join 4 6 7, .meet 2 5 3, .join 1 3 4, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 2 3 6, .join 2 4 5, .join 4 6 7, .meet 2 5 3, .join 1 3 4, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.toP, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 2 4 5, .meet 2 5 3, .meet 2 3 6, .join 1 3 4, .join 4 6 7, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 2 3 6, .join 2 4 5, .join 4 6 7, .meet 2 5 3, .join 1 3 4, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨1,0,2,4, [.toP, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 2 4 5, .meet 4 5 3, .meet 1 4 5, .join 0 3 2, .join 4 5 6, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨5,0,1,6, [.join 0 1 0, .join 0 5 1, .join 1 5 4, .meet 0 6 4, .toL, .meet 1 5 2, .meet 4 5 3, .join 0 3 2, .join 1 2 3, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨2,0,1,5, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 0 5 4, .toL, .meet 1 6 5, .join 1 5 4, .meet 4 5 3, .join 0 3 2, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨2,0,1,5, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 0 5 4, .toL, .meet 3 7 6, .join 0 6 2, .meet 2 5 3, .join 1 3 4, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨2,0,1,5, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 0 5 4, .toL, .meet 1 8 5, .meet 3 8 6, .join 0 6 2, .join 1 5 4, .join 4 5 6, .join 4 6 7, .meet 2 4 3]⟩],
  ![
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 2 3 6, .join 1 5 4, .join 5 6 8, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 2 3 6, .join 1 5 4, .join 5 6 8, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨0,1,2,2, [.toP, .join 0 1 0, .join 0 2 1, .join 1 2 3, .join 1 5 4, .meet 2 4 3, .meet 2 3 6, .join 2 3 5, .join 5 6 8, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 2 3 6, .join 1 5 4, .join 5 6 8, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨1,0,3,3, [.join 0 1 0, .join 0 3 2, .join 1 3 4, .toP, .meet 2 3 6, .join 0 5 1, .join 5 6 8, .meet 1 3 2, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨1,0,2,4, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 1 4 5, .toL, .meet 4 5 3, .meet 0 5 4, .join 0 3 2, .join 4 5 6, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,2,4, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 1 4 5, .toL, .meet 0 6 4, .join 2 4 5, .meet 4 5 3, .join 0 3 2, .meet 2 3 6, .join 4 6 7, .join 5 6 8]⟩,
    ⟨1,0,2,4, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 1 4 5, .toL, .meet 0 7 4, .meet 3 7 6, .join 0 6 2, .join 2 4 5, .join 4 5 6, .join 5 6 8, .meet 2 4 3]⟩,
    ⟨1,0,2,4, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 1 4 5, .toL, .meet 3 8 6, .join 0 6 2, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩],
  ![
    ⟨1,0,2,4, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 1 4 5, .join 0 6 2, .join 5 6 8, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨1,0,2,4, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 1 4 5, .join 0 6 2, .join 5 6 8, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨0,1,3,1, [.join 0 1 0, .join 0 3 2, .join 1 3 4, .toP, .meet 1 4 5, .join 1 6 3, .join 5 6 8, .meet 1 3 2, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨1,0,2,4, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .toP, .meet 1 4 5, .join 0 6 2, .join 5 6 8, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 2 3 6, .toL, .meet 2 4 3, .meet 1 4 5, .join 2 3 5, .join 5 6 8, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 2 3 6, .toL, .meet 2 5 3, .meet 0 5 4, .join 1 3 4, .join 4 6 7, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 2 3 6, .toL, .meet 0 6 4, .meet 1 6 5, .join 1 5 4, .join 2 4 5, .join 4 6 7, .join 5 6 8, .meet 2 4 3]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 2 3 6, .toL, .meet 0 7 4, .join 2 4 5, .meet 2 5 3, .join 1 3 4, .meet 1 4 5, .join 4 5 6, .join 5 6 8]⟩,
    ⟨0,1,2,2, [.join 0 1 0, .join 0 2 1, .join 1 2 3, .meet 2 3 6, .toL, .meet 1 8 5, .join 1 5 4, .meet 2 4 3, .join 2 3 5, .meet 0 5 4, .join 4 5 6, .join 4 6 7]⟩]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem keys_ok (i : Fin 7) (j : Fin 9) : Checks i j (keys i j) := by
  revert i j
  decide +kernel

/-- Predicates on point- and line-labels stable under joins and meets. -/
private structure Hull (P : Fin 7 → Prop) (L : Fin 9 → Prop) : Prop where
  join : ∀ {p q l}, p ≠ q → p ∈ Rows l → q ∈ Rows l → P p → P q → L l
  meet : ∀ {l m p}, l ≠ m → p ∈ Rows l → p ∈ Rows m → L l → L m → P p

private abbrev Covered (P : Fin 7 → Prop) (L : Fin 9 → Prop) (s : St) :=
  (∀ a ∈ s.1, P a) ∧ (∀ l ∈ s.2, L l)

private lemma step_sound {P L} (h : Hull P L) {i j} (hij : P i ↔ L j) (s : St)
    (cmd : Cmd) (hs : Covered P L s) : Covered P L (step i j s cmd) := by
  cases cmd with
  | join p q l =>
    simp only [step]; split_ifs with H
    · refine ⟨hs.1, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.join H.1 H.2.1 H.2.2.1 (hs.1 _ H.2.2.2.1) (hs.1 _ H.2.2.2.2)
      · exact hs.2 _ hv
    · exact hs
  | meet l m p =>
    simp only [step]; split_ifs with H
    · refine ⟨?_, hs.2⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.meet H.1 H.2.1 H.2.2.1 (hs.2 _ H.2.2.2.1) (hs.2 _ H.2.2.2.2)
      · exact hs.1 _ hv
    · exact hs
  | toL =>
    simp only [step]; split_ifs with H
    · refine ⟨hs.1, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hij.mp (hs.1 _ H)
      · exact hs.2 _ hv
    · exact hs
  | toP =>
    simp only [step]; split_ifs with H
    · refine ⟨?_, hs.2⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hij.mpr (hs.2 _ H)
      · exact hs.1 _ hv
    · exact hs

private lemma trace_sound {P L} (h : Hull P L) {i j} (hij : P i ↔ L j) (s : St)
    (ops : List Cmd) (hs : Covered P L s) : Covered P L (trace i j ops s) := by
  induction ops generalizing s with
  | nil => exact hs
  | cons op _ ih => exact ih _ (step_sound h hij s op hs)

/-- Fixed-crossing reconstruction of all seven point coordinates. -/
private theorem key_reconstruct (i : Fin 7) (j : Fin 9) :
    ∃ a b c : Fin 7, ∃ z : Fin 9, a ∈ Rows z ∧
    ∀ (P : Fin 7 → Prop) (L : Fin 9 → Prop), Hull P L → (P i ↔ L j) →
      P a → P b → P c → L z → ∀v, P v := by
  let k := keys i j
  have hk := keys_ok i j
  refine ⟨k.a, k.b, k.c, k.z, hk.1, ?_⟩
  intro P L h hij ha hb hc hz v
  have hs : Covered P L ([k.a,k.b,k.c],[k.z]) := by
    simpa only [Covered, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] using And.intro (And.intro ha (And.intro hb hc)) hz
  exact (trace_sound h hij ([k.a,k.b,k.c],[k.z]) k.cmds hs).1 v (hk.2 v)


open scoped Classical

/-- Fixing a specified crossing, three points and one neighboring line encode
every separately injective non-Fano record, and thus determine it uniquely. -/
theorem fixed_cross_card_le {V A : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : Chart28.BaseLinear G) (d : ℕ) (hd : ∀v, G.degree v ≤ d)
    (S : Finset A) (P : A → Fin 7 → V) (L : A → Fin 9 → V)
    (hp : ∀ x ∈ S, Function.Injective (P x)) (hl : ∀ x ∈ S, Function.Injective (L x))
    (hI : ∀ x ∈ S, ∀ p l, p ∈ Chart28.Rows l → G.Adj (P x p) (L x l))
    (det : (S : Set A).InjOn P) (i : Fin 7) (j : Fin 9)
    (hij : ∀ x ∈ S, P x i = L x j) : S.card ≤ Fintype.card V ^ 3 * d := by
  classical
  obtain ⟨a,b,c,z,haz,hK⟩ := key_reconstruct i j
  let Code := (Σ v : V, ↥(G.neighborFinset v)) × V × V
  let enc : S → Code := fun s ↦
    (⟨P s a, ⟨L s z, (G.mem_neighborFinset _ _).2 (hI s s.2 _ _ haz)⟩⟩, P s b, P s c)
  have he : Function.Injective enc := by
    intro s t hst
    have ea : P s a=P t a := congrArg (fun w : Code ↦ w.1.1) hst
    have eb : P s b=P t b := congrArg (fun w : Code ↦ w.2.1) hst
    have ec : P s c=P t c := congrArg (fun w : Code ↦ w.2.2) hst
    have ez : L s z=L t z := congrArg (fun w : Code ↦ (w.1.2:V)) hst
    have hh : Hull (fun k ↦ P s k = P t k) (fun k ↦ L s k = L t k) := by
      constructor
      · intro p q l hn hpl hql ep eq
        apply hG ((hp s s.2).ne hn) (hI s s.2 _ _ hpl) (hI s s.2 _ _ hql)
        · rw [ep]; exact hI t t.2 _ _ hpl
        · rw [eq]; exact hI t t.2 _ _ hql
      · intro l m p hn hpl hpm el em
        apply hG ((hl s s.2).ne hn) (hI s s.2 _ _ hpl).symm (hI s s.2 _ _ hpm).symm
        · rw [el]; exact (hI t t.2 _ _ hpl).symm
        · rw [em]; exact (hI t t.2 _ _ hpm).symm
    have ex : P s i = P t i ↔ L s j = L t j := by rw [hij s s.2, hij t t.2]
    exact Subtype.ext <| det s.2 t.2 <| funext (hK _ _ hh ex ea eb ec ez)
  have hs := Fintype.card_le_of_injective enc he
  change Fintype.card S ≤ Fintype.card ((Σ v : V, ↥(G.neighborFinset v)) × V × V) at hs
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe,
    G.card_neighborFinset_eq_degree] at hs
  calc
    S.card ≤ (∑ v, G.degree v) * (Fintype.card V * Fintype.card V) := hs
    _ ≤ (Fintype.card V * d) * (Fintype.card V * Fintype.card V) := by
      gcongr
      simpa using (sum_le_sum (s := univ) (g := fun _ : V ↦ d) fun x _ ↦ hd x)
    _ = Fintype.card V ^ 3 * d := by ring

/-- Among all separately injective non-Fano records the number that identify a
point label with a line label is at most `63 n³ Δ`. -/
theorem cross_card_le {V A : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : Chart28.BaseLinear G) (d : ℕ) (hd : ∀v, G.degree v ≤ d)
    (S : Finset A) (P : A → Fin 7 → V) (L : A → Fin 9 → V)
    (hp : ∀ x ∈ S, Function.Injective (P x)) (hl : ∀ x ∈ S, Function.Injective (L x))
    (hI : ∀ x ∈ S, ∀ p l, p ∈ Chart28.Rows l → G.Adj (P x p) (L x l))
    (det : (S : Set A).InjOn P) :
    (S.filter fun x ↦ ∃ i j, P x i = L x j).card ≤ 63 * Fintype.card V ^ 3 * d := by
  classical
  let F (k : Fin 7 × Fin 9) := S.filter fun x ↦ P x k.1=L x k.2
  have he : S.filter (fun x ↦ ∃ i j, P x i=L x j) = univ.biUnion F := by
    ext x
    constructor
    · intro hx
      obtain ⟨hs,i,j,hij⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_filter.mpr ⟨hs,hij⟩⟩
    · intro hx
      obtain ⟨⟨i,j⟩, _, ht⟩ := mem_biUnion.mp hx
      obtain ⟨hs,hij⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨hs,⟨i,j,hij⟩⟩
  have hb (k : Fin 7 × Fin 9) : (F k).card ≤ Fintype.card V ^ 3 * d := by
    have hsub : F k ⊆ S := filter_subset _ _
    exact fixed_cross_card_le G hG d hd (F k) P L (fun x h ↦ hp x (hsub h))
      (fun x h ↦ hl x (hsub h)) (fun x h ↦ hI x (hsub h)) (det.mono hsub) _ _
      (fun x h ↦ (mem_filter.mp h).2)
  rw [he, mul_assoc]
  simpa [Fintype.card_prod] using
    card_biUnion_le_card_mul univ F (Fintype.card V ^ 3 * d) (fun k _ ↦ hb k)

end Erdos713.CrossChart

namespace Erdos713.Chart28
open Finset SimpleGraph Function
open scoped Classical

/-- In an ordinary linear graph avoiding an injective non-Fano copy, only
`63 n³ Δ` good quadrangles can have their nine line labels pairwise distinct.
(The other good quadrangles therefore have collinear diagonal points.) -/
theorem card_good_ln_injective_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : BaseLinear G) (d : ℕ) (hd : ∀v, G.degree v ≤ d) (J : V → V → V) (hNF : AvoidNF G) :
    (univ.filter fun a : Quad V ↦ Good G J a ∧ Injective (ln J a)).card ≤
      63 * Fintype.card V ^ 3 * d := by
  classical
  let S := univ.filter fun a : Quad V ↦ Good G J a ∧ Injective (ln J a)
  have h (a) (ha : a ∈ S) := (mem_filter.mp ha).2
  have det : Injective (pt J) := by
    intro a b he
    funext i
    fin_cases i
    · exact congrFun he (0 : Fin 7)
    · exact congrFun he (1 : Fin 7)
    · exact congrFun he (2 : Fin 7)
    · exact congrFun he (3 : Fin 7)
  have hf (a) (ha : a ∈ S) : ∃ i j, pt J a i = ln J a j := by
    by_contra! h'
    exact hNF _ _ (h a ha).1.2.1 (h a ha).2 h' (h a ha).1.2.2
  have hcard := CrossChart.cross_card_le G hG d hd S (pt J) (ln J)
    (fun a ha ↦ (h a ha).1.2.1) (fun a ha ↦ (h a ha).2) (fun a ha ↦ (h a ha).1.2.2) det.injOn
  rw [filter_true_of_mem hf] at hcard
  exact hcard
end Erdos713.Chart28
