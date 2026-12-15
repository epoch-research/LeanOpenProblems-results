import Mathlib

/-!
Finite certificate for `InterlaceGlobal184Research.md`.

This does not import or modify `Spec.lean`, and does not prove or disprove
Erdős--Gallai.  It checks one Euler tour of the nine-vertex parity gadget,
all nine local cyclic-shift states, and an actual four-cycle edge partition.
The note's all-tour parity obstruction and infinite-family claims have
separate mathematical proofs.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

namespace InterlaceGlobal184

abbrev Vertex := Fin 9
abbrev Edge := Vertex × Vertex
abbrev Visit := Fin 13

def mkEdge (u v : Vertex) : Edge := if u ≤ v then (u,v) else (v,u)

def cycleEdges (xs : List Vertex) : Finset Edge :=
  ((xs.zip (xs.drop 1 ++ xs.take 1)).map fun p => mkEdge p.1 p.2).toFinset

def gadgetEdges : Finset Edge :=
  {(0,1),(0,2),(2,3),(0,3),(1,4),(4,5),(1,5),
   (0,6),(1,6),(0,7),(1,7),(0,8),(1,8)}

def degree (v : Vertex) : ℕ :=
  (gadgetEdges.filter fun e => e.1 = v ∨ e.2 = v).card

theorem gadget_edge_count : gadgetEdges.card = 13 := by decide

theorem gadget_degree_table : ∀ v : Vertex,
    degree v = if v = 0 ∨ v = 1 then 6 else 2 := by decide

def cx : List Vertex := [0,2,3]
def cy : List Vertex := [1,4,5]
def c0 : List Vertex := [0,1,7]
def c1 : List Vertex := [0,6,1,8]

theorem cycles_simple : cx.Nodup ∧ cy.Nodup ∧ c0.Nodup ∧ c1.Nodup := by decide

theorem explicit_four_cycle_partition :
    ([cx,cy,c0,c1] : List (List Vertex)).Pairwise (fun a b => Disjoint (cycleEdges a) (cycleEdges b)) ∧
    cycleEdges cx ∪ cycleEdges cy ∪ cycleEdges c0 ∪ cycleEdges c1 = gadgetEdges := by
  decide

/-! The directed Euler word is `0,2,3,0,1,4,5,1,7,0,6,1,8,0`.
Each visit indexes an incoming edge; `heads i` is its head. -/

def tails : Visit → Vertex := ![0,2,3,0,1,4,5,1,7,0,6,1,8]
def heads : Visit → Vertex := ![2,3,0,1,4,5,1,7,0,6,1,8,0]
def tourEdges : Finset Edge :=
  (Finset.univ : Finset Visit).image fun i => mkEdge (tails i) (heads i)

theorem tour_closes_at_every_step : ∀ i : Visit, heads i = tails (i+1) := by
  decide

theorem tour_edges_are_distinct : ∀ i j : Visit,
    mkEdge (tails i) (heads i) = mkEdge (tails j) (heads j) → i = j := by
  decide

theorem tour_covers_the_gadget : tourEdges = gadgetEdges := by decide

def xOcc : Fin 3 → Visit := ![2,8,12]
def yOcc : Fin 3 → Visit := ![3,6,10]

/-- At each degree-six vertex, rotate the three visits by the chosen shift. -/
def localT (a b : Fin 3) (i : Visit) : Visit :=
  if i = 2 then xOcc a
  else if i = 8 then xOcc (a+1)
  else if i = 12 then xOcc (a+2)
  else if i = 3 then yOcc b
  else if i = 6 then yOcc (b+1)
  else if i = 10 then yOcc (b+2)
  else i

/-- The successor of edge `i` after the transition permutation. -/
def next (a b : Fin 3) (i : Visit) : Visit := localT a b i + 1

theorem shifts_preserve_vertex : ∀ a b i, heads (localT a b i) = heads i := by
  decide

theorem next_is_bijective : ∀ a b, Function.Bijective (next a b) := by
  decide

def sameOrbit (a b : Fin 3) (i j : Visit) : Bool :=
  (List.range 13).any fun k => decide (((next a b)^[k]) i = j)

/-- A transition state is simple only if visits of a vertex lie in different
orbits.  Because the input is simple, this condition is also sufficient. -/
def simpleState (a b : Fin 3) : Prop :=
  ∀ i j : Visit, heads i = heads j → sameOrbit a b i j = true → i = j

/-- None of the nine local cyclic-shift states has only simple circuits. -/
theorem all_nine_rotations_fail : ∀ a b : Fin 3, ¬ simpleState a b := by
  unfold simpleState
  decide

def isLeastInOrbit (a b : Fin 3) (i : Visit) : Bool :=
  (List.finRange 13).all fun j =>
    if sameOrbit a b i j then decide (i.val ≤ j.val) else true

def orbitCount (a b : Fin 3) : ℕ :=
  ((List.finRange 13).filter (isLeastInOrbit a b)).length

/-- In fact these nine states have either one circuit or three circuits. -/
theorem all_nine_orbit_counts : ∀ a b : Fin 3,
    orbitCount a b = if a.val < 2 ∧ b.val < 2 then 1 else 3 := by
  decide

#print axioms gadget_degree_table
#print axioms explicit_four_cycle_partition
#print axioms all_nine_rotations_fail
#print axioms all_nine_orbit_counts

end InterlaceGlobal184
