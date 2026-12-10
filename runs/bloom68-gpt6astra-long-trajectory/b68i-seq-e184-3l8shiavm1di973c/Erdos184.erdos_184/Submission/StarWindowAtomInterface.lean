import Submission.StarWindowCorePreparation
import Submission.StarWindowCompletion

/-!
# Original-star atoms: stable literal physical interface

An atom is one of the literal walks `x-v-y` or `x-v-w-y`. Its ports are
unselected and its one or two interiors are selected. `Partition` is a finite
OUTPUT certificate: it records actual edges, not a routing/existence oracle.
Constructors in the other `StarWindowAtom*` modules discharge its fields.

Returned paths and later connectors must not be confused with these original
edges. In particular the weight is the number of ORIGINAL selected interiors.
This module does not assert a `FixedStarPacking` or host-assembly theorem.
-/

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section

namespace StarWindowAtom

variable {V : Type*} [DecidableEq V]

/-- The complete finite vocabulary of original atoms. -/
inductive Shape (V : Type*)
  | one (left center right : V)
  | two (left first second right : V)
  deriving DecidableEq, Fintype

namespace Shape

def left : Shape V → V
  | .one x _ _ => x
  | .two x _ _ _ => x

def right : Shape V → V
  | .one _ _ y => y
  | .two _ _ _ y => y

def vertices : Shape V → List V
  | .one x v y => [x, v, y]
  | .two x v w y => [x, v, w, y]

def centers : Shape V → Finset V
  | .one _ v _ => {v}
  | .two _ v w _ => {v, w}

def ports (a : Shape V) : Finset V := {a.left, a.right}

def edgeList : Shape V → List (Sym2 V)
  | .one x v y => [s(x, v), s(v, y)]
  | .two x v w y => [s(x, v), s(v, w), s(w, y)]

def edges (a : Shape V) : Finset (Sym2 V) := a.edgeList.toFinset

def tau : Shape V → ℕ
  | .one _ _ _ => 1
  | .two _ _ _ _ => 2

/-- All tests refer to original labels and original adjacency. -/
def Valid (G : SimpleGraph V) (S : Finset V) : Shape V → Prop
  | .one x v y => G.Adj x v ∧ G.Adj v y ∧ x ∉ S ∧ v ∈ S ∧ y ∉ S ∧ x ≠ y
  | .two x v w y => G.Adj x v ∧ G.Adj v w ∧ G.Adj w y ∧
      x ∉ S ∧ v ∈ S ∧ w ∈ S ∧ y ∉ S ∧ x ≠ y

variable {G : SimpleGraph V} {S : Finset V}

/-- The walk is explicitly built, not extracted from a reachability assertion. -/
def walk (a : Shape V) (h : a.Valid G S) : G.Walk a.left a.right :=
  match a, h with
  | .one _ _ _, h => .cons h.1 (.cons h.2.1 .nil)
  | .two _ _ _ _, h => .cons h.1 (.cons h.2.1 (.cons h.2.2.1 .nil))

@[simp] lemma walk_support (a : Shape V) (h : a.Valid G S) :
    (a.walk h).support = a.vertices := by cases a <;> rfl

@[simp] lemma walk_edges (a : Shape V) (h : a.Valid G S) :
    (a.walk h).edges = a.edgeList := by cases a <;> rfl

@[simp] lemma walk_length (a : Shape V) (h : a.Valid G S) :
    (a.walk h).length = a.tau + 1 := by cases a <;> rfl

lemma valid_nodup (a : Shape V) (h : a.Valid G S) : a.vertices.Nodup := by
  cases a with
  | one x v y =>
    rcases h with ⟨hxv, hvy, hx, hv, hy, hxy⟩
    simp [vertices, hxv.ne, hvy.ne, hxy]
  | two x v w y =>
    rcases h with ⟨hxv, hvw, hwy, hx, hv, hw, hy, hxy⟩
    have hxw : x ≠ w := fun he => hx (he ▸ hw)
    have hvy : v ≠ y := fun he => hy (he ▸ hv)
    simp [vertices, hxv.ne, hvw.ne, hwy.ne, hxw, hvy, hxy]

lemma walk_isPath (a : Shape V) (h : a.Valid G S) : (a.walk h).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, walk_support]
  exact a.valid_nodup h

lemma ports_unselected (a : Shape V) (h : a.Valid G S) : Disjoint a.ports S := by
  cases a with
  | one x v y =>
    rcases h with ⟨_, _, hx, _, hy, _⟩
    simpa [ports, left, right] using (show Disjoint ({x, y} : Finset V) S by simp [hx, hy])
  | two x v w y =>
    rcases h with ⟨_, _, _, hx, _, _, hy, _⟩
    simpa [ports, left, right] using (show Disjoint ({x, y} : Finset V) S by simp [hx, hy])

lemma centers_selected (a : Shape V) (h : a.Valid G S) : a.centers ⊆ S := by
  cases a with
  | one x v y => simpa [centers] using h.2.2.2.1
  | two x v w y => simp [centers, Finset.insert_subset_iff, h.2.2.2.2.1, h.2.2.2.2.2.1]

lemma selected_vertices (a : Shape V) (h : a.Valid G S) :
    a.vertices.toFinset ∩ S = a.centers := by
  cases a with
  | one x v y =>
    rcases h with ⟨_, _, hx, hv, hy, _⟩
    ext z
    simp [vertices, centers, Finset.mem_inter]
    aesop
  | two x v w y =>
    rcases h with ⟨_, _, _, hx, hv, hw, hy, _⟩
    ext z
    simp [vertices, centers, Finset.mem_inter]
    aesop

lemma centers_card (a : Shape V) (h : a.Valid G S) : a.centers.card = a.tau := by
  cases a with
  | one x v y => simp [centers, tau]
  | two x v w y => simp [centers, tau, h.2.1.ne]

lemma tau_bounds (a : Shape V) : 1 ≤ a.tau ∧ a.tau ≤ 2 := by cases a <;> simp [tau]

lemma edge_original (a : Shape V) (h : a.Valid G S) {e : Sym2 V} (he : e ∈ a.edges) :
    e ∈ G.edgeSet := by
  have he' : e ∈ (a.walk h).edges := by simpa [edges] using he
  exact (a.walk h).edges_subset_edgeSet he'

lemma edge_meets_selected (a : Shape V) (h : a.Valid G S) {e : Sym2 V}
    (he : e ∈ a.edges) : ∃ v ∈ S, v ∈ e := by
  cases a with
  | one x v y =>
    rcases h with ⟨_, _, _, hv, _, _⟩
    simp only [edges, edgeList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨v, hv, by simp⟩
  | two x v w y =>
    rcases h with ⟨_, _, _, _, hv, hw, _, _⟩
    simp only [edges, edgeList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨v, hv, by simp⟩
    · exact ⟨v, hv, by simp⟩
    · exact ⟨w, hw, by simp⟩

end Shape

variable [Fintype V] (G : SimpleGraph V) (S : Finset V)

/-- Every ORIGINAL ambient edge incident with the selected set. -/
def originalEdges : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∃ v ∈ S, v ∈ e

@[simp] lemma mem_originalEdges (e : Sym2 V) :
    e ∈ originalEdges G S ↔ e ∈ G.edgeSet ∧ ∃ v ∈ S, v ∈ e := by
  simp [originalEdges]

/-- Literal finite edge ownership. This is an output certificate, not an input
saying that a suitable routing, coloring, or physical packing exists. -/
structure Partition where
  atoms : Finset (Shape V)
  valid : ∀ a ∈ atoms, a.Valid G S
  disjoint : (↑atoms : Set (Shape V)).PairwiseDisjoint Shape.edges
  cover : atoms.biUnion Shape.edges = originalEdges G S

namespace Partition
variable {G S} (P : Partition G S)

lemma edge_owner {e : Sym2 V} (he : e ∈ originalEdges G S) :
    ∃! a : P.atoms, e ∈ a.val.edges := by
  rw [← P.cover] at he
  obtain ⟨a, ha, he⟩ := Finset.mem_biUnion.mp he
  refine ⟨⟨a, ha⟩, he, ?_⟩
  intro b hb
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint b.property ha hne) hb he

/-- The original path of an atom, on the original ambient vertex type. -/
def path (a : P.atoms) : G.Walk a.val.left a.val.right :=
  a.val.walk (P.valid a a.property)

lemma path_isPath (a : P.atoms) : (P.path a).IsPath :=
  a.val.walk_isPath (P.valid a a.property)

lemma path_vertices_le_four (a : P.atoms) : (P.path a).support.length ≤ 4 := by
  rw [path, Shape.walk_support]
  cases a.val <;> simp [Shape.vertices]

/-- Whole-atom omission uses the ORIGINAL selected-interior weight. -/
def debt (omitted : Finset P.atoms) : ℕ := ∑ a ∈ omitted, a.val.tau

end Partition
end StarWindowAtom
