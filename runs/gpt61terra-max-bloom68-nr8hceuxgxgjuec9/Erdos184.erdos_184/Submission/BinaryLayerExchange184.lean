import Mathlib

/-!
# A finite binary layer-matching certificate

This file checks the `m=4` instance of the whole-matching obstruction and
its optimal escape in `GlobalExchange184Research.md`, Section 5.  Edges are
encoded by increasing pairs of `Fin 12` vertices; a cycle list has no
repeated vertex and is closed by `cycleEdges`.  The factor-orbit lemmas
check all 64 binary offset triples, not merely randomly selected examples.

The infinite family is proved in the accompanying research note, not in
this file.  No statement here proves or disproves `Erdos184.erdos_184`, and
this file does not import `Submission.Spec`.
-/

namespace BinaryLayerExchange184

abbrev Vertex := Fin 12
abbrev Edge := Vertex × Vertex
abbrev BitPair := Fin 4

def mkEdge (a b : Vertex) : Edge := if a ≤ b then (a,b) else (b,a)

def cycleEdges (xs : List Vertex) : Finset Edge :=
  ((xs.zip (xs.drop 1 ++ xs.take 1)).map fun z => mkEdge z.1 z.2).toFinset

/-- The first, second, and third parts are respectively `0..3`, `4..7`,
    and `8..11`. -/
def completeTripartite : Finset Edge := Finset.univ.filter
  fun e => e.1.val < e.2.val ∧ e.1.val / 4 ≠ e.2.val / 4

theorem complete_tripartite_card : completeTripartite.card = 48 := by decide

/-- A simple cycle on 12 vertices has at most 12 edges. -/
theorem cycleEdges_card_le_twelve (xs : List Vertex) (h : xs.Nodup) :
    (cycleEdges xs).card ≤ 12 := by
  calc
    (cycleEdges xs).card ≤
        ((xs.zip (xs.drop 1 ++ xs.take 1)).map fun z => mkEdge z.1 z.2).length :=
      List.toFinset_card_le _
    _ ≤ xs.length := by simp only [List.length_map, List.length_zip]; exact Nat.min_le_left _ _
    _ ≤ 12 := by simpa using h.length_le_card

def CycleOrSingleton (p : Finset Edge) : Prop :=
  p.card = 1 ∨ ∃ xs : List Vertex, 3 ≤ xs.length ∧ xs.Nodup ∧ p = cycleEdges xs

theorem piece_card_le_twelve (p : Finset Edge) (h : CycleOrSingleton p) : p.card ≤ 12 := by
  rcases h with h | ⟨xs, _, hnodup, hp⟩
  · omega
  · rw [hp]
    exact cycleEdges_card_le_twelve xs hnodup

/-- Even an overlapping cover by simple cycles and singleton edges needs
    at least four pieces. -/
theorem cycle_or_singleton_cover_lower (D : Finset (Finset Edge))
    (hcover : D.biUnion id = completeTripartite)
    (hpieces : ∀ p ∈ D, CycleOrSingleton p) : 4 ≤ D.card := by
  have hsize : ∀ p ∈ D, p.card ≤ 12 := by
    intro p hp
    exact piece_card_le_twelve p (hpieces p hp)
  have h := Finset.card_biUnion_le_card_mul D id 12 hsize
  rw [hcover, complete_tripartite_card] at h
  omega

/-- Binary addition of two-bit vectors. -/
def bxor (a b : BitPair) : BitPair :=
  ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- The map `(u,v) ↦ (v,u+v)` on the two binary coordinates. -/
def binaryL (a : BitPair) : BitPair := (![0,2,3,1] : BitPair → BitPair) a

theorem binaryL_bijective : Function.Bijective binaryL := by
  constructor <;> decide

theorem id_plus_binaryL_bijective :
    Function.Bijective (fun a : BitPair => bxor a (binaryL a)) := by
  constructor <;> decide

theorem shifted_first_layer_bijective :
    Function.Bijective (fun a : BitPair => bxor a 1) := by
  constructor <;> decide

/-- Convert a layer label and binary sheet to the 12-vertex encoding. -/
def vertex (j : Fin 3) (x : BitPair) : Vertex := ⟨4*j.val+x.val, by omega⟩

/-- The 16 original triangles, indexed by their factor and initial sheet. -/
def originalTriangle (a x : BitPair) : List Vertex :=
  [vertex 0 x, vertex 1 (bxor x a), vertex 2 (bxor (bxor x a) (binaryL a))]

def originalUnion : Finset Edge :=
  (Finset.univ : Finset (BitPair × BitPair)).biUnion fun p =>
    cycleEdges (originalTriangle p.1 p.2)

theorem original_triangles_simple : ∀ a x : BitPair,
    (originalTriangle a x).Nodup ∧ (originalTriangle a x).length = 3 := by decide

theorem original_triangles_disjoint : ∀ a x b y : BitPair,
    (a ≠ b ∨ x ≠ y) →
    Disjoint (cycleEdges (originalTriangle a x)) (cycleEdges (originalTriangle b y)) := by
  decide

theorem original_triangles_partition : originalUnion = completeTripartite := by decide

/-- The monodromy of the three whole translation matchings. -/
def orbitOffset (a b c : BitPair) : BitPair := bxor (bxor a b) c

theorem original_offsets_close : ∀ a : BitPair,
    orbitOffset a (binaryL a) (bxor a (binaryL a)) = 0 := by decide

/-- One representative from each monodromy orbit on the four sheets. -/
def orbitRoots (a b c : BitPair) : Finset BitPair :=
  Finset.univ.filter fun x =>
    orbitOffset a b c = 0 ∨ x.val < (bxor x (orbitOffset a b c)).val

/-- Its corresponding triangle, or its six-cycle when the monodromy is
    nonzero. -/
def orbitCycle (a b c x : BitPair) : List Vertex :=
  let d := orbitOffset a b c
  let tour := fun y : BitPair =>
    [vertex 0 y, vertex 1 (bxor y a), vertex 2 (bxor (bxor y a) b)]
  if d = 0 then tour x else tour x ++ tour (bxor x d)

/-- The actual edges of one whole-matching factor. -/
def factorEdges (a b c : BitPair) : Finset Edge :=
  (Finset.univ : Finset (Fin 3 × BitPair)).image fun p =>
    let j := p.1
    let x := p.2
    let off := if j = 0 then a else if j = 1 then b else c
    mkEdge (vertex j x) (vertex (j+1) (bxor x off))

def componentUnion (a b c : BitPair) : Finset Edge :=
  (orbitRoots a b c).biUnion fun x => cycleEdges (orbitCycle a b c x)

/-- Each factor has four triangle components or two six-cycle components. -/
theorem roots_card : ∀ a b c : BitPair,
    (orbitRoots a b c).card = if orbitOffset a b c = 0 then 4 else 2 := by decide

theorem orbit_cycles_simple : ∀ a b c x : BitPair, x ∈ orbitRoots a b c →
    (orbitCycle a b c x).Nodup ∧
    (orbitCycle a b c x).length = if orbitOffset a b c = 0 then 3 else 6 := by decide

theorem orbit_cycles_disjoint : ∀ a b c x y : BitPair,
    x ∈ orbitRoots a b c → y ∈ orbitRoots a b c → x ≠ y →
    Disjoint (cycleEdges (orbitCycle a b c x)) (cycleEdges (orbitCycle a b c y)) := by
  decide

theorem orbit_cycles_partition_factor : ∀ a b c : BitPair,
    componentUnion a b c = factorEdges a b c := by decide

/-- This holds even without requiring the three maps to be permutations. -/
theorem arbitrary_four_factors_lower (f g h : BitPair → BitPair) :
    8 ≤ ∑ i : BitPair, (orbitRoots (f i) (g i) (h i)).card := by
  have h2 (a b c : BitPair) : 2 ≤ (orbitRoots a b c).card := by
    rw [roots_card]
    split <;> omega
  calc
    8 = ∑ _i : BitPair, 2 := by decide
    _ ≤ ∑ i : BitPair, (orbitRoots (f i) (g i) (h i)).card := by
      apply Finset.sum_le_sum
      intro i _
      exact h2 _ _ _

/-- Shift the first binary matching layer by the nonzero element `1`. -/
def shiftedRoots (a : BitPair) : Finset BitPair :=
  orbitRoots (bxor a 1) (binaryL a) (bxor a (binaryL a))

def shiftedCycle (a x : BitPair) : List Vertex :=
  orbitCycle (bxor a 1) (binaryL a) (bxor a (binaryL a)) x

theorem shifted_eight : ∑ a : BitPair, (shiftedRoots a).card = 8 := by decide

theorem shifted_six_cycles_simple : ∀ a x : BitPair, x ∈ shiftedRoots a →
    (shiftedCycle a x).Nodup ∧ (shiftedCycle a x).length = 6 := by decide

theorem shifted_six_cycles_disjoint : ∀ a b x y : BitPair,
    x ∈ shiftedRoots a → y ∈ shiftedRoots b → (a ≠ b ∨ x ≠ y) →
    Disjoint (cycleEdges (shiftedCycle a x)) (cycleEdges (shiftedCycle b y)) := by
  decide

def shiftedUnion : Finset Edge :=
  (Finset.univ : Finset BitPair).biUnion fun a =>
    (shiftedRoots a).biUnion fun x => cycleEdges (shiftedCycle a x)

theorem shifted_six_cycles_partition : shiftedUnion = completeTripartite := by decide

/-- Four Hamilton cycles after changing from binary to cyclic matchings. -/
def h0 : List Vertex := [0,4,9,1,5,10,2,6,11,3,7,8]
def h1 : List Vertex := [0,5,9,3,4,8,2,7,11,1,6,10]
def h2 : List Vertex := [0,6,8,1,7,9,2,4,10,3,5,11]
def h3 : List Vertex := [0,7,10,1,4,11,2,5,8,3,6,9]

theorem hamilton_lists_simple :
    (h0.Nodup ∧ h0.length = 12) ∧ (h1.Nodup ∧ h1.length = 12) ∧
    (h2.Nodup ∧ h2.length = 12) ∧ (h3.Nodup ∧ h3.length = 12) := by decide

theorem four_hamilton_cycles_partition :
    Disjoint (cycleEdges h0) (cycleEdges h1) ∧
    Disjoint (cycleEdges h0) (cycleEdges h2) ∧
    Disjoint (cycleEdges h0) (cycleEdges h3) ∧
    Disjoint (cycleEdges h1) (cycleEdges h2) ∧
    Disjoint (cycleEdges h1) (cycleEdges h3) ∧
    Disjoint (cycleEdges h2) (cycleEdges h3) ∧
    cycleEdges h0 ∪ cycleEdges h1 ∪ cycleEdges h2 ∪ cycleEdges h3 = completeTripartite := by
  decide

def hamiltonPieces : Finset (Finset Edge) :=
  {cycleEdges h0, cycleEdges h1, cycleEdges h2, cycleEdges h3}

def PiecesDisjoint (D : Finset (Finset Edge)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, p ≠ q → Disjoint p q

theorem hamilton_pieces_card : hamiltonPieces.card = 4 := by decide

theorem hamilton_pieces_pairwise : PiecesDisjoint hamiltonPieces := by
  intro p hp q hq hpq
  simp only [hamiltonPieces, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  all_goals first | contradiction | decide

theorem hamilton_pieces_union : hamiltonPieces.biUnion id = completeTripartite := by decide

theorem hamilton_pieces_admissible : ∀ p ∈ hamiltonPieces, CycleOrSingleton p := by
  intro p hp
  simp only [hamiltonPieces, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨h0, by decide, by decide, rfl⟩
  · exact Or.inr ⟨h1, by decide, by decide, rfl⟩
  · exact Or.inr ⟨h2, by decide, by decide, rfl⟩
  · exact Or.inr ⟨h3, by decide, by decide, rfl⟩

/-- For this explicit 12-vertex graph, four cycle pieces are both sufficient
    and necessary, while whole-binary-matching factors require at least eight. -/
theorem hamilton_partition_optimal :
    (∃ D : Finset (Finset Edge), D.card = 4 ∧ PiecesDisjoint D ∧
      D.biUnion id = completeTripartite ∧ ∀ p ∈ D, CycleOrSingleton p) ∧
    (∀ D : Finset (Finset Edge), D.biUnion id = completeTripartite →
      (∀ p ∈ D, CycleOrSingleton p) → 4 ≤ D.card) := by
  constructor
  · exact ⟨hamiltonPieces, hamilton_pieces_card, hamilton_pieces_pairwise,
      hamilton_pieces_union, hamilton_pieces_admissible⟩
  · intro D hcover hpieces
    exact cycle_or_singleton_cover_lower D hcover hpieces

#print axioms complete_tripartite_card
#print axioms cycle_or_singleton_cover_lower
#print axioms binaryL_bijective
#print axioms id_plus_binaryL_bijective
#print axioms shifted_first_layer_bijective
#print axioms original_triangles_simple
#print axioms original_triangles_disjoint
#print axioms original_triangles_partition
#print axioms original_offsets_close
#print axioms roots_card
#print axioms orbit_cycles_simple
#print axioms orbit_cycles_disjoint
#print axioms orbit_cycles_partition_factor
#print axioms arbitrary_four_factors_lower
#print axioms shifted_eight
#print axioms shifted_six_cycles_simple
#print axioms shifted_six_cycles_disjoint
#print axioms shifted_six_cycles_partition
#print axioms hamilton_lists_simple
#print axioms four_hamilton_cycles_partition
#print axioms hamilton_partition_optimal

end BinaryLayerExchange184
