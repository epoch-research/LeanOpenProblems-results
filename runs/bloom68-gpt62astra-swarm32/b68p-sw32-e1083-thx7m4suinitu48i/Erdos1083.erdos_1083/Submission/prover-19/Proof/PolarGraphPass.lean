import Submission.Proof.PolarTwoPass

/-!
# Finite graph masks for a strict-cell cut

Edges keep their original labels throughout. Only `crossSet` takes an image: parallel
edges count separately as edges, but only once per target and strict code as crossings.
The source population includes even the vertices of the cell with no selected edge.
-/

namespace Polar24.Graph

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

universe u v w z

/-- `none` is the wall. `U` contains all strict codes on `X`, but may have empty cells. -/
structure Pass (A : Type u) (B : Type v) (L : Type w) (S : Type z) where
  X : Finset A
  Y : Finset B
  E : Finset L
  src : L → A
  dst : L → B
  c : A → Option S
  U : Finset S
  src_mem : ∀ e ∈ E, src e ∈ X
  dst_mem : ∀ e ∈ E, dst e ∈ Y
  complete : ∀ x ∈ X, ∀ {i}, c x = some i → i ∈ U

variable {A B L S T : Type*} (P : Pass A B L S)

/-- All parent sources in a strict cell, not just the incident ones. -/
def sourceSet (i : S) : Finset A := P.X.filter fun x => P.c x = some i

/-- Selected edges whose source has this strict code. -/
def edgeSet (i : S) : Finset L := P.E.filter fun e => P.c (P.src e) = some i

/-- Distinct opposite endpoints reached by the selected edges of this cell. -/
def crossSet (i : S) : Finset B := (edgeSet P i).image P.dst

/-- Selected edges on the wall, still in the original edge-label type. -/
def wallSet : Finset L := P.E.filter fun e => P.c (P.src e) = none

@[simp] theorem mem_sourceSet {i : S} {x : A} :
    x ∈ sourceSet P i ↔ x ∈ P.X ∧ P.c x = some i := mem_filter

@[simp] theorem mem_edgeSet {i : S} {e : L} :
    e ∈ edgeSet P i ↔ e ∈ P.E ∧ P.c (P.src e) = some i := mem_filter

@[simp] theorem mem_crossSet {i : S} {y : B} :
    y ∈ crossSet P i ↔ ∃ e ∈ edgeSet P i, P.dst e = y := mem_image

@[simp] theorem mem_wallSet {e : L} :
    e ∈ wallSet P ↔ e ∈ P.E ∧ P.c (P.src e) = none := mem_filter

theorem sourceSet_subset (i : S) : sourceSet P i ⊆ P.X := filter_subset ..

theorem edgeSet_subset (i : S) : edgeSet P i ⊆ P.E := filter_subset ..

theorem wallSet_subset : wallSet P ⊆ P.E := filter_subset ..

theorem crossSet_subset (i : S) : crossSet P i ⊆ P.Y := by
  intro y hy
  obtain ⟨e, he, rfl⟩ := (mem_crossSet P).mp hy
  exact P.dst_mem e (edgeSet_subset P i he)

/-- Open a selected edge: it is an original label with both endpoints in the actual lists. -/
theorem openEdge {i : S} {e : L} (he : e ∈ edgeSet P i) :
    e ∈ P.E ∧ P.src e ∈ sourceSet P i ∧ P.dst e ∈ crossSet P i := by
  obtain ⟨hE, hc⟩ := (mem_edgeSet P).mp he
  exact ⟨hE, (mem_sourceSet P).mpr ⟨P.src_mem e hE, hc⟩, mem_image_of_mem _ he⟩

theorem endpoints_subset_product (i : S) :
    ((edgeSet P i).image fun e => (P.src e, P.dst e)) ⊆ sourceSet P i ×ˢ crossSet P i := by
  intro q hq
  obtain ⟨e, he, rfl⟩ := mem_image.mp hq
  exact mem_product.mpr (openEdge P he).2

section Pairs
variable (X : Finset A) (Y : Finset B) (E : Finset (A × B)) (hE : E ⊆ X ×ˢ Y)
    (c : A → Option S) (U : Finset S) (hc : ∀ x ∈ X, ∀ {i}, c x = some i → i ∈ U)

/-- Specialization to an ordinary simple bipartite graph in `X ×ˢ Y`. -/
def ofPairs : Pass A B (A × B) S where
  X := X
  Y := Y
  E := E
  src := Prod.fst
  dst := Prod.snd
  c := c
  U := U
  src_mem := fun _ he => (mem_product.mp (hE he)).1
  dst_mem := fun _ he => (mem_product.mp (hE he)).2
  complete := hc

theorem ofPairs_edgeSet_subset_product (i : S) :
    let Q := ofPairs X Y E hE c U hc
    edgeSet Q i ⊆ sourceSet Q i ×ˢ crossSet Q i :=
  fun _ he => mem_product.mpr (openEdge _ he).2

end Pairs

/- Exact partition of the edge labels. -/

theorem edgeSet_disjoint {i j : S} (hij : i ≠ j) : Disjoint (edgeSet P i) (edgeSet P j) := by
  apply disjoint_left.mpr
  intro e hi hj
  exact hij (Option.some.inj (((mem_edgeSet P).mp hi).2.symm.trans ((mem_edgeSet P).mp hj).2))

theorem edgeSet_pairwiseDisjoint : (P.U : Set S).PairwiseDisjoint (edgeSet P) :=
  fun _ _ _ _ hij => edgeSet_disjoint P hij

theorem wallSet_disjoint (i : S) : Disjoint (wallSet P) (edgeSet P i) := by
  apply disjoint_left.mpr
  intro e hw hi
  have h := ((mem_wallSet P).mp hw).2.symm.trans ((mem_edgeSet P).mp hi).2
  cases h

theorem wall_disjoint_strict : Disjoint (wallSet P) (P.U.biUnion (edgeSet P)) :=
  (disjoint_biUnion_right ..).mpr fun i _ => wallSet_disjoint P i

theorem edge_partition : P.E = wallSet P ∪ P.U.biUnion (edgeSet P) := by
  ext e
  constructor
  · intro he
    cases hc : P.c (P.src e) with
    | none => exact mem_union_left _ ((mem_wallSet P).mpr ⟨he, hc⟩)
    | some i =>
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i, P.complete _ (P.src_mem e he) hc, (mem_edgeSet P).mpr ⟨he, hc⟩⟩)
  · intro he
    rcases mem_union.mp he with hw | hs
    · exact wallSet_subset P hw
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hs
      exact edgeSet_subset P i hi

theorem edge_disjUnion :
    P.E = (wallSet P).disjUnion (P.U.biUnion (edgeSet P)) (wall_disjoint_strict P) := by
  rw [disjUnion_eq_union, ← edge_partition P]

theorem card_partition : P.E.card = (wallSet P).card + ∑ i ∈ P.U, (edgeSet P i).card := by
  calc
    _ = ((wallSet P).disjUnion _ (wall_disjoint_strict P)).card := congrArg card (edge_disjUnion P)
    _ = _ := by rw [card_disjUnion, card_biUnion (edgeSet_pairwiseDisjoint P)]

/- Crossing incidences. -/

/-- Strict codes actually attained by incoming edges of `y`. This definition does not use `U`. -/
def realizedCodes (y : B) : Finset S :=
  eraseNone ((P.E.filter fun e => P.dst e = y).image fun e => P.c (P.src e))

@[simp] theorem mem_realizedCodes {i : S} {y : B} :
    i ∈ realizedCodes P y ↔ ∃ e ∈ P.E, P.dst e = y ∧ P.c (P.src e) = some i := by
  simp only [realizedCodes, mem_eraseNone, mem_image, mem_filter, and_assoc]

theorem realizedCodes_subset (y : B) : realizedCodes P y ⊆ P.U := by
  intro i hi
  obtain ⟨e, he, _, hc⟩ := (mem_realizedCodes P).mp hi
  exact P.complete _ (P.src_mem e he) hc

theorem crossSet_iff_realizedCodes {i : S} {y : B} : y ∈ crossSet P i ↔ i ∈ realizedCodes P y := by
  simp only [mem_crossSet, mem_edgeSet, mem_realizedCodes, and_left_comm, and_comm]

/-- Double-count distinct (strict code, target) incidences, not edge labels. -/
theorem cross_card_sum_eq :
    ∑ i ∈ P.U, (crossSet P i).card = ∑ y ∈ P.Y, (realizedCodes P y).card := by
  let r := fun (i : S) (y : B) => y ∈ crossSet P i
  have above (i : S) : P.Y.bipartiteAbove r i = crossSet P i := by
    ext y
    rw [mem_bipartiteAbove]
    exact ⟨And.right, fun hy => ⟨crossSet_subset P i hy, hy⟩⟩
  have below (y : B) : P.U.bipartiteBelow r y = realizedCodes P y := by
    ext i
    rw [mem_bipartiteBelow]
    change (i ∈ P.U ∧ y ∈ crossSet P i) ↔ _
    rw [crossSet_iff_realizedCodes]
    exact ⟨And.right, fun hi => ⟨realizedCodes_subset P y hi, hi⟩⟩
  simpa only [above, below] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P.U) (t := P.Y) r)

theorem cross_card_sum_le {C : ℕ} (h : ∀ y ∈ P.Y, (realizedCodes P y).card ≤ C) :
    ∑ i ∈ P.U, (crossSet P i).card ≤ C * P.Y.card := calc
  _ = ∑ y ∈ P.Y, (realizedCodes P y).card := cross_card_sum_eq P
  _ ≤ ∑ _y ∈ P.Y, C := sum_le_sum h
  _ = _ := by simp [Nat.mul_comm]

/-- The per-target cap may itself be real, e.g. a nonintegral function of a degree. -/
theorem cross_card_sum_le_real {C : ℝ} (h : ∀ y ∈ P.Y, ((realizedCodes P y).card : ℝ) ≤ C) :
    ∑ i ∈ P.U, ((crossSet P i).card : ℝ) ≤ C * (P.Y.card : ℝ) := calc
  _ = ∑ y ∈ P.Y, ((realizedCodes P y).card : ℝ) := by exact_mod_cast cross_card_sum_eq P
  _ ≤ ∑ _y ∈ P.Y, C := sum_le_sum h
  _ = _ := by simp [mul_comm]

/- Numerical view. -/

/-- Forget the labels, retaining only the three strict populations. `Cut` does not
store the wall: for an actual pass its size is recovered by `card_sub_strictMass`. -/
def asCut (xs : S → Finset A) (ys : S → Finset B) (es : S → Finset L)
    (_wall : Finset L) (U : Finset S) : Cut S where
  cells := U
  edge := fun i => (es i).card
  source := fun i => (xs i).card
  crossing := fun i => (ys i).card

def cutData : Cut S := asCut (sourceSet P) (crossSet P) (edgeSet P) (wallSet P) P.U

@[simp] theorem cutData_cells : (cutData P).cells = P.U := rfl

@[simp] theorem cutData_edge (i : S) : (cutData P).edge i = ((edgeSet P i).card : ℝ) := rfl

@[simp] theorem cutData_source (i : S) : (cutData P).source i = ((sourceSet P i).card : ℝ) := rfl

@[simp] theorem cutData_crossing (i : S) : (cutData P).crossing i = ((crossSet P i).card : ℝ) := rfl

theorem card_eq_wall_add_strictMass :
    (P.E.card : ℝ) = ((wallSet P).card : ℝ) + (cutData P).strictMass := by
  change (P.E.card : ℝ) = _ + ∑ i ∈ P.U, ((edgeSet P i).card : ℝ)
  exact_mod_cast card_partition P

theorem card_sub_strictMass : (P.E.card : ℝ) - (cutData P).strictMass = (wallSet P).card :=
  sub_eq_iff_eq_add.mpr (card_eq_wall_add_strictMass P)

theorem strictMass_le_card : (cutData P).strictMass ≤ (P.E.card : ℝ) :=
  (le_add_of_nonneg_left (Nat.cast_nonneg (wallSet P).card)).trans_eq
    (card_eq_wall_add_strictMass P).symm

/-- Edge and source balance are separate hypotheses. Only the crossing sum is inferred
from a pointwise bound on **distinct realized strict codes**. -/
theorem cutData_bounds {edgeCap sourceCap C : ℝ}
    (he : ∀ i ∈ P.U, ((edgeSet P i).card : ℝ) ≤ edgeCap)
    (hx : ∀ i ∈ P.U, ((sourceSet P i).card : ℝ) ≤ sourceCap)
    (hc : ∀ y ∈ P.Y, ((realizedCodes P y).card : ℝ) ≤ C) :
    (cutData P).Bounds edgeCap sourceCap (C * (P.Y.card : ℝ)) :=
  ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => Nat.cast_nonneg _, fun _ _ => Nat.cast_nonneg _,
    he, hx, cross_card_sum_le_real P hc⟩

theorem cutData_bounds_nat {edgeCap sourceCap C : ℕ}
    (he : ∀ i ∈ P.U, (edgeSet P i).card ≤ edgeCap)
    (hx : ∀ i ∈ P.U, (sourceSet P i).card ≤ sourceCap)
    (hc : ∀ y ∈ P.Y, (realizedCodes P y).card ≤ C) :
    (cutData P).Bounds edgeCap sourceCap ((C : ℝ) * P.Y.card) :=
  cutData_bounds P (fun i hi => by exact_mod_cast he i hi)
    (fun i hi => by exact_mod_cast hx i hi) (fun y hy => by exact_mod_cast hc y hy)

section Reverse
variable (i : S) (c' : B → Option T) (U' : Finset T)
    (hc' : ∀ y ∈ crossSet P i, ∀ {j}, c' y = some j → j ∈ U')

/-- Start the opposite pass on exactly this strict cell. Only the roles switch;
`E` is the same finset of original labels, without reindexing or taking an image. -/
def reverseCell : Pass B A L T where
  X := crossSet P i
  Y := sourceSet P i
  E := edgeSet P i
  src := P.dst
  dst := P.src
  c := c'
  U := U'
  src_mem := fun _ he => (openEdge P he).2.2
  dst_mem := fun _ he => (openEdge P he).2.1
  complete := hc'

local notation "Q" => reverseCell P i c' U' hc'

theorem mem_leaf_edgeSet {j : T} {e : L} :
    e ∈ edgeSet Q j ↔ e ∈ P.E ∧ P.c (P.src e) = some i ∧ c' (P.dst e) = some j := by
  rw [mem_edgeSet]
  change (e ∈ edgeSet P i ∧ c' (P.dst e) = some j) ↔ _
  rw [mem_edgeSet, and_assoc]

/-- In original edge, X, Y order. In particular this uses the *crossing* list for leaf X. -/
theorem leaf_subsets (j : T) :
    edgeSet Q j ⊆ P.E ∧ crossSet Q j ⊆ P.X ∧ sourceSet Q j ⊆ P.Y :=
  ⟨fun _ he => edgeSet_subset P i (edgeSet_subset Q j he),
   fun _ hx => sourceSet_subset P i (crossSet_subset Q j hx),
   fun _ hy => crossSet_subset P i (sourceSet_subset Q j hy)⟩

theorem openLeaf {j : T} {e : L} (he : e ∈ edgeSet Q j) :
    e ∈ P.E ∧ P.src e ∈ crossSet Q j ∧ P.dst e ∈ sourceSet Q j := by
  obtain ⟨hE, hy, hx⟩ := openEdge Q he
  exact ⟨edgeSet_subset P i hE, hx, hy⟩

end Reverse
end
end Polar24.Graph
