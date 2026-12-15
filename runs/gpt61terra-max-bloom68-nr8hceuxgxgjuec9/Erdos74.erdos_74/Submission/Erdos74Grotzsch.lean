import Submission.Erdos74InfiniteFour
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sym
import Lean.Util.CollectAxioms

/-!
# A verified eleven-vertex triangle-free four-chromatic graph

The vertices 0--4 are a pentagon, 5--9 are its Mycielski shadows, and 10
is adjacent to all shadows.  Thus `F` is the Mycielski graph of `C₅` (the
Grötzsch graph).  This module verifies its chromatic number, triangle
freeness, and a nontrivial upper bound for the deletion distance of *every*
subgraph.  The finite computations below use kernel reduction (`decide`), not
native evaluation.  No statement in the sorry-backed specification is used.
-/

open Filter SimpleGraph

namespace Research74Grotzsch

/-- The twenty edges, each written once, with its smaller endpoint first. -/
def edgeTable : List (Fin 11 × Fin 11) :=
  [(0,1), (0,4), (0,6), (0,9), (1,2), (1,5), (1,7), (2,3), (2,6), (2,8),
   (3,4), (3,7), (3,9), (4,5), (4,8), (5,10), (6,10), (7,10), (8,10), (9,10)]

def edgeRel (x y : Fin 11) : Prop := (x, y) ∈ edgeTable

instance : DecidableRel edgeRel := fun x y =>
  inferInstanceAs (Decidable ((x, y) ∈ edgeTable))

/-- The explicit graph; `fromRel` symmetrizes the given list and removes loops. -/
def F : SimpleGraph (Fin 11) := SimpleGraph.fromRel edgeRel

instance : DecidableRel F.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel edgeRel).Adj)

set_option maxHeartbeats 10000000 in
/-- There is no triple of pairwise adjacent vertices. -/
lemma no_triangle : ∀ a b c : Fin 11,
    ¬ (F.Adj a b ∧ F.Adj b c ∧ F.Adj c a) := by
  decide

theorem triangle_free : F.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact no_triangle a b c ⟨hab, hbc, hac.symm⟩

/-- A concrete proper four-coloring: the shadow of a vertex has the same
    color, and the apex has a fresh fourth color. -/
def fourColor (v : Fin 11) : Fin 4 :=
  if v ∈ ({0, 2, 5, 7} : Finset (Fin 11)) then 0
  else if v ∈ ({1, 3, 6, 8} : Finset (Fin 11)) then 1
  else if v ∈ ({4, 9} : Finset (Fin 11)) then 2
  else 3

set_option maxHeartbeats 10000000 in
lemma fourColor_valid : ∀ a b : Fin 11, F.Adj a b → fourColor a ≠ fourColor b := by
  decide

theorem colorable_four : F.Colorable 4 :=
  ⟨SimpleGraph.Coloring.mk fourColor (fun h => fourColor_valid _ _ h)⟩

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A small, finite certificate that the displayed edge list has no proper
    three-coloring.  The order of the quantifiers exposes the edges as soon as
    both endpoints have been chosen, so the kernel computation is short. -/
lemma no_three_color_assignment :
    ∀ a b : Fin 3, a ≠ b →
    ∀ c : Fin 3, b ≠ c →
    ∀ d : Fin 3, c ≠ d →
    ∀ e : Fin 3, a ≠ e → d ≠ e →
    ∀ f : Fin 3, b ≠ f → e ≠ f →
    ∀ g : Fin 3, a ≠ g → c ≠ g →
    ∀ h : Fin 3, b ≠ h → d ≠ h →
    ∀ i : Fin 3, c ≠ i → e ≠ i →
    ∀ j : Fin 3, a ≠ j → d ≠ j →
    ∀ k : Fin 3, f ≠ k → g ≠ k → h ≠ k → i ≠ k → j ≠ k → False := by
  decide

theorem not_colorable_three : ¬ F.Colorable 3 := by
  rintro ⟨c⟩
  have edge (a b : Fin 11) (hab : F.Adj a b) : c a ≠ c b := c.valid hab
  exact no_three_color_assignment (c 0) (c 1) (edge 0 1 (by decide))
    (c 2) (edge 1 2 (by decide))
    (c 3) (edge 2 3 (by decide))
    (c 4) (edge 0 4 (by decide)) (edge 3 4 (by decide))
    (c 5) (edge 1 5 (by decide)) (edge 4 5 (by decide))
    (c 6) (edge 0 6 (by decide)) (edge 2 6 (by decide))
    (c 7) (edge 1 7 (by decide)) (edge 3 7 (by decide))
    (c 8) (edge 2 8 (by decide)) (edge 4 8 (by decide))
    (c 9) (edge 0 9 (by decide)) (edge 3 9 (by decide))
    (c 10) (edge 5 10 (by decide)) (edge 6 10 (by decide))
      (edge 7 10 (by decide)) (edge 8 10 (by decide)) (edge 9 10 (by decide))

theorem chromatic_four : F.chromaticNumber = 4 := by
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := F) (n := 3)).mpr
    ⟨colorable_four, not_colorable_three⟩
  norm_num at h ⊢
  exact h

/-- Five four-edge cuts.  Each is a matching, and deleting any of them makes
    the whole graph bipartite. -/
def cutEdges : Fin 5 → Finset (Sym2 (Fin 11))
  | 0 => {s((0 : Fin 11), 6), s((1 : Fin 11), 2), s((3 : Fin 11), 7), s((9 : Fin 11), 10)}
  | 1 => {s((0 : Fin 11), 1), s((2 : Fin 11), 6), s((4 : Fin 11), 5), s((8 : Fin 11), 10)}
  | 2 => {s((0 : Fin 11), 4), s((1 : Fin 11), 5), s((3 : Fin 11), 9), s((7 : Fin 11), 10)}
  | 3 => {s((0 : Fin 11), 9), s((2 : Fin 11), 8), s((3 : Fin 11), 4), s((6 : Fin 11), 10)}
  | _ => {s((1 : Fin 11), 7), s((2 : Fin 11), 3), s((4 : Fin 11), 8), s((5 : Fin 11), 10)}

/-- One side of a bipartition after deleting the corresponding cut. -/
def colorOnes : Fin 5 → Finset (Fin 11)
  | 0 => {0, 3, 5, 6, 7, 8}
  | 1 => {2, 4, 5, 6, 7, 9}
  | 2 => {1, 3, 5, 6, 8, 9}
  | 3 => {0, 2, 5, 7, 8, 9}
  | _ => {1, 4, 6, 7, 8, 9}

def cutColor (i : Fin 5) (v : Fin 11) : Fin 2 :=
  if v ∈ colorOnes i then 1 else 0

set_option maxHeartbeats 10000000 in
lemma cutColor_valid : ∀ i : Fin 5, ∀ a b : Fin 11,
    F.Adj a b → s(a,b) ∉ cutEdges i → cutColor i a ≠ cutColor i b := by
  decide

lemma cut_bipartite (i : Fin 5) :
    (F.deleteEdges (cutEdges i : Set (Sym2 (Fin 11)))).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (cutColor i) ?_⟩
  intro a b hab
  rw [SimpleGraph.deleteEdges_adj] at hab
  exact cutColor_valid i a b hab.1 hab.2

lemma cut_card (i : Fin 5) : (cutEdges i).card = 4 := by
  fin_cases i <;> decide

/-- A monotone bound on the local deletion profile.  It is zero through size
    four, one for sizes 5--7, two for sizes 8--9, three at size 10, and
    four thereafter. -/
def startupBudget (n : ℕ) : ℕ :=
  if n < 5 then 0 else if n < 8 then 1 else if n < 10 then 2 else if n < 11 then 3 else 4

lemma startupBudget_mono : Monotone startupBudget := by
  intro a b hab
  unfold startupBudget
  split_ifs <;> omega

/-- Number of edges of cut `i` with both endpoints in a vertex set. -/
def cutCount (i : Fin 5) (S : Finset (Fin 11)) : ℕ :=
  ((cutEdges i) ∩ S.sym2).card

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- This exhaustively checks all `2^11` vertex sets.  The displayed five cuts
    suffice to meet `startupBudget`, even for the full induced graph; arbitrary
    subgraphs are handled separately below. -/
lemma cuts_cover_all_vertex_sets : ∀ S : Finset (Fin 11),
    ∃ i : Fin 5, cutCount i S ≤ startupBudget S.card := by
  decide

/-- Every subgraph, induced or not, can be bipartized within the advertised
    budget by restricting one of the five cuts to its actual edge set. -/
theorem subgraph_min_le_startupBudget (A : F.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ startupBudget A.verts.ncard := by
  classical
  let S : Finset (Fin 11) := (Set.toFinite A.verts).toFinset
  obtain ⟨i, hi⟩ := cuts_cover_all_vertex_sets S
  have hcut := Research74InfiniteFour.subgraph_min_le_inter_cut F
    (cutEdges i : Set (Sym2 (Fin 11))) (cut_bipartite i) A
  have hsub : A.edgeSet ∩ (cutEdges i : Set (Sym2 (Fin 11))) ⊆
      ((cutEdges i ∩ S.sym2 : Finset (Sym2 (Fin 11))) : Set (Sym2 (Fin 11))) := by
    intro e ⟨he, hcut'⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : A.Adj a b := Subgraph.mem_edgeSet.mp he
      have ha : a ∈ S := by simpa [S] using A.edge_vert hab
      have hb : b ∈ S := by simpa [S] using A.edge_vert hab.symm
      exact Finset.mem_inter.mpr ⟨hcut', Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩⟩
  calc
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤
        (A.edgeSet ∩ (cutEdges i : Set (Sym2 (Fin 11)))).ncard := hcut
    _ ≤ (cutEdges i ∩ S.sym2).card := by
      have h := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at h
      exact h
    _ = cutCount i S := rfl
    _ ≤ startupBudget S.card := hi
    _ = startupBudget A.verts.ncard := by
      change startupBudget (Set.toFinite A.verts).toFinset.card = _
      rw [← Set.ncard_eq_toFinset_card A.verts (Set.toFinite _)]

theorem max_le_startupBudget (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F n ≤ startupBudget n := by
  apply csSup_le'
  rintro _ ⟨A, hcard, _, rfl⟩
  simpa [hcard] using subgraph_min_le_startupBudget A

/-- In particular, all subgraphs on at most four vertices are bipartite. -/
theorem small_subgraph_bipartite (A : F.Subgraph) (hcard : A.verts.ncard ≤ 4) :
    A.coe.IsBipartite := by
  apply (Partial74.finite_min_eq_zero_iff A (Set.toFinite _)).mp
  apply Nat.eq_zero_of_le_zero
  simpa [startupBudget, show A.verts.ncard < 5 by omega] using
    subgraph_min_le_startupBudget A

end Research74Grotzsch

/- The imports include `Submission.Spec`, but none of this module's
   declarations may depend on either conjectural declaration in that file. -/
open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74Grotzsch
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    if ns.isPrefixOf name then names.push name else names
  if declarations.isEmpty then
    throwError "No declarations found in namespace {ns}"
  for name in declarations do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Declaration {name} depends on disallowed axiom {axiomName}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations; permitted: propext, Classical.choice, Quot.sound."

#print axioms Research74Grotzsch.chromatic_four
#print axioms Research74Grotzsch.triangle_free
#print axioms Research74Grotzsch.small_subgraph_bipartite
#print axioms Research74Grotzsch.max_le_startupBudget
