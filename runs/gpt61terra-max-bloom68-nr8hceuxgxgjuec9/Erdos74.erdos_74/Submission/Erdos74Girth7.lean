import Submission.Erdos74Girth7Certificate
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Lean.Util.CollectAxioms

/-!
# A 22-vertex four-chromatic graph with odd girth seven

This explicit layered Mycielski graph has three copies of the vertices of
`C₇`, plus an apex.  The adjacent-layer and base edges are inherited from the
heptagon; the apex is adjacent precisely to the top layer.  A seven-cut
certificate proves every subgraph on at most six vertices is bipartite, and
one explicit six-edge cut bipartizes the whole graph.  All finite checks use
kernel-reduced `decide`.  No conjectural statement from `Spec` is used.
-/

open SimpleGraph

namespace Research74Girth7

open Research74Girth7Certificate

def edgeTable7 : List (Fin 22 × Fin 22) :=
  [
   (0,1), (0,6), (0,8), (0,13), (1,2), (1,7), (1,9),
   (2,3), (2,8), (2,10), (3,4), (3,9), (3,11), (4,5),
   (4,10), (4,12), (5,6), (5,11), (5,13), (6,7), (6,12),
   (7,15), (7,20), (8,14), (8,16), (9,15), (9,17), (10,16),
   (10,18), (11,17), (11,19), (12,18), (12,20), (13,14), (13,19),
   (14,21), (15,21), (16,21), (17,21), (18,21), (19,21), (20,21)
  ]

def edgeRel7 (x y : Fin 22) : Prop := (x, y) ∈ edgeTable7
instance : DecidableRel edgeRel7 := fun x y =>
  inferInstanceAs (Decidable ((x, y) ∈ edgeTable7))
def F7 : SimpleGraph (Fin 22) := SimpleGraph.fromRel edgeRel7
instance : DecidableRel F7.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel edgeRel7).Adj)

def base (i : Fin 7) : Fin 22 := ⟨i.val, by omega⟩
def mid (i : Fin 7) : Fin 22 := ⟨i.val + 7, by omega⟩
def top (i : Fin 7) : Fin 22 := ⟨i.val + 14, by omega⟩
def apex : Fin 22 := 21

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma base_edges : ∀ i j : Fin 7,
    F7.Adj (base i) (base j) ↔ (cycleGraph 7).Adj i j := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma cross01 : ∀ i j : Fin 7,
    F7.Adj (base i) (mid j) ↔ (cycleGraph 7).Adj i j := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma cross12 : ∀ i j : Fin 7,
    F7.Adj (mid i) (top j) ↔ (cycleGraph 7).Adj i j := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma top_apex : ∀ i : Fin 7, F7.Adj (top i) apex := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- The layers and apex have no edges beyond the generalized Mycielski
construction described above. -/
lemma other_layer_edges : ∀ i j : Fin 7,
    ¬ F7.Adj (mid i) (mid j) ∧ ¬ F7.Adj (top i) (top j) ∧
    ¬ F7.Adj (base i) (top j) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma apex_neighbors : ∀ i : Fin 7,
    F7.Adj apex (top i) ∧ ¬ F7.Adj apex (base i) ∧ ¬ F7.Adj apex (mid i) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma vertices_exhausted : ∀ v : Fin 22,
    (∃ i : Fin 7, base i = v) ∨ (∃ i : Fin 7, mid i = v) ∨
    (∃ i : Fin 7, top i = v) ∨ apex = v := by decide

def color4 (v : Fin 22) : Fin 4 :=
  if v.val = 21 then 3 else if v.val % 7 = 6 then 2
  else if v.val % 7 % 2 = 0 then 0 else 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma color4_valid : ∀ a b : Fin 22, F7.Adj a b → color4 a ≠ color4 b := by decide

theorem colorable_four : F7.Colorable 4 :=
  ⟨SimpleGraph.Coloring.mk color4 (fun h => color4_valid _ _ h)⟩

def pick (r a b c : Fin 3) : Fin 3 := if a = r then c else if b = r then a else b

def bit (r a : Fin 3) : Fin 2 := if a = r + 1 then 0 else 1

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma pick_ne : ∀ r a b c : Fin 3, c ≠ r → pick r a b c ≠ r := by decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma pick_compatible : ∀ r a b c A B C : Fin 3,
    c ≠ r → C ≠ r → a ≠ A → a ≠ B → b ≠ A → b ≠ C → c ≠ B →
    pick r a b c ≠ pick r A B C := by decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
lemma bit_valid : ∀ r a b : Fin 3, a ≠ r → b ≠ r → a ≠ b → bit r a ≠ bit r b := by decide

theorem not_colorable_three : ¬ F7.Colorable 3 := by
  rintro ⟨c⟩
  let r := c apex
  let p : Fin 7 → Fin 3 := fun i => pick r (c (base i)) (c (mid i)) (c (top i))
  have htop (i : Fin 7) : c (top i) ≠ r := c.valid (top_apex i)
  have hpr (i : Fin 7) : p i ≠ r := pick_ne _ _ _ _ (htop i)
  have hp (i j : Fin 7) (hij : (cycleGraph 7).Adj i j) : p i ≠ p j := by
    apply pick_compatible
    · exact htop i
    · exact htop j
    · exact c.valid ((base_edges i j).mpr hij)
    · exact c.valid ((cross01 i j).mpr hij)
    · exact (c.valid ((cross01 j i).mpr hij.symm)).symm
    · exact c.valid ((cross12 i j).mpr hij)
    · exact (c.valid ((cross12 j i).mpr hij.symm)).symm
  have hc : (cycleGraph 7).Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun i => bit r (p i)) ?_⟩
    intro i j hij
    exact bit_valid r _ _ (hpr i) (hpr j) (hp i j hij)
  have hχ : (cycleGraph 7).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 7 (by decide) (by decide)
  have h := hc.chromaticNumber_le
  rw [hχ] at h
  norm_num at h

theorem chromatic_four : F7.chromaticNumber = 4 := by
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := F7) (n := 3)).mpr
    ⟨colorable_four, not_colorable_three⟩
  norm_num at h ⊢
  exact h

def cutSet (i : Fin 7) : Finset (Sym2 (Fin 22)) :=
  (cutPairs i).image (fun p => s(p.1,p.2))

def colorOnes : Fin 7 → Finset (Fin 22)
  | 0 => {0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20}
  | 1 => {0, 3, 5, 7, 10, 12, 14, 15, 16, 17, 19}
  | 2 => {0, 2, 4, 7, 9, 11, 14, 16, 18, 19, 20}
  | 3 => {1, 3, 4, 6, 8, 13, 14, 15, 16, 17, 18, 19, 20}
  | 4 => {2, 4, 6, 9, 11, 13, 14, 15, 16, 17, 18, 20}
  | 5 => {1, 3, 5, 8, 10, 14, 15, 17, 18, 19, 20}
  | _ => {0, 2, 5, 7, 9, 12, 14, 16, 17, 18, 19}

def cutColor (i : Fin 7) (v : Fin 22) : Fin 2 :=
  if v ∈ colorOnes i then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cutColor_valid : ∀ i : Fin 7, ∀ a b : Fin 22,
    F7.Adj a b → s(a,b) ∉ cutSet i → cutColor i a ≠ cutColor i b := by
  decide

lemma cut_bipartite (i : Fin 7) :
    (F7.deleteEdges (cutSet i : Set (Sym2 (Fin 22)))).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (cutColor i) ?_⟩
  intro a b hab
  rw [SimpleGraph.deleteEdges_adj] at hab
  exact cutColor_valid i a b hab.1 hab.2

lemma cut_card_le (i : Fin 7) : (cutSet i).card ≤ 8 := by
  fin_cases i <;> decide


def globalCut : Finset (Sym2 (Fin 22)) :=
  {s((7 : Fin 22),15), s((1 : Fin 22),9), s((2 : Fin 22),3),
   s((4 : Fin 22),10), s((12 : Fin 22),18), s((20 : Fin 22),21)}

def globalColor (v : Fin 22) : Fin 2 :=
  if v ∈ ({0, 2, 3, 5, 7, 12, 14, 15, 16, 17, 18, 19} : Finset (Fin 22)) then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
lemma globalColor_valid : ∀ a b : Fin 22,
    F7.Adj a b → s(a,b) ∉ globalCut → globalColor a ≠ globalColor b := by decide

lemma globalCut_bipartite :
    (F7.deleteEdges (globalCut : Set (Sym2 (Fin 22)))).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk globalColor ?_⟩
  intro a b hab
  rw [SimpleGraph.deleteEdges_adj] at hab
  exact globalColor_valid a b hab.1 hab.2

lemma globalCut_card : globalCut.card = 6 := by decide

/-- A subgraph supported on at most six vertices can avoid one of the cuts. -/
theorem small_bipartite (A : F7.Subgraph)
    (hcard : A.verts.ncard ≤ 6) : A.coe.IsBipartite := by
  classical
  let S : Finset (Fin 22) := (Set.toFinite A.verts).toFinset
  have hS : S.card ≤ 6 := by
    change (Set.toFinite A.verts).toFinset.card ≤ 6
    rw [← Set.ncard_eq_toFinset_card A.verts (Set.toFinite _)]
    exact hcard
  obtain ⟨i, hi⟩ := safe_cut S hS
  refine ⟨SimpleGraph.Coloring.mk (fun v => cutColor i v.1) ?_⟩
  intro u v huv
  apply cutColor_valid i u.1 v.1 (A.adj_sub huv)
  intro he
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp he
  have hu : u.1 ∈ S := by simpa [S] using u.2
  have hv : v.1 ∈ S := by simpa [S] using v.2
  rcases Sym2.eq_iff.mp heq with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · exact hi p hp ⟨by simpa [hp1] using hu, by simpa [hp2] using hv⟩
  · exact hi p hp ⟨by simpa [hp1] using hv, by simpa [hp2] using hu⟩

def budget7 (n : ℕ) : ℕ := if n < 7 then 0 else 6

lemma budget7_mono : Monotone budget7 := by
  intro a b hab
  unfold budget7
  split_ifs <;> omega

lemma subgraph_min_le_budget (A : F7.Subgraph) :
    Erdos74.SimpleGraph.minEdgeDistToBipartite A ≤ budget7 A.verts.ncard := by
  by_cases hn : A.verts.ncard < 7
  · rw [Partial74.min_eq_zero_of_bipartite A (small_bipartite A (by omega))]
    simp [budget7, hn]
  · have h := Research74InfiniteFour.subgraph_min_le_inter_cut F7
      (globalCut : Set (Sym2 (Fin 22))) globalCut_bipartite A
    have hcut : (A.edgeSet ∩ (globalCut : Set (Sym2 (Fin 22)))).ncard ≤ 6 := by
      calc
        _ ≤ (globalCut : Set (Sym2 (Fin 22))).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right globalCut.finite_toSet
        _ = 6 := by rw [Set.ncard_coe_finset, globalCut_card]
    exact h.trans (by simpa [budget7, hn] using hcut)

theorem max_le_budget (n : ℕ) :
    Erdos74.SimpleGraph.maxSubgraphEdgeDistToBipartite F7 n ≤ budget7 n := by
  apply csSup_le'
  rintro _ ⟨A, hcard, _, rfl⟩
  simpa [hcard] using subgraph_min_le_budget A

/-- In a graph where every finite subgraph on at most six vertices is
bipartite, an odd closed walk has length at least seven. -/
theorem no_short_odd_walk_of_small_subgraphs {V : Type*} (G : SimpleGraph V)
    (hsmall : ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ 6 → A.coe.IsBipartite)
    (v : V) (w : G.Walk v v) (hodd : Odd w.length) : 7 ≤ w.length := by
  classical
  by_contra hn
  have hlen : w.length + 1 ≤ 6 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hv : w.toSubgraph.verts = (w.support.toFinset : Set V) := by
    ext x
    simp
  have hfin : w.toSubgraph.verts.Finite := by
    rw [hv]
    exact Finset.finite_toSet _
  have hcard : w.toSubgraph.verts.ncard ≤ 6 := by
    rw [hv, Set.ncard_coe_finset]
    calc
      _ ≤ w.support.length := List.toFinset_card_le w.support
      _ = w.length + 1 := w.length_support
      _ ≤ 6 := hlen
  have hbip := hsmall w.toSubgraph hfin hcard
  have heven : Even w.mapToSubgraph.length :=
    SimpleGraph.two_colorable_iff_forall_loop_even.mp hbip
      ⟨v, w.start_mem_verts_toSubgraph⟩ w.mapToSubgraph
  have hlength : w.mapToSubgraph.length = w.length := by
    have h := congrArg SimpleGraph.Walk.length w.map_mapToSubgraph_hom
    rw [SimpleGraph.Walk.length_map] at h
    exact h
  rw [hlength] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- The original heptagon is an induced subgraph. -/
def heptagonEmbedding : cycleGraph 7 ↪g F7 where
  toFun := base
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin 22 => x.val) h
  map_rel_iff' := base_edges _ _

/-- Every odd closed walk has length at least seven. -/
theorem odd_walk_length_ge_seven (v : Fin 22) (w : F7.Walk v v)
    (hodd : Odd w.length) : 7 ≤ w.length := by
  apply no_short_odd_walk_of_small_subgraphs F7
  · intro A _ hcard
    exact small_bipartite A hcard
  · exact hodd

/-- The lower bound is attained by the original heptagon, so the odd
    girth is exactly seven (the ordinary girth may be smaller). -/
theorem contains_seven_cycle : ∃ v : Fin 22, ∃ w : F7.Walk v v,
    w.IsCycle ∧ w.length = 7 := by
  refine ⟨heptagonEmbedding.toHom (0 : Fin 7), (cycleGraph.cycle 4).map heptagonEmbedding.toHom, ?_, ?_⟩
  · exact (SimpleGraph.Walk.isCycle_map_iff_of_injective heptagonEmbedding.injective).mpr
      cycleGraph.isCycle_cycle
  · rw [SimpleGraph.Walk.length_map, cycleGraph.length_cycle]

end Research74Girth7

open Lean Elab Command in
run_cmd do
  let ns : Name := `Research74Girth7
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

#print axioms Research74Girth7.chromatic_four
#print axioms Research74Girth7.small_bipartite
#print axioms Research74Girth7.max_le_budget
#print axioms Research74Girth7.odd_walk_length_ge_seven
#print axioms Research74Girth7.contains_seven_cycle
