import Mathlib

/-!
# Tree Edge Deletion Partition and Induced Subtrees

Given a finite tree `T : SimpleGraph V` and an edge `T.Adj r r₁`, deleting `s(r, r₁)` splits
`V` into two disjoint sets `leftSide T r r₁` (containing `r`) and `rightSide T r r₁`
(containing `r₁`), with no edges between them other than `s(r, r₁)`.

We prove that the induced subgraphs on `leftSide`, `rightSide`, `leftPlus := insert r₁ leftSide`,
and `rightPlus := insert r rightSide` are all trees, and establish their cardinality relations
and neighbor properties.
-/

namespace Erdos548

section TreeSplit

variable {V : Type*} {T : SimpleGraph V}

/-- The set of vertices reachable from `r` after deleting edge `s(r, r₁)`. -/
def leftSide (T : SimpleGraph V) (r r₁ : V) : Set V :=
  {x | (T.deleteEdges {s(r, r₁)}).Reachable r x}

/-- The set of vertices reachable from `r₁` after deleting edge `s(r, r₁)`. -/
def rightSide (T : SimpleGraph V) (r r₁ : V) : Set V :=
  {x | (T.deleteEdges {s(r, r₁)}).Reachable r₁ x}

/-- `leftSide` augmented with `r₁`. -/
def leftPlus (T : SimpleGraph V) (r r₁ : V) : Set V :=
  insert r₁ (leftSide T r r₁)

/-- `rightSide` augmented with `r`. -/
def rightPlus (T : SimpleGraph V) (r r₁ : V) : Set V :=
  insert r (rightSide T r r₁)

lemma rightSide_eq_leftSide_symm (T : SimpleGraph V) (r r₁ : V) :
    rightSide T r r₁ = leftSide T r₁ r := by
  simp only [rightSide, leftSide, Sym2.eq_swap]

lemma rightPlus_eq_leftPlus_symm (T : SimpleGraph V) (r r₁ : V) :
    rightPlus T r r₁ = leftPlus T r₁ r := by
  simp only [rightPlus, leftPlus, rightSide_eq_leftSide_symm]

lemma left_mem_leftSide (T : SimpleGraph V) (r r₁ : V) : r ∈ leftSide T r r₁ :=
  SimpleGraph.Reachable.refl r

lemma right_mem_rightSide (T : SimpleGraph V) (r r₁ : V) : r₁ ∈ rightSide T r r₁ :=
  SimpleGraph.Reachable.refl r₁

lemma left_mem_leftPlus (T : SimpleGraph V) (r r₁ : V) : r ∈ leftPlus T r r₁ :=
  Set.mem_insert_of_mem r₁ (left_mem_leftSide T r r₁)

lemma right_mem_leftPlus (T : SimpleGraph V) (r r₁ : V) : r₁ ∈ leftPlus T r r₁ :=
  Set.mem_insert r₁ _

lemma left_mem_rightPlus (T : SimpleGraph V) (r r₁ : V) : r ∈ rightPlus T r r₁ :=
  Set.mem_insert r _

lemma right_mem_rightPlus (T : SimpleGraph V) (r r₁ : V) : r₁ ∈ rightPlus T r r₁ :=
  Set.mem_insert_of_mem r (right_mem_rightSide T r r₁)

lemma not_reachable_deleteEdge_of_isTree (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁) :
    ¬ (T.deleteEdges {s(r, r₁)}).Reachable r r₁ :=
  (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hrr₁)

lemma right_not_mem_leftSide (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁) :
    r₁ ∉ leftSide T r r₁ :=
  not_reachable_deleteEdge_of_isTree hT hrr₁

lemma left_not_mem_rightSide (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁) :
    r ∉ rightSide T r r₁ := by
  rw [rightSide_eq_leftSide_symm]
  exact right_not_mem_leftSide hT hrr₁.symm

lemma disjoint_leftSide_rightSide (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁) :
    Disjoint (leftSide T r r₁) (rightSide T r r₁) := by
  rw [Set.disjoint_left]
  intro x hxL hxR
  exact not_reachable_deleteEdge_of_isTree hT hrr₁ (hxL.trans hxR.symm)

lemma mem_leftSide_or_rightSide (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁) (x : V) :
    x ∈ leftSide T r r₁ ∨ x ∈ rightSide T r r₁ := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath r x
  by_cases he : s(r, r₁) ∈ p.edges
  · right
    have hr₁_mem : r₁ ∈ p.support := p.snd_mem_support_of_mem_edges he
    have htake_edge : s(r, r₁) ∈ (p.takeUntil r₁ hr₁_mem).edges :=
      (p.takeUntil r₁ hr₁_mem).mem_edges_of_not_reachable_deleteEdges
        (not_reachable_deleteEdge_of_isTree hT hrr₁)
    have hdisj := hp.isTrail.disjoint_edges_takeUntil_dropUntil hr₁_mem
    have hdrop_not : s(r, r₁) ∉ (p.dropUntil r₁ hr₁_mem).edges :=
      List.disjoint_left.mp hdisj htake_edge
    exact ⟨(p.dropUntil r₁ hr₁_mem).toDeleteEdge s(r, r₁) hdrop_not⟩
  · left
    exact ⟨p.toDeleteEdge s(r, r₁) he⟩

lemma eq_of_adj_leftSide_rightSide (hT : T.IsTree) {r r₁ x y : V} (hrr₁ : T.Adj r r₁)
    (hx : x ∈ leftSide T r r₁) (hy : y ∈ rightSide T r r₁) (hxy : T.Adj x y) :
    x = r ∧ y = r₁ := by
  have heq : s(x, y) = s(r, r₁) := by
    by_contra hne
    have hadj' : (T.deleteEdges {s(r, r₁)}).Adj x y :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hne⟩
    have hreach : (T.deleteEdges {s(r, r₁)}).Reachable r r₁ :=
      (hx.trans hadj'.reachable).trans hy.symm
    exact not_reachable_deleteEdge_of_isTree hT hrr₁ hreach
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd hx (right_not_mem_leftSide hT hrr₁)

lemma isTree_induce_leftSide (hT : T.IsTree) {r r₁ : V} :
    (T.induce (leftSide T r r₁)).IsTree := by
  classical
  have : Nonempty (leftSide T r r₁) := ⟨⟨r, left_mem_leftSide T r r₁⟩⟩
  refine ⟨⟨?_⟩, hT.isAcyclic.induce _⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨w⟩ := hx.symm.trans hy
  have hsupp : ∀ z ∈ (w.map (SimpleGraph.Hom.ofLE (T.deleteEdges_le {s(r, r₁)}))).support,
      z ∈ leftSide T r r₁ := by
    intro z hz
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨z', hz', rfl⟩
    exact hx.trans ⟨w.takeUntil z' hz'⟩
  exact ⟨(w.map (SimpleGraph.Hom.ofLE (T.deleteEdges_le {s(r, r₁)}))).induce
    (leftSide T r r₁) hsupp⟩

lemma isTree_induce_rightSide (hT : T.IsTree) {r r₁ : V} :
    (T.induce (rightSide T r r₁)).IsTree := by
  rw [rightSide_eq_leftSide_symm]
  exact isTree_induce_leftSide hT

lemma isTree_induce_leftPlus (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁) :
    (T.induce (leftPlus T r r₁)).IsTree := by
  have : Nonempty (leftPlus T r r₁) := ⟨⟨r, left_mem_leftPlus T r r₁⟩⟩
  have hsub : leftSide T r r₁ ⊆ leftPlus T r r₁ := Set.subset_insert r₁ _
  have hLtree : (T.induce (leftSide T r r₁)).IsTree := isTree_induce_leftSide hT
  have hreach_from_r : ∀ x : leftPlus T r r₁,
      (T.induce (leftPlus T r r₁)).Reachable ⟨r, left_mem_leftPlus T r r₁⟩ x := by
    rintro ⟨x, hx⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxL
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hrr₁)
    · have hreachL := hLtree.connected ⟨r, left_mem_leftSide T r r₁⟩ ⟨x, hxL⟩
      exact hreachL.map (T.induceHomOfLE hsub).toHom
  refine ⟨⟨?_⟩, hT.isAcyclic.induce _⟩
  intro x y
  exact (hreach_from_r x).symm.trans (hreach_from_r y)

lemma isTree_induce_rightPlus (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁) :
    (T.induce (rightPlus T r r₁)).IsTree := by
  rw [rightPlus_eq_leftPlus_symm]
  exact isTree_induce_leftPlus hT hrr₁.symm

section FiniteTree

lemma card_leftSide_add_rightSide [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁)
    [Fintype (leftSide T r r₁)] [Fintype (rightSide T r r₁)] :
    Fintype.card (leftSide T r r₁) + Fintype.card (rightSide T r r₁) = Fintype.card V := by
  have hdisj : Disjoint (leftSide T r r₁).toFinset (rightSide T r r₁).toFinset := by
    rw [Set.disjoint_toFinset]
    exact disjoint_leftSide_rightSide hT hrr₁
  have hunion : (leftSide T r r₁).toFinset ∪ (rightSide T r r₁).toFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
    exact mem_leftSide_or_rightSide hT hrr₁ x
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at hcard
  rw [hcard]
  simp only [Set.toFinset_card]

lemma one_le_card_leftSide (T : SimpleGraph V) (r r₁ : V) [Fintype (leftSide T r r₁)] :
    1 ≤ Fintype.card (leftSide T r r₁) := by
  have : Nonempty (leftSide T r r₁) := ⟨⟨r, left_mem_leftSide T r r₁⟩⟩
  exact Fintype.card_pos

lemma one_le_card_rightSide (T : SimpleGraph V) (r r₁ : V) [Fintype (rightSide T r r₁)] :
    1 ≤ Fintype.card (rightSide T r r₁) := by
  have : Nonempty (rightSide T r r₁) := ⟨⟨r₁, right_mem_rightSide T r r₁⟩⟩
  exact Fintype.card_pos

lemma card_leftPlus [DecidableEq V] (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁)
    [Fintype (leftSide T r r₁)] [Fintype (leftPlus T r r₁)] :
    Fintype.card (leftPlus T r r₁) = Fintype.card (leftSide T r r₁) + 1 := by
  have h1 : (leftPlus T r r₁).toFinset = insert r₁ (leftSide T r r₁).toFinset := by
    ext x
    rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset, leftPlus, Set.mem_insert_iff]
  have hnot : r₁ ∉ (leftSide T r r₁).toFinset := by
    simp [right_not_mem_leftSide hT hrr₁]
  have hcard : (leftPlus T r r₁).toFinset.card = (leftSide T r r₁).toFinset.card + 1 := by
    rw [h1, Finset.card_insert_of_notMem hnot]
  simpa only [Set.toFinset_card] using hcard

lemma card_rightPlus [DecidableEq V] (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁)
    [Fintype (rightSide T r r₁)] [Fintype (rightPlus T r r₁)] :
    Fintype.card (rightPlus T r r₁) = Fintype.card (rightSide T r r₁) + 1 := by
  have h1 : (rightPlus T r r₁).toFinset = insert r (rightSide T r r₁).toFinset := by
    ext x
    rw [Set.mem_toFinset, Finset.mem_insert, Set.mem_toFinset, rightPlus, Set.mem_insert_iff]
  have hnot : r ∉ (rightSide T r r₁).toFinset := by
    simp [left_not_mem_rightSide hT hrr₁]
  have hcard : (rightPlus T r r₁).toFinset.card = (rightSide T r r₁).toFinset.card + 1 := by
    rw [h1, Finset.card_insert_of_notMem hnot]
  simpa only [Set.toFinset_card] using hcard

/-- In any connected finite graph with at least 2 vertices, any given vertex has a neighbor. -/
lemma exists_adj_of_connected_of_two_le_card {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hconn : H.Connected) (hcard : 2 ≤ Fintype.card W) (v : W) :
    ∃ u : W, H.Adj v u := by
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact ⟨_, hadj⟩

/-- In any finite tree with at least 2 vertices, there exists an edge. -/
lemma exists_adj_of_isTree_of_two_le_card [Fintype V] (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ r r₁ : V, T.Adj r r₁ := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r⟩ := hne
  obtain ⟨r₁, hadj⟩ := exists_adj_of_connected_of_two_le_card hT.connected hcard r
  exact ⟨r, r₁, hadj⟩

/-- If `Fintype.card (rightSide T r r₁) = 1`, then every vertex other than `r₁` lies in `leftSide`. -/
lemma mem_leftSide_of_card_rightSide_eq_one (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁)
    [Fintype (rightSide T r r₁)] (hcard : Fintype.card (rightSide T r r₁) = 1)
    {x : V} (hx : x ≠ r₁) : x ∈ leftSide T r r₁ := by
  rcases mem_leftSide_or_rightSide hT hrr₁ x with hxL | hxR
  · exact hxL
  · exfalso
    have hsub : Subsingleton (rightSide T r r₁) :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have heq : (⟨x, hxR⟩ : rightSide T r r₁) = ⟨r₁, right_mem_rightSide T r r₁⟩ :=
      Subsingleton.elim _ _
    exact hx (congrArg Subtype.val heq)

/-- If `Fintype.card (rightSide T r r₁) = 1`, then `r` is the unique neighbor of `r₁` in `T`. -/
lemma eq_left_of_adj_right_of_card_rightSide_eq_one (hT : T.IsTree) {r r₁ : V} (hrr₁ : T.Adj r r₁)
    [Fintype (rightSide T r r₁)] (hcard : Fintype.card (rightSide T r r₁) = 1)
    {x : V} (hadj : T.Adj x r₁) : x = r := by
  have hne : x ≠ r₁ := hadj.ne
  have hxL : x ∈ leftSide T r r₁ :=
    mem_leftSide_of_card_rightSide_eq_one hT hrr₁ hcard hne
  exact (eq_of_adj_leftSide_rightSide hT hrr₁ hxL (right_mem_rightSide T r r₁) hadj).1

end FiniteTree

end TreeSplit

end Erdos548
