import FormalConjecturesUtil

/-! Edge partitions into simple cycles and individual edges. -/

open SimpleGraph

namespace Erdos184

universe u v
variable {V : Type u} {I : Type v}

/-- The number of edges of a (finitely supported) simple graph. -/
noncomputable def edgeCount (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

/-- A graph has no edge incident to a vertex outside `s`. -/
def On (G : SimpleGraph V) (s : Finset V) : Prop := ∀ ⦃x y⦄, G.Adj x y → x ∈ s ∧ y ∈ s

/-- An admissible (spanning) edge piece. Isolated ambient vertices are immaterial. -/
def GoodPiece (G : SimpleGraph V) : Prop :=
  edgeCount G = 1 ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edgeSet = G.edgeSet

/-- An edge partition indexed by a type. -/
structure EdgePartition (G : SimpleGraph V) (D : I → SimpleGraph V) : Prop where
  cover (e : Sym2 V) : e ∈ G.edgeSet ↔ ∃ i, e ∈ (D i).edgeSet
  disjoint : Pairwise (fun i j ↦ Disjoint (D i).edgeSet (D j).edgeSet)

/-- Existence of a partition with at most `b` pieces. -/
def Packed (G : SimpleGraph V) (b : ℝ) : Prop :=
  ∃ D : Finset (SimpleGraph V), D.sup id = G ∧
    (D : Set (SimpleGraph V)).PairwiseDisjoint SimpleGraph.edgeSet ∧
    (∀ H ∈ D, GoodPiece H) ∧ (D.card : ℝ) ≤ b

/-- The spanning graph consisting of the edges of a walk. -/
def walkGraph {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : SimpleGraph V :=
  p.toSubgraph.spanningCoe

@[simp] theorem edgeSet_walkGraph {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    (walkGraph p).edgeSet = p.edgeSet := by
  rw [walkGraph, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]

lemma EdgePartition.le {G : SimpleGraph V} {D : I → SimpleGraph V}
    (h : EdgePartition G D) (i : I) : D i ≤ G := by
  rw [← edgeSet_subset_edgeSet]
  exact fun e he ↦ (h.cover e).2 ⟨i, he⟩

lemma Packed.mono {G : SimpleGraph V} {a b : ℝ} (h : Packed G a) (hab : a ≤ b) : Packed G b :=
  let ⟨D, hD, hd, hp, hc⟩ := h
  ⟨D, hD, hd, hp, hc.trans hab⟩

lemma mem_edgeSet_sup_finset {D : Finset (SimpleGraph V)} {e : Sym2 V} :
    e ∈ (D.sup id).edgeSet ↔ ∃ H ∈ D, e ∈ H.edgeSet := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert H D hD ih => simp [Finset.sup_insert, edgeSet_sup, ih]

lemma Packed.of_indexed [Fintype I] {G : SimpleGraph V} {D : I → SimpleGraph V}
    (hd : EdgePartition G D) (hg : ∀ i, GoodPiece (D i)) : Packed G (Fintype.card I) := by
  classical
  let s := Finset.univ.image D
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · apply edgeSet_inj.mp
    ext e
    rw [mem_edgeSet_sup_finset, hd.cover]
    simp [s]
  · rintro _ hH _ hJ hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
    exact hd.disjoint (ne_of_apply_ne D hn)
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact hg i
  · exact_mod_cast (Finset.card_image_le.trans_eq Finset.card_univ : s.card ≤ Fintype.card I)

lemma Packed.bot {b : ℝ} (hb : 0 ≤ b) : Packed (⊥ : SimpleGraph V) b := by
  classical
  refine ⟨∅, by simp, by simp, by simp, by simpa⟩


lemma Packed.sup {G H : SimpleGraph V} {a b : ℝ}
    (hg : Packed G a) (hh : Packed H b) (hd : Disjoint G H) : Packed (G ⊔ H) (a + b) := by
  classical
  obtain ⟨D, rfl, hD, hpD, hbD⟩ := hg
  obtain ⟨E, rfl, hE, hpE, hbE⟩ := hh
  refine ⟨D ∪ E, Finset.sup_union, ?_, ?_, ?_⟩
  · intro P hP Q hQ hpq
    simp only [Finset.coe_union, Set.mem_union] at hP hQ
    have d {P Q : SimpleGraph V} (hP : P ∈ D) (hQ : Q ∈ E) :
        Disjoint P.edgeSet Q.edgeSet := by
      have l := Finset.le_sup (f := id) hP
      have r := Finset.le_sup (f := id) hQ
      exact (SimpleGraph.disjoint_edgeSet.mpr hd).mono (edgeSet_subset_edgeSet.mpr l)
        (edgeSet_subset_edgeSet.mpr r)
    rcases hP with hP | hP <;> rcases hQ with hQ | hQ
    · exact hD hP hQ hpq
    · exact d hP hQ
    · exact (d hQ hP).symm
    · exact hE hP hQ hpq
  · intro P hP
    exact (Finset.mem_union.mp hP).elim (hpD P) (hpE P)
  · exact (by exact_mod_cast Finset.card_union_le D E : ((D ∪ E).card : ℝ) ≤ D.card + E.card).trans
      (add_le_add hbD hbE)

lemma Packed.sdiff_sup {G H : SimpleGraph V} {a b : ℝ} (h : H ≤ G)
    (ha : Packed (G \ H) a) (hb : Packed H b) : Packed G (a + b) := by
  simpa only [sdiff_sup_cancel h] using ha.sup hb disjoint_sdiff_self_left

/-- Pack each element of an edge partition and combine the resulting pieces. -/
lemma Packed.of_parts {D : Finset (SimpleGraph V)} {b : SimpleGraph V → ℝ}
    (hd : (D : Set (SimpleGraph V)).PairwiseDisjoint SimpleGraph.edgeSet)
    (hb : ∀ H ∈ D, Packed H (b H)) : Packed (D.sup id) (∑ H ∈ D, b H) := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, Finset.sum_empty] using Packed.bot (V := V) le_rfl
  | insert H D hH ih =>
    rw [Finset.sup_insert, Finset.sum_insert hH]
    have hmem : (D : Set (SimpleGraph V)) ⊆ ↑(insert H D) := by simp
    refine (hb H (Finset.mem_insert_self _ _)).sup
      (ih (fun _ hP _ hQ hn ↦ hd (hmem hP) (hmem hQ) hn) (fun P hp ↦ hb P (hmem hp))) ?_
    rw [← SimpleGraph.disjoint_edgeSet]
    refine Set.disjoint_left.mpr (fun e heH heD ↦ ?_)
    obtain ⟨P, hp, heP⟩ := mem_edgeSet_sup_finset.mp heD
    exact (Set.disjoint_left.mp (hd (Finset.mem_insert_self _ _) (hmem hp) (by
      exact (ne_of_mem_of_not_mem hp hH).symm))) heH heP

open scoped Classical in
lemma edgeCount_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V) :
    edgeCount G = G.edgeFinset.card := by rw [edgeCount, ← coe_edgeFinset, Set.ncard_coe_finset]

lemma Packed.singletons [Fintype V] (G : SimpleGraph V) : Packed G (edgeCount G) := by
  classical
  let D (e : G.edgeFinset) : SimpleGraph V := fromEdgeSet {e.val}
  have he (e : G.edgeFinset) : e.val ∈ G.edgeSet := mem_edgeFinset.mp e.property
  have hD (e : G.edgeFinset) : (D e).edgeSet = {e.val} := by
    change (fromEdgeSet _).edgeSet = _
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr (fun _ hx hd ↦
      G.not_isDiag_of_mem_edgeSet (he e) (Set.mem_singleton_iff.mp hx ▸ hd)))
  have hp : EdgePartition G D := by
    refine ⟨fun e ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [hD, Set.mem_singleton_iff, Subtype.exists, mem_edgeFinset]
      exact ⟨fun h ↦ ⟨e, h, rfl⟩, fun ⟨f, hf, he⟩ ↦ he.symm ▸ hf⟩
    · simp only [hD, Set.disjoint_singleton]
      exact fun h ↦ hij (Subtype.ext (Set.mem_singleton_iff.mp h))
  have h := Packed.of_indexed hp (fun i ↦ Or.inl (by rw [edgeCount, hD, Set.ncard_singleton]))
  simpa only [Fintype.card_coe, edgeCount_eq_card_edgeFinset] using h

lemma walkGraph_le {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : walkGraph p ≤ G :=
  p.toSubgraph.spanningCoe_le

lemma walkGraph_edgeCount {G : SimpleGraph V} {x y : V} {p : G.Walk x y} (hp : p.IsTrail) :
    edgeCount (walkGraph p) = p.length := by
  classical
  rw [edgeCount, edgeSet_walkGraph]
  rw [← Walk.coe_edges_toFinset]
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

lemma walkGraph_good_of_cycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} (h : p.IsCycle) :
    GoodPiece (walkGraph p) := by
  have hs (e : Sym2 V) (he : e ∈ p.edges) : e ∈ (walkGraph p).edgeSet := by
    rw [edgeSet_walkGraph]
    exact he
  exact Or.inr ⟨v, p.transfer _ hs, h.transfer hs,
    (Walk.edgeSet_transfer _ _).trans (edgeSet_walkGraph p).symm⟩

end Erdos184
