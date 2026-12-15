import Mathlib

/-!
Independent checks on `Submission/Spec.lean`.  This file deliberately imports
neither the spec (which contains `sorry`) nor the earlier analysis file.

We verify the empty and singleton boundaries and the star case for every k.
The last section tests a finite degree-condition counterexample from
Havet--Reed--Stein--Wood, J. Graph Theory 94 (2020), 131--158.
-/

open SimpleGraph

namespace Erdos548Independent

/-- The vertex-count hypothesis excludes an empty host. -/
theorem empty_host_excluded (k : ℕ) : ¬ k + 1 ≤ 0 := by omega

/-- Mathlib's `IsTree` requires a nonempty vertex type. -/
theorem empty_graph_not_tree (T : SimpleGraph (Fin 0)) : ¬ T.IsTree := by
  intro ht
  obtain ⟨x⟩ := ht.connected.nonempty
  exact Fin.elim0 x

/-- The (unique) graph on one vertex is a tree. -/
theorem every_singleton_graph_is_tree (T : SimpleGraph (Fin 1)) : T.IsTree := by
  have h : T = starGraph (0 : Fin 1) := Subsingleton.elim _ _
  rw [h]
  exact isTree_starGraph _

/-- For k=0 the conclusion follows from the vertex-count hypothesis alone. -/
theorem k_zero (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin 1)) : T.IsContained G := by
  have h : T = ⊥ := Subsingleton.elim _ _
  rw [h, bot_isContained_iff_card_le]
  simpa using hn

/-- The original k=0 edge bound is impossible on the singleton host. -/
theorem k_zero_n_one_no_host (G : SimpleGraph (Fin 1)) :
    ¬ (((0 : ℚ) - 1) / 2 * 1 + 1 ≤ (G.edgeSet.ncard : ℚ)) := by
  have h : G = ⊥ := Subsingleton.elim _ _
  subst G
  norm_num

/-- The original k=0 edge bound is automatic on all hosts of size ≥ 2. -/
theorem k_zero_bound_of_two_le (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ((0 : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ) := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have heq : (0 : ℚ) ≤ (G.edgeSet.ncard : ℚ) := Nat.cast_nonneg _
  linarith

/-- A vertex of degree at least k gives a non-induced copy of the k-edge star. -/
theorem star_contained_of_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (k : ℕ) (h : k ≤ G.degree v) :
    (starGraph (0 : Fin (k + 1))).IsContained G := by
  classical
  have hc : Fintype.card (Fin k) ≤ Fintype.card (G.neighborSet v) := by
    simpa [G.card_neighborSet_eq_degree] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have ha (i : Fin k) : G.Adj v (e i).val := (e i).property
  have he : Function.Injective (fun i : Fin k => (e i).val) := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  let f : Fin (k + 1) → V := Fin.cons v (fun i => (e i).val)
  have hf : Function.Injective f := by
    intro x y
    refine Fin.cases ?_ (fun i => ?_) x
    · refine Fin.cases ?_ (fun j => ?_) y
      · intro _; rfl
      · intro hxy
        have h' : v = (e j).val := by simpa [f] using hxy
        exact ((ha j).ne h').elim
    · refine Fin.cases ?_ (fun j => ?_) y
      · intro hxy
        have h' : (e i).val = v := by simpa [f] using hxy
        exact ((ha i).ne h'.symm).elim
      · intro hxy
        apply congrArg Fin.succ
        apply he
        simpa [f] using hxy
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro x y hxy
  obtain ⟨hne, hx | hy⟩ := starGraph_adj.mp hxy
  · subst x
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hne.symm
    simpa [f] using ha i
  · subst y
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hne
    simpa [f] using (ha i).symm

/-- Strict Erdős–Sós edge density forces a vertex of degree at least k. -/
theorem strict_edges_force_degree (n k : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ((k : ℚ) - 1) / 2 * n < (G.edgeSet.ncard : ℚ)) :
    ∃ v, k ≤ G.degree v := by
  classical
  cases k with
  | zero =>
      exact ⟨⟨0, by omega⟩, Nat.zero_le _⟩
  | succ k =>
      by_contra h
      push Not at h
      have hmassQ : (k : ℚ) * (n : ℚ) < 2 * (G.edgeSet.ncard : ℚ) := by
        push_cast at hG
        linarith
      have hmass' : k * n < 2 * G.edgeSet.ncard := by exact_mod_cast hmassQ
      have hmass : n * k < 2 * G.edgeSet.ncard := by simpa [Nat.mul_comm] using hmass'
      have hsum := G.sum_degrees_eq_twice_card_edges
      rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at hsum
      have hupper : (∑ v : Fin n, G.degree v) ≤ n * k := by
        calc
          (∑ v : Fin n, G.degree v) ≤ ∑ _v : Fin n, k := by
            apply Finset.sum_le_sum
            intro v _
            exact Nat.lt_succ_iff.mp (h v)
          _ = n * k := by simp
      omega

/-- The conjecture, with its weaker strict edge hypothesis, holds for every star. -/
theorem star_strict_case (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (hG : ((k : ℚ) - 1) / 2 * n < (G.edgeSet.ncard : ℚ)) :
    (starGraph (0 : Fin (k + 1))).IsContained G := by
  classical
  have hn : 1 ≤ n := by omega
  obtain ⟨v, hv⟩ := strict_edges_force_degree n k hn G hG
  exact star_contained_of_degree G v k hv

/-- Relabeling exchanges any two chosen star centers. -/
noncomputable def rename_star {V : Type} (r s : V) : starGraph r ≃g starGraph s := by
  classical
  let e := Equiv.swap r s
  refine { __ := e, map_rel_iff' := ?_ }
  intro x y
  simp only [starGraph_adj]
  have hrs : e r = s := Equiv.swap_apply_left r s
  rw [← hrs, e.injective.ne_iff, e.injective.eq_iff, e.injective.eq_iff]

/-- The k-edge star centered at any label, with the usual strict bound. -/
theorem any_star_strict_case (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (hG : ((k : ℚ) - 1) / 2 * n < (G.edgeSet.ncard : ℚ))
    (r : Fin (k + 1)) : (starGraph r).IsContained G := by
  exact (rename_star r 0).isContained.trans (star_strict_case n k hk G hG)

/-- Hence it holds for stars under the stated +1 bound too. -/
theorem star_formal_case (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (hG : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ)) :
    (starGraph (0 : Fin (k + 1))).IsContained G := by
  apply star_strict_case n k hk G
  linarith

/-- The stated bound for stars of any labeling. -/
theorem any_star_formal_case (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (hG : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (r : Fin (k + 1)) : (starGraph r).IsContained G := by
  apply any_star_strict_case n k hk G _ r
  linarith

/-- Every simple graph on two vertices is a subgraph of the two-vertex star;
thus the k=1 case holds without assuming the target is a tree. -/
theorem k_one (n : ℕ) (hk : 1 + 1 ≤ n) (G : SimpleGraph (Fin n))
    (hG : ((1 : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin 2)) : T.IsContained G := by
  have hle : T ≤ starGraph (0 : Fin 2) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [starGraph_adj]
  exact (star_formal_case n 1 hk G hG).mono_left hle

section EqualityExample

/-- Two disjoint edges on four vertices. -/
def matching4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)

instance matching4_decidable : DecidableRel matching4.Adj := by
  unfold matching4
  infer_instance

set_option maxRecDepth 10000 in
lemma matching4_edge_count : matching4.edgeSet.ncard = 2 := by
  have h : matching4.edgeFinset.card = 2 := by decide
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at h
  exact h

lemma matching4_unique_neighbor :
    ∀ a b c : Fin 4, matching4.Adj a b → matching4.Adj a c → b = c := by
  decide

/-- Equality in the usual strict bound does not suffice, even with n ≥ k+1. -/
theorem equality_edge_counterexample :
    2 + 1 ≤ 4 ∧ (starGraph (0 : Fin 3)).IsTree ∧
    ((2 : ℚ) - 1) / 2 * 4 = (matching4.edgeSet.ncard : ℚ) ∧
    ¬ (starGraph (0 : Fin 3)).IsContained matching4 ∧
    ¬ (((2 : ℚ) - 1) / 2 * 4 + 1 ≤ (matching4.edgeSet.ncard : ℚ)) := by
  have hn : ¬ (starGraph (0 : Fin 3)).IsContained matching4 := by
    rintro ⟨f⟩
    have h01 : matching4.Adj (f 0) (f 1) := f.toHom.map_rel (by decide)
    have h02 : matching4.Adj (f 0) (f 2) := f.toHom.map_rel (by decide)
    have heq : f 1 = f 2 := matching4_unique_neighbor _ _ _ h01 h02
    have : (1 : Fin 3) = 2 := f.injective heq
    contradiction
  rw [matching4_edge_count]
  exact ⟨by decide, isTree_starGraph _, by norm_num, hn, by norm_num⟩

/-- The variant with `≤` instead of the strict bound (and no +1). -/
def NonStrictEdgeStatement : Prop :=
  ∀ (n k : ℕ), k + 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)),
      ((k : ℚ) - 1) / 2 * n ≤ (G.edgeSet.ncard : ℚ) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.IsContained G

/-- The non-strict equality variant is false; the actual source avoids it. -/
theorem nonstrict_edge_statement_disproof : ¬ NonStrictEdgeStatement := by
  intro h
  obtain ⟨hk, ht, heq, hn, _⟩ := equality_edge_counterexample
  exact hn (h 4 2 hk matching4 heq.le (starGraph 0) ht)

end EqualityExample

section PublishedDegreeExample

/-- 0 is the center; 0-1-2, 0-3-4, 0-5-6 are the three legs. -/
def spider7 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun x y =>
    (x = 0 ∧ (y = 1 ∨ y = 3 ∨ y = 5)) ∨
      (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4) ∨ (x = 5 ∧ y = 6)

/-- A universal vertex 0 together with two disjoint triangles on 1--3 and 4--6. -/
def twoTriangles : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun x y =>
    x = 0 ∨ (x ≤ 3 ∧ y ≤ 3) ∨ (3 < x ∧ 3 < y)

instance spider7_decidable : DecidableRel spider7.Adj := by
  unfold spider7
  infer_instance

instance twoTriangles_decidable : DecidableRel twoTriangles.Adj := by
  unfold twoTriangles
  infer_instance

set_option maxRecDepth 10000 in
lemma spider7_edge_count : spider7.edgeSet.ncard = 6 := by
  have h : spider7.edgeFinset.card = 6 := by decide
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at h
  exact h

set_option maxRecDepth 10000 in
lemma twoTriangles_edge_count : twoTriangles.edgeSet.ncard = 12 := by
  have h : twoTriangles.edgeFinset.card = 12 := by decide
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at h
  exact h

/-- The 7-vertex spider has 6 edges and is connected, so it is a tree. -/
theorem spider7_tree : spider7.IsTree := by
  apply (isTree_iff_connected_and_card).2
  constructor
  · apply (connected_iff_exists_forall_reachable spider7).2
    refine ⟨0, ?_⟩
    intro w
    fin_cases w
    · exact Reachable.rfl
    · exact (show spider7.Adj 0 1 by decide).reachable
    · exact (show spider7.Adj 0 1 by decide).reachable.trans
        (show spider7.Adj 1 2 by decide).reachable
    · exact (show spider7.Adj 0 3 by decide).reachable
    · exact (show spider7.Adj 0 3 by decide).reachable.trans
        (show spider7.Adj 3 4 by decide).reachable
    · exact (show spider7.Adj 0 5 by decide).reachable
    · exact (show spider7.Adj 0 5 by decide).reachable.trans
        (show spider7.Adj 5 6 by decide).reachable
  · rw [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, spider7_edge_count,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The graph has minimum degree 3 and maximum degree 6. -/
theorem twoTriangles_degrees :
    (∀ v : Fin 7, 3 ≤ twoTriangles.degree v) ∧
    (∃ v : Fin 7, twoTriangles.degree v = 6) := by
  constructor
  · intro v
    fin_cases v <;> decide
  · exact ⟨0, by decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
/-- An exhaustive, kernel-checked finite search over injective images of the spider. -/
theorem no_spider_layout :
    ¬ ∃ a b : Fin 7, a ≠ b ∧ twoTriangles.Adj a b ∧
      ∃ c, c ≠ a ∧ c ≠ b ∧ twoTriangles.Adj b c ∧
      ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ twoTriangles.Adj a d ∧
      ∃ e, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧ twoTriangles.Adj d e ∧
      ∃ f, f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e ∧ twoTriangles.Adj a f ∧
      ∃ g, g ≠ a ∧ g ≠ b ∧ g ≠ c ∧ g ≠ d ∧ g ≠ e ∧ g ≠ f ∧
        twoTriangles.Adj f g := by
  decide

/-- The abstract non-induced graph-containment relation also fails. -/
theorem spider7_not_contained : ¬ spider7.IsContained twoTriangles := by
  rintro ⟨copy⟩
  have hne (i j : Fin 7) (h : i ≠ j) : copy i ≠ copy j :=
    fun h' => h (copy.injective h')
  apply no_spider_layout
  refine ⟨copy 0, copy 1, ?_, ?_,
    copy 2, ?_, ?_, ?_,
    copy 3, ?_, ?_, ?_, ?_,
    copy 4, ?_, ?_, ?_, ?_, ?_,
    copy 5, ?_, ?_, ?_, ?_, ?_, ?_,
    copy 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact hne _ _ (by decide) | exact copy.toHom.map_rel (by decide)

/-- This published degree-condition example is not an edge-density counterexample. -/
theorem twoTriangles_fails_original_bound :
    ¬ (((6 : ℚ) - 1) / 2 * 7 + 1 ≤ (twoTriangles.edgeSet.ncard : ℚ)) := by
  rw [twoTriangles_edge_count]
  norm_num

/-- An explicit counterexample to the *different* proposed condition
`min degree ≥ k/2` and `max degree ≥ k`; it does not satisfy the source edge bound. -/
theorem degree_strengthening_counterexample :
    spider7.IsTree ∧
    (∀ v : Fin 7, 3 ≤ twoTriangles.degree v) ∧
    (∃ v : Fin 7, twoTriangles.degree v = 6) ∧
    ¬ spider7.IsContained twoTriangles ∧
    twoTriangles.edgeSet.ncard = 12 ∧
    ¬ (((6 : ℚ) - 1) / 2 * 7 + 1 ≤ (twoTriangles.edgeSet.ncard : ℚ)) := by
  exact ⟨spider7_tree, twoTriangles_degrees.1, twoTriangles_degrees.2,
    spider7_not_contained, twoTriangles_edge_count, twoTriangles_fails_original_bound⟩

end PublishedDegreeExample

#print axioms degree_strengthening_counterexample
#print axioms no_spider_layout
#print axioms equality_edge_counterexample
#print axioms nonstrict_edge_statement_disproof
#print axioms empty_host_excluded
#print axioms empty_graph_not_tree
#print axioms every_singleton_graph_is_tree
#print axioms k_one
#print axioms k_zero
#print axioms k_zero_n_one_no_host
#print axioms k_zero_bound_of_two_le
#print axioms star_strict_case
#print axioms any_star_strict_case
#print axioms star_formal_case
#print axioms any_star_formal_case

end Erdos548Independent
