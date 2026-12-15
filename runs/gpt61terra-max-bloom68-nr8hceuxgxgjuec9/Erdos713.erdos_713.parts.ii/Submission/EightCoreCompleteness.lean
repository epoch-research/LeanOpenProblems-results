import Submission.EightCoreSix

/-!
# Distinct exceptional types and an order-eight corollary

The six named candidates are pairwise nonisomorphic. For a graph with at
most eight vertices, the core classification specializes directly to the
graph itself: an exceptional eight-vertex core must be the entire vertex set.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCore

/-- The six candidates as an indexed family, in the order `C8`, `JoinC6`,
    `Cube`, `F12`, `F11`, `K44`. -/
def sixPatternIndex : Fin 6 → Fin 10 := ![0, 2, 3, 4, 5, 8]

abbrev sixIndexed (i : Fin 6) : SimpleGraph (Fin 4 ⊕ Fin 4) :=
  matrixGraph (patternRows (sixPatternIndex i))

def sixIndexedEdges : Fin 6 → ℕ := ![8, 13, 12, 12, 11, 16]

/-- The two named parts each have four vertices. -/
theorem left_card_four : left.ncard = 4 := by
  have h := Set.ncard_range_of_injective
    (f := (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 4)) Sum.inl_injective
  simpa [left] using h

open scoped Classical in
theorem right_card_four : leftᶜ.ncard = 4 := by
  have h : Fintype.card (leftᶜ : Set (Fin 4 ⊕ Fin 4)) = 4 := by
    simpa using (Fintype.card_congr rightEquiv).symm
  simpa only [Set.fintypeCard_eq_ncard] using h

/-- Each candidate has the displayed balanced bipartition. -/
theorem sixIndexed_bipartition (i : Fin 6) :
    (sixIndexed i).IsBipartiteWith left leftᶜ :=
  matrixGraph_bipartition (patternRows (sixPatternIndex i))

/-- Each of the six candidates has minimum degree at least two. -/
theorem sixIndexed_min_degree (i : Fin 6) (v : Fin 4 ⊕ Fin 4) :
    2 ≤ (sixIndexed i).degree v := by
  cases v with
  | inl j => fin_cases i <;> fin_cases j <;> decide
  | inr j => fin_cases i <;> fin_cases j <;> decide

open scoped Classical in
/-- Each candidate is its own 2-core. -/
theorem sixIndexed_two_core (i : Fin 6) :
    LeafPeeling.IsTwoCore (sixIndexed i) Set.univ := by
  refine ⟨?_, fun T _ => Set.subset_univ T⟩
  intro v
  have hmin : 2 ≤ classicalDegree (sixIndexed i) v.val := by
    simpa only [degree_eq_classicalDegree] using sixIndexed_min_degree i v.val
  have he : classicalDegree (sixIndexed i) v.val =
      classicalDegree ((sixIndexed i).induce Set.univ) v := by
    simpa only [degree_eq_classicalDegree, SimpleGraph.induceUnivIso_apply] using
      (SimpleGraph.induceUnivIso (sixIndexed i)).degree_eq v
  rw [he] at hmin
  simpa only [degree_eq_classicalDegree] using hmin

/-- `JoinC6` is `K₄,₄` with the three edges `(i,i)`, `i ≠ 0`,
    removed. -/
theorem JoinC6_adj_cross (i j : Fin 4) :
    JoinC6.Adj (.inl i) (.inr j) ↔ i = 0 ∨ j = 0 ∨ i ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

/-- The labeled candidates have the certified edge counts. -/
theorem sixIndexed_edge_counts (i : Fin 6) :
    (sixIndexed i).edgeFinset.card = sixIndexedEdges i := by
  fin_cases i <;> decide

/-- The cube is cubic. -/
theorem Cube_degree_three (v : Fin 4 ⊕ Fin 4) : Cube.degree v = 3 := by
  cases v with
  | inl i => fin_cases i <;> decide
  | inr i => fin_cases i <;> decide

/-- The other twelve-edge candidate has a degree-four vertex. -/
theorem F12_degree_four : F12.degree (Sum.inr 0) = 4 := by decide

/-- The two twelve-edge candidates are distinct isomorphism types. -/
theorem Cube_not_iso_F12 : ¬ Nonempty (Cube ≃g F12) := by
  rintro ⟨e⟩
  have he := e.degree_eq (e.symm (Sum.inr 0))
  have he' : classicalDegree F12 (Sum.inr 0) = classicalDegree Cube (e.symm (Sum.inr 0)) := by
    simpa only [degree_eq_classicalDegree, e.apply_symm_apply] using he
  have h3 : classicalDegree Cube (e.symm (Sum.inr 0)) = 3 := by
    simpa only [degree_eq_classicalDegree] using Cube_degree_three (e.symm (Sum.inr 0))
  have h4 : classicalDegree F12 (Sum.inr 0) = 4 := by
    simpa only [degree_eq_classicalDegree] using F12_degree_four
  omega

/-- The six candidates are pairwise nonisomorphic. Five distinct edge counts
    separate all but the cube/F12 pair, separated above by degrees. -/
theorem sixIndexed_pairwise_noniso (i j : Fin 6) (hij : i ≠ j) :
    ¬ Nonempty (sixIndexed i ≃g sixIndexed j) := by
  rintro ⟨e⟩
  have hedges := e.card_edgeFinset_eq
  rw [sixIndexed_edge_counts, sixIndexed_edge_counts] at hedges
  fin_cases i <;> fin_cases j <;> simp_all [sixIndexedEdges] <;>
    first
    | exact Cube_not_iso_F12 ⟨e⟩
    | exact Cube_not_iso_F12 ⟨e.symm⟩

/-- Transport the six-candidate property across an arbitrary isomorphism. -/
theorem SixException.of_iso {V W : Type*} {A : SimpleGraph V} {B : SimpleGraph W}
    (h : SixException A) (e : A ≃g B) : SixException B := by
  rcases h with h | h | h
  · obtain ⟨f⟩ := h
    exact Or.inl ⟨f.trans e⟩
  · rcases h with h | h | h | h
    · obtain ⟨f⟩ := h
      exact Or.inr (Or.inl (Or.inl ⟨f.trans e⟩))
    · obtain ⟨f⟩ := h
      exact Or.inr (Or.inl (Or.inr (Or.inl ⟨f.trans e⟩)))
    · obtain ⟨f⟩ := h
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨f.trans e⟩))))
    · obtain ⟨f⟩ := h
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨f.trans e⟩))))
  · obtain ⟨f⟩ := h
    exact Or.inr (Or.inr ⟨f.trans e⟩)

open scoped Classical in
/-- A direct finite-order corollary: for an at-most-eight-vertex bipartite
    graph, a positive sharp power is one of four rational values unless the
    graph itself has eight vertices and is one of the six candidates. -/
theorem order_le_eight_power_classification_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 1 ∨ a = 4/3 ∨ a = 3/2 ∨ a = 5/3 ∨
      (Fintype.card V = 8 ∧ SixException G) := by
  obtain ⟨S, hS, _⟩ := LeafPeeling.exists_unique_two_core G
  have hle : S.ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card S
  rcases core_le_eight_power_classification_six G hbip S hS (hle.trans hcard) hc heq with
    h | h | h | h | ⟨h8, hSix⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hv8 : Fintype.card V = 8 := by omega
    have hSuniv : S = Set.univ := (Set.eq_univ_iff_ncard S).mpr (by
      simpa only [Nat.card_eq_fintype_card, hv8] using h8)
    subst S
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hv8, hSix.of_iso (SimpleGraph.induceUnivIso G)⟩)))

open scoped Classical in
/-- In particular, every at-most-eight-vertex non-exceptional graph has a
    rational sharp exponent. -/
theorem order_le_eight_rationality_of_not_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 8)
    (hnot : ¬ SixException G) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : ∃ r : ℚ, a = r := by
  rcases order_le_eight_power_classification_six G hbip hcard hc heq with
    h | h | h | h | h
  · exact ⟨1, by norm_num [h]⟩
  · exact ⟨4/3, by norm_num [h]⟩
  · exact ⟨3/2, by norm_num [h]⟩
  · exact ⟨5/3, by norm_num [h]⟩
  · exact (hnot h.2).elim

#print axioms left_card_four
#print axioms right_card_four
#print axioms sixIndexed_bipartition
#print axioms sixIndexed_min_degree
#print axioms sixIndexed_two_core
#print axioms JoinC6_adj_cross
#print axioms sixIndexed_edge_counts
#print axioms Cube_not_iso_F12
#print axioms sixIndexed_pairwise_noniso
#print axioms SixException.of_iso
#print axioms order_le_eight_power_classification_six
#print axioms order_le_eight_rationality_of_not_six
end Erdos713EightCore
