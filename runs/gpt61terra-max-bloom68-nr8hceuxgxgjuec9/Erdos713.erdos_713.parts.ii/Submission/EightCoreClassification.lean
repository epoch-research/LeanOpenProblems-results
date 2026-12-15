import Submission.EightCoreGraph

/-!
# Structural and extremal classification of balanced eight-vertex cores

For every 4+4 graph of minimum degree at least two, either its extremal number
has one of two proved rational orders, or the graph is isomorphic to one of
nine explicitly specified patterns. No leading coefficient is assumed.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCore

/-- Degree does not depend on the chosen finite enumeration of the neighbor set. -/
theorem degree_independent {V : Type*} (G : SimpleGraph V) (v : V)
    (i₁ i₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := by
  calc
    @SimpleGraph.degree V G v i₁ = @Fintype.card (G.neighborSet v) i₁ :=
      (@SimpleGraph.card_neighborSet_eq_degree V G v i₁).symm
    _ = Nat.card (G.neighborSet v) := (@Nat.card_eq_fintype_card _ i₁).symm
    _ = @Fintype.card (G.neighborSet v) i₂ := @Nat.card_eq_fintype_card _ i₂
    _ = @SimpleGraph.degree V G v i₂ := @SimpleGraph.card_neighborSet_eq_degree V G v i₂

/-- The degree as elaborated in the exceptional-degree library. -/
noncomputable def classicalDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  exact G.degree v

theorem degree_eq_classicalDegree {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    [i : Fintype (G.neighborSet v)] : G.degree v = classicalDegree G v := by
  unfold classicalDegree
  exact degree_independent G v _ _

/-- All the rationally settled alternatives have a two-sided extremal bound,
not merely a conditional restriction on a sharp power law. -/
def Settled {V : Type*} (G : SimpleGraph V) : Prop :=
  IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) ∨
    IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ))

open scoped Classical in
/-- The combinatorial finite certificate, interpreted as real graph
containment and graph isomorphism. -/
theorem sorted_matrix_growth_or_pattern (q : Quad) (hsort : sorted q)
    (hmin : ∀ v, 2 ≤ (matrixGraph q).degree v) :
    Settled (matrixGraph q) ∨ ∃ k : Fin 10,
      Nonempty (matrixGraph (patternRows k) ≃g matrixGraph q) := by
  classical
  have hfinite : classification q := by
    rcases q with ⟨a,b,c,d⟩
    exact sorted_minTwo_classification a b c d hsort (minTwo_of_graph _ hmin)
  rcases hfinite with ⟨hc4, hhigh | hhigh⟩ | ⟨hK, hhigh⟩ | hkey
  · apply Or.inl
    left
    have hbip : (matrixGraph q).IsBipartiteWith leftᶜ ((leftᶜ)ᶜ) := by
      simpa only [compl_compl] using (matrixGraph_bipartition q).symm
    have hh : Nat.card {v : ((leftᶜ)ᶜ : Set (Fin 4 ⊕ Fin 4)) //
        2 < (matrixGraph q).degree v.val} ≤ 2 := by
      rw [card_highRows]
      exact hhigh
    exact Erdos713Exceptional.exceptional_two_C4_isTheta (matrixGraph q) leftᶜ ((leftᶜ)ᶜ)
      hbip (by simpa only [degree_eq_classicalDegree] using hh) (contains_C4_of_test q hc4)
  · apply Or.inl
    left
    have hh : Nat.card {v : (leftᶜ : Set (Fin 4 ⊕ Fin 4)) //
        2 < (matrixGraph q).degree v.val} ≤ 2 := by
      rw [card_highCols]
      exact hhigh
    exact Erdos713Exceptional.exceptional_two_C4_isTheta (matrixGraph q) left leftᶜ
      (matrixGraph_bipartition q) (by simpa only [degree_eq_classicalDegree] using hh)
      (contains_C4_of_test q hc4)
  · apply Or.inl
    right
    have hh : Nat.card {v : (leftᶜ : Set (Fin 4 ⊕ Fin 4)) //
        3 < (matrixGraph q).degree v.val} ≤ 3 := by
      rw [card_highCols]
      exact hhigh
    exact Erdos713Exceptional.exceptional_three_K33_isTheta (matrixGraph q) left leftᶜ
      (matrixGraph_bipartition q) (by simpa only [degree_eq_classicalDegree] using hh)
      (contains_K33_of_test q hK)
  · exact Or.inr (key_iso_pattern q hkey)

open scoped Classical in
/-- Sorting the rows is an isomorphism, so the conclusion applies to all
4-by-4 matrices, not just sorted matrices. -/
theorem matrix_growth_or_pattern (q : Quad)
    (hmin : ∀ v, 2 ≤ (matrixGraph q).degree v) :
    Settled (matrixGraph q) ∨ ∃ k : Fin 10,
      Nonempty (matrixGraph (patternRows k) ≃g matrixGraph q) := by
  obtain ⟨p, hp⟩ := sortRows_permutation q
  let e : matrixGraph (sortRows q) ≃g matrixGraph q :=
    isoOfRowPermutation q (sortRows q) p hp
  have hmin' : ∀ v, 2 ≤ (matrixGraph (sortRows q)).degree v := by
    intro v
    rw [← e.degree_eq v]
    exact hmin (e v)
  rcases sorted_matrix_growth_or_pattern (sortRows q) (sortRows_sorted q) hmin' with h | h
  · apply Or.inl
    rcases h with h | h
    · left
      simpa only [← SimpleGraph.extremalNumber_congr_right e] using h
    · right
      simpa only [← SimpleGraph.extremalNumber_congr_right e] using h
  · obtain ⟨k, ⟨f⟩⟩ := h
    exact Or.inr ⟨k, ⟨f.trans e⟩⟩

/-- Arbitrary Boolean adjacency matrix, encoded into four rows. -/
def encodeQuad (B : Fin 4 → Fin 4 → Bool) : Quad :=
  ⟨encodeRow (B 0), encodeRow (B 1), encodeRow (B 2), encodeRow (B 3)⟩

@[simp] theorem bit_rows_encodeQuad (B : Fin 4 → Fin 4 → Bool) (i j : Fin 4) :
    bit (rows (encodeQuad B) i) j = B i j := by
  fin_cases i <;> simp [encodeQuad, rows]

/-- An arbitrary graph with a covering 4+4 bipartition is isomorphic to one
of the Boolean matrix graphs. -/
theorem exists_matrix_iso {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hbip : G.IsBipartiteWith s sᶜ)
    (hs : s.ncard = 4) (ht : sᶜ.ncard = 4) :
    ∃ q : Quad, Nonempty (matrixGraph q ≃g G) := by
  classical
  have hs' : Fintype.card s = 4 := by simpa only [Set.fintypeCard_eq_ncard] using hs
  have ht' : Fintype.card (sᶜ : Set V) = 4 := by
    simpa only [Set.fintypeCard_eq_ncard] using ht
  let eL : Fin 4 ≃ s := (Fintype.equivFinOfCardEq hs').symm
  let eR : Fin 4 ≃ (sᶜ : Set V) := (Fintype.equivFinOfCardEq ht').symm
  let e : Fin 4 ⊕ Fin 4 ≃ V := (eL.sumCongr eR).trans (Equiv.Set.sumCompl s)
  have heL (i : Fin 4) : e (.inl i) ∈ s := (eL i).property
  have heR (j : Fin 4) : e (.inr j) ∈ sᶜ := (eR j).property
  have hll (i j : Fin 4) : ¬ G.Adj (e (.inl i)) (e (.inl j)) := by
    intro hh
    rcases hbip.mem_of_adj hh with ⟨_, hr⟩ | ⟨hr, _⟩
    · exact hr (heL j)
    · exact hr (heL i)
  have hrr (i j : Fin 4) : ¬ G.Adj (e (.inr i)) (e (.inr j)) := by
    intro hh
    rcases hbip.mem_of_adj hh with ⟨hl, _⟩ | ⟨_, hl⟩
    · exact heR i hl
    · exact heR j hl
  let B : Fin 4 → Fin 4 → Bool := fun i j => decide (G.Adj (e (.inl i)) (e (.inr j)))
  let q : Quad := encodeQuad B
  refine ⟨q, ⟨⟨e, ?_⟩⟩⟩
  intro x y
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [matrixGraph, hll]
    | inr j => simp [matrixGraph, q, B]
  | inr j =>
    cases y with
    | inl i => simpa [matrixGraph, q, B] using (G.adj_comm (e (.inr j)) (e (.inl i)))
    | inr i => simp [matrixGraph, hrr]


open scoped Classical in
/-- The classification holds for an arbitrary finite vertex type, not only
for labeled matrices. Isomorphism and the growth statements are exact. -/
theorem balanced_growth_or_pattern {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hbip : G.IsBipartiteWith s sᶜ) (hs : s.ncard = 4) (ht : sᶜ.ncard = 4)
    (hmin : ∀ v, 2 ≤ G.degree v) :
    Settled G ∨ ∃ k : Fin 10, Nonempty (matrixGraph (patternRows k) ≃g G) := by
  classical
  obtain ⟨q, ⟨e⟩⟩ := exists_matrix_iso G s hbip hs ht
  have hmin' : ∀ v, 2 ≤ (matrixGraph q).degree v := by
    intro v
    rw [← e.degree_eq v]
    exact hmin (e v)
  rcases matrix_growth_or_pattern q hmin' with h | h
  · rcases h with h | h
    · exact Or.inl (Or.inl (by simpa only [← SimpleGraph.extremalNumber_congr_right e] using h))
    · exact Or.inl (Or.inr (by simpa only [← SimpleGraph.extremalNumber_congr_right e] using h))
  · obtain ⟨k, ⟨f⟩⟩ := h
    exact Or.inr ⟨k, ⟨f.trans e⟩⟩

/-- If a sequence has a positive sharp exponent and is Theta of a power, the
exponents are equal. -/
theorem exponent_eq_of_theta {V : Type*} (G : SimpleGraph V) {a b c : ℝ}
    (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a))
    (htheta : IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)^b)) : a = b := by
  have hupper := Erdos713Exceptional.equivalent_exponent_le_of_isBigO G hc heq htheta.1
  have hlower : b ≤ a := by
    by_contra hn
    have hba : a < b := lt_of_not_ge hn
    have hsmall : IsLittleO atTop (fun n : ℕ => (n : ℝ)^a)
        (fun n : ℕ => (n : ℝ)^b) := Erdos713C4Upper.natCast_rpow_isLittleO_of_lt hba
    have hbig : IsBigO atTop (fun n : ℕ => (n : ℝ)^b) (fun n : ℕ => (n : ℝ)^a) :=
      (htheta.2.trans heq.isBigO).trans (isBigO_const_mul_self c (fun n : ℕ => (n : ℝ)^a) atTop)
    have hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ)^a ≠ 0 := by
      apply Eventually.frequently
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact ne_of_gt (Real.rpow_pos_of_pos hn' _)
    exact hsmall.not_isBigO hfreq hbig
  exact le_antisymm hupper hlower

/-- Thus every settled case has exponent 3/2 or 5/3, when a positive sharp
power exists. -/
theorem settled_power_exponent {V : Type*} (G : SimpleGraph V) (h : Settled G)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : a = 3/2 ∨ a = 5/3 := by
  rcases h with h | h
  · exact Or.inl (exponent_eq_of_theta G hc heq h)
  · exact Or.inr (exponent_eq_of_theta G hc heq h)

#print axioms sorted_matrix_growth_or_pattern
#print axioms matrix_growth_or_pattern
#print axioms exists_matrix_iso
#print axioms balanced_growth_or_pattern
#print axioms settled_power_exponent
end Erdos713EightCore
