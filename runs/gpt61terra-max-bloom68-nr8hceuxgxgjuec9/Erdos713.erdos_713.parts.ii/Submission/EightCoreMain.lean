import Submission.EightCoreExamples

/-!
# Erdős 713: the eight-vertex core reduction

A bipartite graph of minimum degree two with a 4+4 bipartition either has
proved `Theta(n^(3/2))` or `Theta(n^(5/3))` extremal growth, or it is one of
nine explicitly defined graphs. Leaf peeling transfers a sharp superlinear
power, including its coefficient, from any graph to its two-core. Thus an
irrational witness with an eight-vertex core must have one of those nine
cores; every other witness has a core of at least nine vertices.

This is a partial result. In particular this file asserts neither the
original universal rationality statement nor the existence of a witness.
It does not import `Submission.Spec`.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCore

/-- The explicitly tabulated exceptional cores, up to graph isomorphism.
The two sides may be swapped. The names `C8`, `Cube`, and `K44` are justified
by `C8_iso_cycle`, `Cube_adj_cross`, and `K44_eq_complete`. -/
def NineException {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (C8 ≃g G) ∨ Nonempty (Theta333 ≃g G) ∨ Nonempty (JoinC6 ≃g G) ∨
  Nonempty (Cube ≃g G) ∨ Nonempty (F12 ≃g G) ∨ Nonempty (F11 ≃g G) ∨
  Nonempty (JoinP6 ≃g G) ∨ Nonempty (CubeMinus ≃g G) ∨ Nonempty (K44 ≃g G)

open scoped Classical in
/-- Every 4+4 minimum-degree-two graph is either in a settled extremal family
or belongs to the stated list of nine isomorphism types. -/
theorem balanced_growth_or_nine {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hbip : G.IsBipartiteWith s sᶜ) (hs : s.ncard = 4) (ht : sᶜ.ncard = 4)
    (hmin : ∀ v, 2 ≤ G.degree v) : Settled G ∨ NineException G := by
  rcases balanced_growth_or_pattern G s hbip hs ht hmin with h | h
  · exact Or.inl h
  · exact Or.inr (ten_patterns_reduce_to_nine G h)

open scoped Classical in
/-- This includes arbitrary finite graphs with any number of peeled leaves
and isolates.  If the core has order at most eight, a positive sharp power
is one of four rational values, unless the core has order exactly eight and
is one of nine explicit graphs. No exponent interval is assumed. -/
theorem core_le_eight_power_classification {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 1 ∨ a = 4/3 ∨ a = 3/2 ∨ a = 5/3 ∨
      (S.ncard = 8 ∧ NineException (G.induce S)) := by
  classical
  have hcoreBip : (G.induce S).IsBipartite :=
    SimpleGraph.Colorable.of_hom (SimpleGraph.Embedding.induce (G := G) S).toHom hbip
  obtain ⟨s, t, hsides⟩ := hcoreBip.exists_isBipartiteWith
  have hsplit := Erdos713SmallSide.bipartiteWith_compl hsides
  have hsum : s.ncard + sᶜ.ncard = S.ncard := by
    simpa only [Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard] using
      (Set.ncard_add_ncard_compl s)
  by_cases hsmall : s.ncard ≤ 3 ∨ sᶜ.ncard ≤ 3
  · rcases Erdos713ThreeSideMain.small_side_core_power_exponent_classification
      G S hS hsplit hsmall hc heq with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · have hs : s.ncard = 4 := by omega
    have ht : sᶜ.ncard = 4 := by omega
    have hS8 : S.ncard = 8 := by omega
    rcases balanced_growth_or_nine (G.induce S) s hsplit hs ht hS.1 with hsettled | hexception
    · by_cases ha1 : a = 1
      · exact Or.inl ha1
      · have ha : 1 < a := lt_of_le_of_ne
          (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq) (Ne.symm ha1)
        have hcore : IsEquivalent atTop
            (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ))
            (fun n : ℕ => c * (n : ℝ) ^ a) :=
          (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
        rcases settled_power_exponent (G.induce S) hsettled hc hcore with ha | ha
        · exact Or.inr (Or.inr (Or.inl ha))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hS8, hexception⟩)))

open scoped Classical in
/-- An irrational sharp-power witness with at most eight vertices in its
2-core has exactly eight, and that core is one of the nine named graphs. -/
theorem irrational_core_le_eight_is_exception {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    S.ncard = 8 ∧ NineException (G.induce S) := by
  rcases core_le_eight_power_classification G hbip S hS hcard hc heq with
    h | h | h | h | h
  · exact (hirr ⟨1, by norm_num [h]⟩).elim
  · exact (hirr ⟨4/3, by norm_num [h]⟩).elim
  · exact (hirr ⟨3/2, by norm_num [h]⟩).elim
  · exact (hirr ⟨5/3, by norm_num [h]⟩).elim
  · exact h

open scoped Classical in
/-- Clean universal witness reduction: if the independent restatement of the
original question fails, there is a genuine witness with the same original
hypotheses and a unique 2-core. Its every bipartition has both sides of size
at least four; either the core has at least nine vertices or it is exactly
one of the nine explicit order-eight candidates. -/
theorem not_rationalityStatement_implies_eight_core_reduction
    (h : ¬ Erdos713Research.RationalityStatement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin q)) (a c : ℝ),
      8 ≤ q ∧ G.IsBipartite ∧ 2 ≤ G.edgeFinset.card ∧
      a ∈ Set.Ico 1 2 ∧ 0 < c ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) ∧ Irrational a ∧
      ∃! S : Set (Fin q), LeafPeeling.IsTwoCore G S ∧ (G.induce S).IsBipartite ∧
        8 ≤ S.ncard ∧ (∀ s t : Set S, (G.induce S).IsBipartiteWith s t →
          4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
        (9 ≤ S.ncard ∨ (S.ncard = 8 ∧ NineException (G.induce S))) := by
  obtain ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr, S, hS, hunique⟩ :=
    Erdos713ThreeSideMain.not_rationalityStatement_implies_large_sides_witness h
  refine ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr, S, ?_, ?_⟩
  · refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, ?_⟩
    by_cases h9 : 9 ≤ S.ncard
    · exact Or.inl h9
    · exact Or.inr (irrational_core_le_eight_is_exception G hbip S hS.1 (by omega) hc heq hirr)
  · intro T hT
    exact hunique T ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩

#print axioms balanced_growth_or_nine
#print axioms core_le_eight_power_classification
#print axioms irrational_core_le_eight_is_exception
#print axioms not_rationalityStatement_implies_eight_core_reduction
end Erdos713EightCore
