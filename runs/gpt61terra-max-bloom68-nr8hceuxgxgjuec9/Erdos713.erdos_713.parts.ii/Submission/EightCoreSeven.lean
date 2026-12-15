import Submission.EightCoreMain
import Submission.EightCoreJoinGrowth

/-!
# Seven remaining balanced core patterns

The rooted-link theorem settles `JoinP6` and `CubeMinus` with full
`Θ(n^(3/2))` growth. This strengthens the eight-core classification and the
universal counterexample reduction to seven explicit possibilities. Nothing
here asserts that these seven patterns actually admit an irrational sharp
exponent, or that the unrestricted rationality statement has been proved.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCore

/-- The seven patterns not yet settled by this development. Isomorphisms may
    exchange the two sides. -/
def SevenException {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (C8 ≃g G) ∨ Nonempty (Theta333 ≃g G) ∨ Nonempty (JoinC6 ≃g G) ∨
  Nonempty (Cube ≃g G) ∨ Nonempty (F12 ≃g G) ∨ Nonempty (F11 ≃g G) ∨
  Nonempty (K44 ≃g G)

/-- `Settled` is invariant under a graph isomorphism. -/
theorem settled_of_iso {V W : Type*} {A : SimpleGraph V} {B : SimpleGraph W}
    (e : A ≃g B) (h : Settled A) : Settled B := by
  rcases h with h | h
  · exact Or.inl (by simpa only [← SimpleGraph.extremalNumber_congr_right e] using h)
  · exact Or.inr (by simpa only [← SimpleGraph.extremalNumber_congr_right e] using h)

/-- Two of the original nine patterns have now been settled. -/
theorem nine_growth_or_seven {V : Type*} (G : SimpleGraph V) (h : NineException G) :
    Settled G ∨ SevenException G := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · obtain ⟨e⟩ := h
    exact Or.inl (settled_of_iso e (Or.inl Erdos713EightCoreJoin.JoinP6_isTheta))
  · obtain ⟨e⟩ := h
    exact Or.inl (settled_of_iso e (Or.inl Erdos713EightCoreJoin.CubeMinus_isTheta))
  · exact Or.inr (by right; right; right; right; right; right; exact h)

open scoped Classical in
/-- Every minimum-degree-two 4+4 graph has a proved two-sided power bound,
    or is isomorphic to one of seven named patterns. -/
theorem balanced_growth_or_seven {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hbip : G.IsBipartiteWith s sᶜ) (hs : s.ncard = 4) (ht : sᶜ.ncard = 4)
    (hmin : ∀ v, 2 ≤ G.degree v) : Settled G ∨ SevenException G := by
  rcases balanced_growth_or_nine G s hbip hs ht hmin with h | h
  · exact Or.inl h
  · exact nine_growth_or_seven G h

open scoped Classical in
/-- For any bipartite forbidden graph with core order at most eight, a
    positive sharp exponent is one of four rational values unless its core
    has order eight and is one of the seven listed isomorphism types. The
    graph may also have arbitrarily many peeled leaves and isolates. -/
theorem core_le_eight_power_classification_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 1 ∨ a = 4/3 ∨ a = 3/2 ∨ a = 5/3 ∨
      (S.ncard = 8 ∧ SevenException (G.induce S)) := by
  rcases core_le_eight_power_classification G hbip S hS hcard hc heq with
    h | h | h | h | ⟨h8, hnine⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases nine_growth_or_seven (G.induce S) hnine with hsettled | hseven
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
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h8, hseven⟩)))

open scoped Classical in
/-- An explicit rationality consequence for all non-exceptional cores of
    order at most eight. -/
theorem core_le_eight_rationality_of_not_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    (hnot : ¬ SevenException (G.induce S)) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : ∃ r : ℚ, a = r := by
  rcases core_le_eight_power_classification_seven G hbip S hS hcard hc heq with
    h | h | h | h | h
  · exact ⟨1, by norm_num [h]⟩
  · exact ⟨4/3, by norm_num [h]⟩
  · exact ⟨3/2, by norm_num [h]⟩
  · exact ⟨5/3, by norm_num [h]⟩
  · exact (hnot h.2).elim

open scoped Classical in
/-- An irrational sharp-power witness with at most eight vertices in its
    2-core has exactly eight, with one of the seven named cores. -/
theorem irrational_core_le_eight_is_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    S.ncard = 8 ∧ SevenException (G.induce S) := by
  rcases core_le_eight_power_classification_seven G hbip S hS hcard hc heq with
    h | h | h | h | h
  · exact (hirr ⟨1, by norm_num [h]⟩).elim
  · exact (hirr ⟨4/3, by norm_num [h]⟩).elim
  · exact (hirr ⟨3/2, by norm_num [h]⟩).elim
  · exact (hirr ⟨5/3, by norm_num [h]⟩).elim
  · exact h

open scoped Classical in
/-- Clean universal witness reduction: failure of the independent original
    rationality statement forces a witness whose unique 2-core has at least
    nine vertices, or is exactly one of the seven explicitly named
    eight-vertex patterns. Every bipartition of that core has both sides
    of size at least four. -/
theorem not_rationalityStatement_implies_seven_core_reduction
    (h : ¬ Erdos713Research.RationalityStatement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin q)) (a c : ℝ),
      8 ≤ q ∧ G.IsBipartite ∧ 2 ≤ G.edgeFinset.card ∧
      a ∈ Set.Ico 1 2 ∧ 0 < c ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) ∧ Irrational a ∧
      ∃! S : Set (Fin q), LeafPeeling.IsTwoCore G S ∧ (G.induce S).IsBipartite ∧
        8 ≤ S.ncard ∧ (∀ s t : Set S, (G.induce S).IsBipartiteWith s t →
          4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
        (9 ≤ S.ncard ∨ (S.ncard = 8 ∧ SevenException (G.induce S))) := by
  obtain ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr, S, hS, hunique⟩ :=
    Erdos713ThreeSideMain.not_rationalityStatement_implies_large_sides_witness h
  refine ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr, S, ?_, ?_⟩
  · refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, ?_⟩
    by_cases h9 : 9 ≤ S.ncard
    · exact Or.inl h9
    · exact Or.inr (irrational_core_le_eight_is_seven G hbip S hS.1 (by omega) hc heq hirr)
  · intro T hT
    exact hunique T ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩

#print axioms nine_growth_or_seven
#print axioms balanced_growth_or_seven
#print axioms core_le_eight_power_classification_seven
#print axioms core_le_eight_rationality_of_not_seven
#print axioms irrational_core_le_eight_is_seven
#print axioms not_rationalityStatement_implies_seven_core_reduction
end Erdos713EightCore
