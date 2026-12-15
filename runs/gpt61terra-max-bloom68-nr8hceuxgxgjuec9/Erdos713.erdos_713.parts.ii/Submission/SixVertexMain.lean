import Submission.SixVertexReduced
import Submission.SixVertexC6Upper

/-!
# Erdős 713 for bipartite forbidden graphs on at most six vertices

All copies in this development are non-induced.  For a positive equivalent
power, the only possible exponents are `1`, `3/2`, `4/3`, and `5/3`: forests,
`C₄`-containing small-side or proper balanced graphs, `C₆`, and `K₃,₃`,
respectively.  No theorem is imported from `Submission.Spec`.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos713SixVertex

/-- Exact exponent classification for any bipartite forbidden graph with at
most six vertices, conditional on existence of a positive power equivalent. -/
theorem order_six_power_exponent_classification {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    (G.IsAcyclic ∧ a = 1) ∨
      (cycleGraph 4 ⊑ G ∧ a = 3 / 2) ∨
      (Nonempty (cycleGraph 6 ≃g G) ∧ a = 4 / 3) ∨
      (Nonempty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g G) ∧ a = 5 / 3) := by
  classical
  by_cases hforest : G.IsAcyclic
  · exact Or.inl ⟨hforest,
      Erdos713SmallSide.forest_power_exponent_eq_one_fintype G hforest hc heq⟩
  by_cases h4 : cycleGraph 4 ⊑ G
  · rcases bipartite_order_six_structure G hbip hV with ⟨s, hs, hsmall⟩ | hsub | hK
    · rcases Erdos713SmallSide.small_side_power_exponent G hs (Or.inl hsmall) hc heq with
        ⟨hf, ha⟩ | ⟨hc4, ha⟩
      · exact (hforest hf).elim
      · exact Or.inr (Or.inl ⟨hc4, ha⟩)
    · exact Or.inr (Or.inl ⟨h4, cyclic_subgraph_K33Minus_power_exponent G h4 hsub hc heq⟩)
    · have he := K33_iso_of_contained G hbip hV hK
      obtain ⟨e⟩ := he
      have hpow : a = 5 / 3 := by
        apply Erdos713SixVertexK33Lower.power_exponent hc
        simpa only [← SimpleGraph.extremalNumber_congr_right e] using heq
      exact Or.inr (Or.inr (Or.inr ⟨⟨e⟩, hpow⟩))
  · have h6 := contains_C6_of_C4_free_nonforest G hbip hV h4 hforest
    have he := cycle6_iso_of_C4_free G hbip hV h4 h6
    obtain ⟨e⟩ := he
    have hpow : a = 4 / 3 := by
      apply Erdos713SixVertexC6.power_exponent hc
      simpa only [← SimpleGraph.extremalNumber_congr_right e] using heq
    exact Or.inr (Or.inr (Or.inl ⟨⟨e⟩, hpow⟩))

/-- Every bipartite forbidden graph of order at most six satisfies the
Erdős 713 rationality conclusion, without needing explicit edge-count or
exponent-interval assumptions. -/
theorem order_six_rationality {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases order_six_power_exponent_classification G hbip hV hc heq with
    ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨_, ha⟩
  · exact ⟨1, by norm_num [ha]⟩
  · exact ⟨3 / 2, by norm_num [ha]⟩
  · exact ⟨4 / 3, by norm_num [ha]⟩
  · exact ⟨5 / 3, by norm_num [ha]⟩

open scoped Classical in
/-- The precise `Fin q` implication appearing in the problem, restricted to
`q ≤ 6`.  The original nondegeneracy and interval hypotheses are retained
here even though the stronger result above does not need them. -/
theorem erdos_713_le_six (q : ℕ) (hq : q ≤ 6) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) (_hedges : 2 ≤ G.edgeFinset.card)
    (a c : ℝ) (_ha : a ∈ Set.Ico 1 2) (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) :=
  order_six_rationality G hbip (by simpa using hq) hc heq

end Erdos713SixVertex
