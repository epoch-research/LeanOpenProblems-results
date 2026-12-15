import Submission.SixVertexClassify
import Submission.SixVertexK33Lower

/-!
# Reduction of the six-vertex problem to `C₆`

The balanced classification leaves only `C₆` and `K₃,₃`; the latter is
settled by the explicit norm-graph lower sequence and the triple-counting
upper bound.  Thus only the six-cycle remains in this reduction.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos713SixVertex

/-- For every bipartite graph on at most six vertices, a positive equivalent
power has a rational exponent unless the graph is isomorphic to `C₆`. -/
theorem six_vertex_rationality_or_C6 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a ∈ Set.range ((↑) : ℚ → ℝ) ∨ Nonempty (cycleGraph 6 ≃g G) := by
  rcases six_vertex_rationality_or_C6_or_K33 G hbip hV hc heq with hr | h6 | hK
  · exact Or.inl hr
  · exact Or.inr h6
  · obtain ⟨e⟩ := hK
    apply Or.inl
    apply Erdos713SixVertexK33Lower.rationality hc
    simpa only [← SimpleGraph.extremalNumber_congr_right e] using heq

/-- Every hypothetical irrational witness on at most six bipartite vertices
is exactly `C₆`, up to isomorphism. -/
theorem irrational_witness_order_six_is_C6 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (hV : Fintype.card V ≤ 6)
    {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    Nonempty (cycleGraph 6 ≃g G) := by
  rcases six_vertex_rationality_or_C6 G hbip hV hc heq with hr | h6
  · exact (hirr hr).elim
  · exact h6

/-- Specialization to the `Fin q` vertex type used by the specification. -/
theorem six_fin_rationality_unless_C6 (q : ℕ) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) (hq : q ≤ 6)
    (h6 : ¬ Nonempty (cycleGraph 6 ≃g G)) {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  rcases six_vertex_rationality_or_C6 G hbip (by simpa using hq) hc heq with hr | hc6
  · exact hr
  · exact (h6 hc6).elim

end Erdos713SixVertex
