import Submission.NonFano.Plane
import Submission.NonFano.GadgetForward
import Submission.NonFano.AffinePeakAnalysis
import Submission.NonFano.Extremizer

/-! # The ninefold affine-plane peaks for the forbidden graph -/

namespace NonFano
open SimpleGraph Filter Topology

open scoped Classical in
/-- Degree in a complete independent-fiber clone. -/
lemma degree_clone {V : Type*} [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (k : ℕ) (v : V × Fin k) : (clone Q k).degree v = k * Q.degree v.1 := by
  classical
  let e : (clone Q k).neighborSet v ≃ (Q.neighborSet v.1 × Fin k) :=
    { toFun := fun w => (⟨w.val.1, w.prop⟩, w.val.2)
      invFun := fun w => ⟨(w.1.val, w.2), w.1.prop⟩
      left_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨a,h⟩,b⟩; rfl }
  simpa only [Fintype.card_prod, Fintype.card_fin, card_neighborSet_eq_degree, Nat.mul_comm k]
    using Fintype.card_congr e

namespace Gadget

lemma graph_isBipartite : graph.IsBipartite := by
  let color : Vertex → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  refine ⟨Coloring.mk color ?_⟩
  rintro (x|x) (y|y) h <;> first | contradiction | simp [color]

open scoped Classical in
private lemma two_edges_of_wedge {V : Type*} [Fintype V] {G : SimpleGraph V} {x a b : V}
    (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b) : 2 ≤ G.edgeFinset.card := by
  classical
  have hn := Finset.one_lt_card.mpr ⟨a, (G.mem_neighborFinset _ _).mpr ha,
                                      b, (G.mem_neighborFinset _ _).mpr hb, hab⟩
  exact (G.card_neighborFinset_eq_degree _ ▸ hn).trans_le (G.degree_le_card_edgeFinset _)

open scoped Classical in
lemma two_le_card_edges : 2 ≤ graph.edgeFinset.card := by
  let d : Demand := .alias 0 0 0 0
  let i : Fin d.size := ⟨0, by decide⟩
  exact two_edges_of_wedge (adj_parent d.start) (adj_start d i) (by simp [center, priv])

/-- At order `9 * (2^j)^2`, nine copies of each plane vertex provide average
degree at least `9*(2^j−1)` with no gadget copy. -/
theorem nine_clone_peaks : AffinePeakAnalysis.AffinePeakLower (fun n => extremalNumber n graph) := by
  classical
  intro j hj
  obtain ⟨Q, hd, hc, hf⟩ := exists_planeGraph j hj
  have thin {x y a b} (hxy : x ≠ y) (hxa : Q.Adj x a) (hya : Q.Adj y a)
      (hxb : Q.Adj x b) (hyb : Q.Adj y b) : a = b :=
    congrArg Subtype.val ((Fintype.card_le_one_iff.mp (hc x y hxy))
      (⟨a, hxa, hya⟩ : Q.commonNeighbors x y) ⟨b, hxb, hyb⟩)
  have hfree : graph.Free (clone Q 9) := fun h => hf (pattern_contained_of_clone Q thin h)
  have hcard := card_edgeFinset_le_extremalNumber hfree
  have hsum := (clone Q 9).sum_degrees_eq_twice_card_edges
  have hdeg (v : Fin ((2^j)^2) × Fin 9) : 9 * (2^j - 1) ≤ (clone Q 9).degree v := by
    rw [degree_clone Q 9 v]
    exact Nat.mul_le_mul_left 9 (hd v.1)
  have hh := (Finset.sum_le_sum (s := Finset.univ) (fun v _ => hdeg v)).trans_eq hsum
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, AffinePeakAnalysis.affinePeakOrder, Nat.mul_comm ((2^j)^2) 9]
    using hh.trans (Nat.mul_le_mul_left 2 hcard)

open scoped Classical in
/-- Exact negation in the question, conditional only on the quantitative upper
bound and the separate geometric exclusion of saturation along the valleys. -/
theorem refute_of_upper_and_valley
    (hu : AffinePeakAnalysis.NormalizedUpper (fun n => extremalNumber n graph))
    (hv : ¬ Tendsto (fun j : ℕ => FinalAnalysis.powerRatio (fun n => extremalNumber n graph)
        (3 / 2) (18 * 4 ^ j)) atTop (𝓝 (3 / 2))) :
     ¬∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
       ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
         Asymptotics.IsEquivalent atTop
           (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ)^α) :=
  no_universal_of_counterexample graph graph_isBipartite two_le_card_edges
    (AffinePeakAnalysis.no_equiv_of_affine_peak_lower nine_clone_peaks hu hv)

end Gadget
end NonFano
