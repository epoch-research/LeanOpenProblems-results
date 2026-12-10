import Submission.Lower.FiniteField.PowerFree
import Submission.Lower.Random.Selection
import Submission.Rooted.Interop

/-!
# Actual dense finite-field graphs excluding rooted powers

For every admissible balanced rooted bipartite graph, this module constructs
ordinary finite simple graphs on `2*(2^k)^b` vertices, with at least
`(2^k)^(2b-a)/2` edges. One threshold works for all sufficiently large `k` and
all sufficiently large rooted powers. The equal-density endpoint is included.
-/

noncomputable section

namespace Submission.Lower.FiniteField

open Erdos571.Rooted MvPolynomial SimpleGraph
open Submission.Lower.Generic Submission.Lower.Random

open Classical in
/-- Field-independent graph construction, with an explicit finite field-size
threshold after choosing the proved exceptional polynomial. -/
theorem exists_dense_power_free (F : Graph) (color : F.Bicoloring)
    (hbal : F.Balanced) (hadm : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ ∃ q₀ : ℕ,
      ∀ (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K], q₀ ≤ Fintype.card K →
        ∃ coeff : Coeff F → K,
          (∀ s : ℕ, t ≤ s → (F.power s).toSimpleGraph.Free (graph F coeff)) ∧
          (Fintype.card K : ℝ) ^ (2 * F.b - F.a) / 2 ≤
            ((graph F coeff).edgeFinset.card : ℝ) := by
  classical
  obtain ⟨t, ht, h, hne, hfree⟩ := exists_power_free_certificate F color hbal hadm
  refine ⟨t, ht, max (2 * h.totalDegree) 16, ?_⟩
  intro K _ _ _ hq
  have ha := F.a_pos hadm.nonroots_nonempty
  have hab := F.nonroots_le_edges hadm.connected hadm.roots_nonempty
  obtain ⟨coeff, hc, he⟩ := exists_dense_coeff F (by omega) hab h hne
    ((le_max_left _ _).trans hq) ((le_max_right _ _).trans hq)
  exact ⟨coeff, hfree K coeff hc, he⟩

open Classical in
/-- Characteristic-two graphs at geometric orders, with actual simple-edge
counts and exclusion of every power above the same threshold. -/
theorem exists_geometric_graphs (F : Graph) (color : F.Bicoloring)
    (hbal : F.Balanced) (hadm : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ G : SimpleGraph (Fin (2 * (2 ^ k) ^ F.b)),
        G.IsBipartite ∧
        (∀ s : ℕ, t ≤ s → (F.power s).toSimpleGraph.Free G) ∧
        ((2 ^ k : ℕ) : ℝ) ^ (2 * F.b - F.a) / 2 ≤ (G.edgeFinset.card : ℝ) := by
  classical
  obtain ⟨t, ht, q₀, h⟩ := exists_dense_power_free F color hbal hadm
  refine ⟨t, ht, max q₀ 1, by omega, ?_⟩
  intro k hk
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite K
  have hkpos : 0 < k := by omega
  have hcard : Fintype.card K = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k (Nat.ne_of_gt hkpos)
  have hq : q₀ ≤ Fintype.card K := by
    rw [hcard]
    exact (show q₀ ≤ k by omega).trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  obtain ⟨coeff, hfree, he⟩ := h K hq
  have hv : Fintype.card (Vertex F (K := K)) = 2 * (2 ^ k) ^ F.b := by
    rw [card_vertex, hcard]
  let e := Fintype.equivFinOfCardEq hv
  let G := (graph F coeff).map e
  have iso : graph F coeff ≃g G := SimpleGraph.Iso.map e _
  refine ⟨G, (graph_bipartite F coeff).map e.toEmbedding, ?_, ?_⟩
  · intro s hs
    exact (free_congr .refl iso).mp (hfree s hs)
  · have hc : Nat.card (graph F coeff).edgeSet = Nat.card G.edgeSet :=
      Nat.card_congr iso.mapEdgeSet
    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at he ⊢
    rw [← hc]
    have hcardN : Nat.card K = 2 ^ k := by simpa using hcard
    simpa only [hcardN] using he

end Submission.Lower.FiniteField
