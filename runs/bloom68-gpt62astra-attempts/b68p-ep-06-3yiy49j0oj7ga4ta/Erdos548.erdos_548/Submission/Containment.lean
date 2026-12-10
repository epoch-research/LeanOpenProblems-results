import Submission.TopCoeff
import Submission.TreeBound

/-! # From tree mass to a copy

Only injective homomorphisms can contribute to the coefficient with exponent one
at every name. Extracting this coefficient from the leaf-removal bound compares
the number of directed edges with the sum of the per-vertex losses.
-/

namespace ES548
open Finset SimpleGraph MvPowerSeries
noncomputable section
variable {W V : Type*} [Fintype W] [Fintype V]

private theorem top_repeated (P : Series V) (x : V) : topCoeff V (P * name x * name x) = 0 := by
  classical
  change coeff (Finsupp.equivFunOnFinite.symm (fun _ : V => 1)) (P * name x * name x) = 0
  simp [name, X_def, coeff_mul_monomial, Finsupp.single_le_iff, Finsupp.tsub_apply]

private theorem top_term_of_not_injective (P : Series V) (B : V → Series V)
    (b : W → ℕ) (f : W → V) (hf : ¬Function.Injective f) :
    topCoeff V (P * term name B b f) = 0 := by
  classical
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hf
  let F := fun i => name (f i) * B (f i) ^ b i
  let s := (univ : Finset W).erase u
  have hv : v ∈ s := mem_erase.mpr ⟨hne.symm, mem_univ v⟩
  change topCoeff V (P * ∏ i, F i) = 0
  rw [← mul_prod_erase univ F (mem_univ u), ← mul_prod_erase s F hv]
  dsimp only [F]
  rw [huv]
  convert top_repeated (P * B (f v) ^ b u * B (f v) ^ b v * ∏ i ∈ s.erase v, F i) (f v) using 1
  ac_rfl

private theorem top_homPoly_zero (T : SimpleGraph W) (G : SimpleGraph V) (P : Series V)
    (B : V → Series V) (b : W → ℕ) (hn : ¬ T.IsContained G) :
    topCoeff V (P * homPoly T G name B b) = 0 := by
  classical
  simp only [homPoly, mul_sum, map_sum]
  exact sum_eq_zero fun f _ => top_term_of_not_injective P B b f (fun h => hn ⟨f.toCopy h⟩)

private theorem top_root : topCoeff V (allWords V * ∑ x : V, name x) =
    Fintype.card V * (Fintype.card V - 1).factorial := by
  simp only [mul_sum, map_sum, top_all_one, sum_const, card_univ, smul_eq_mul]

private theorem top_edge (G : SimpleGraph V) : topCoeff V (allWords V ^ 2 * edgePoly G name) =
    2 * G.edgeSet.ncard * (Fintype.card V - 1).factorial := by
  classical
  simp only [edgePoly, nbr, mul_sum, map_sum]
  have hp (x : V) (y : G.neighborSet x) : topCoeff V (allWords V ^ 2 * (name x * name (y : V))) =
      (Fintype.card V - 1).factorial := top_all_two (show G.Adj x (y : V) from y.property).ne
  simp only [hp, sum_const, card_univ, smul_eq_mul, card_neighborSet_eq_degree]
  rw [← sum_mul, G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  rfl

/-- The strict average-degree form of the tree embedding bound, for nontrivial trees. -/
theorem contained_of_density (T : SimpleGraph W) (G : SimpleGraph V) (hT : T.IsTree)
    (h2 : 2 ≤ Fintype.card W)
    (hd : (Fintype.card W - 2) * Fintype.card V < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  by_contra hn
  have h := tree_bound T G name (skipWords G) (allWords V) (topCoeff V) (skip_identity G) hT h2
  rw [top_edge, top_root, top_homPoly_zero T G _ _ _ hn, zero_add, ← mul_assoc] at h
  exact hd.not_ge (Nat.le_of_mul_le_mul_right h (Nat.factorial_pos _))

end
end ES548
