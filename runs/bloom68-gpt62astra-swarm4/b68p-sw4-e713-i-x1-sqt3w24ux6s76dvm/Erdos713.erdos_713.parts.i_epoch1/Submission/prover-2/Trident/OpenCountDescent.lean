import Submission.Trident.OpenCount
import Submission.Trident.ClusterDefs

/-! # Comparison with the raw open-pencil count used in descent

`Descent.openN` already excludes all repeated leaves, but it only tests the
two weights involving the first leaf. The sole difference from the block
count is the weight of the third pair.
-/

namespace Trident.OpenTriple
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

/-- Descent's nested sum is exactly the Cartesian count of raw open triples. -/
theorem openN_eq_card_rawTriplesAt (G : SimpleGraph V) (k : ℕ) (l : V) :
    Descent.openN G k l = (rawTriplesAt G k l).card := by
  classical
  unfold Descent.openN rawTriplesAt
  dsimp only
  rw [card_filter]
  simp only [sum_product, RawOpen]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  congr 1

open Classical in
/-- Exact partition into blocks and raw triples with incorrect third weight. -/
theorem openN_eq_blocks_add [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (l : V) :
    Descent.openN G k l = ((blocks G k).filter (fun e => e.1 = l)).card +
      ((rawTriplesAt G k l).filter (fun t => w G t.2.1 t.2.2 ≠ k)).card := by
  rw [openN_eq_card_rawTriplesAt, count_at_center]
  exact (card_filter_add_card_filter_not ..).symm

open Classical in
/-- The local bad-pair count includes the diagonal, whereas `badPairs` does not. -/
theorem badN_eq_degree_add (G : SimpleGraph V) [adj : DecidableRel G.Adj] (k : ℕ) (l : V) :
    Descent.badN G k l = G.degree l + (pairTrace G (badPairs G k) l).card := by
  have ha : adj = (fun a b => Classical.propDecidable (G.Adj a b)) := Subsingleton.elim _ _
  subst adj
  have split (a b : V) : (if a = b ∨ w G a b ≠ k then 1 else 0 : ℕ) =
      (if a = b then 1 else 0) + (if a ≠ b ∧ w G a b ≠ k then 1 else 0) := by
    by_cases h : a = b <;> simp [h]
  simp only [Descent.badN, pairTrace, badPairs, card_filter, sum_product, mem_filter,
    mem_univ, true_and, split, sum_add_distrib]
  simp
  rw [filter_eq_self.mpr (fun b hb => (G.mem_neighborFinset l b).mp hb)]
  rfl

open Classical in
/-- Local comparison against the bad-pair budget used by descent. -/
theorem openN_le_blocks_add_badN [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (l : V) :
    Descent.openN G k l ≤ ((blocks G k).filter (fun e => e.1 = l)).card +
      G.degree l * Descent.badN G k l := by
  rw [openN_eq_card_rawTriplesAt, badN_eq_degree_add]
  exact (raw_count_le_at_center G k l).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _)

open Classical in
/-- Sharp global charge: the `D` possible first leaves multiply the weight
of the ordered bad third pairs. There is no diagonal error. -/
theorem sum_openN_le_blocks_add_badWeight (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) :
    (∑ l : V, Descent.openN G k l) ≤ (blocks G k).card + D * ∑ p ∈ badPairs G k, w G p.1 p.2 := by
  simpa only [openN_eq_card_rawTriplesAt] using sum_raw_count_le G k D hD

open Classical in
/-- The total number of blocks is at most the total raw open count. -/
theorem card_blocks_le_sum_openN (G : SimpleGraph V) (k : ℕ) :
    (blocks G k).card ≤ ∑ l : V, Descent.openN G k l := by
  rw [card_eq_sum_card_fiberwise (s := blocks G k) (t := univ) (f := Prod.fst) (fun _ _ => mem_univ _)]
  exact sum_le_sum fun l _ => (openN_eq_blocks_add G k l) ▸ Nat.le_add_right _ _

open Classical in
/-- Express the weighted global bound using just descent's existing budgets. -/
theorem sum_openN_le_blocks_add_sum_badN (G : SimpleGraph V) [DecidableRel G.Adj] (k D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) :
    (∑ l : V, Descent.openN G k l) ≤ (blocks G k).card + D * ∑ l : V, Descent.badN G k l := by
  apply (sum_openN_le_blocks_add_badWeight G k D hD).trans
  rw [← sum_card_pairTrace, mul_sum, mul_sum]
  apply Nat.add_le_add_left
  exact sum_le_sum fun l _ => Nat.mul_le_mul_left D (by rw [badN_eq_degree_add]; omega)

end Trident.OpenTriple
