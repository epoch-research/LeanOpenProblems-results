import FormalConjecturesUtil
import Submission.PrimeAnchor
import Submission.FourAPSquare

/-! Elementary reductions for the finite-set formulation of Erdős problem 672. -/

namespace Erdos672Tools

open scoped BigOperators

/-- The extended-cardinal AP predicate has the expected finite membership description. -/
theorem ap_iff_card_mem (s : Finset ℕ) (k n d : ℕ) :
    Set.IsAPOfLengthWith (s : Set ℕ) (k : ℕ∞) n d ↔
      s.card = k ∧ ∀ x : ℕ, x ∈ s ↔ ∃ i : ℕ, i < k ∧ n + i * d = x := by
  simp [Set.IsAPOfLengthWith, Set.ext_iff]

theorem step_injective (n d : ℕ) (hd : 0 < d) :
    Function.Injective (fun i : ℕ => n + i * d) := by
  intro i j h
  exact mul_right_cancel₀ (Nat.ne_of_gt hd) (Nat.add_left_cancel h)

/-- A positive-step numerical progression satisfies the set predicate. -/
theorem image_isAP (k n d : ℕ) (hd : 0 < d) :
    Set.IsAPOfLengthWith
      (((Finset.range k).image (fun i : ℕ => n + i * d) : Finset ℕ) : Set ℕ)
      (k : ℕ∞) n d := by
  rw [ap_iff_card_mem]
  constructor
  · rw [Finset.card_image_of_injective _ (step_injective n d hd), Finset.card_range]
  · intro x
    simp

theorem ap_eq_image {s : Finset ℕ} {k n d : ℕ}
    (h : Set.IsAPOfLengthWith (s : Set ℕ) (k : ℕ∞) n d) :
    s = (Finset.range k).image (fun i : ℕ => n + i * d) := by
  ext x
  rw [(ap_iff_card_mem s k n d).mp h |>.2]
  simp

/-- Positive steps make the finset product equal to the indexed AP product. -/
theorem ap_prod_eq_range {s : Finset ℕ} {k n d : ℕ} (hd : 0 < d)
    (h : Set.IsAPOfLengthWith (s : Set ℕ) (k : ℕ∞) n d) :
    (∏ i ∈ s, i) = ∏ i ∈ Finset.range k, (n + i * d) := by
  rw [ap_eq_image h, Finset.prod_image]
  exact fun i _ j _ hij => step_injective n d hd hij

/-- The four-term case for a square product, in precisely the set-based interface. -/
theorem four_ap_finset_product_ne_square {s : Finset ℕ} {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (hap : Set.IsAPOfLengthWith (s : Set ℕ) (4 : ℕ∞) n d) :
    (∏ i ∈ s, i) ≠ q ^ 2 := by
  rw [ap_prod_eq_range hd hap]
  simpa [Finset.prod_range_succ] using
    FourAPSquare.four_ap_product_ne_square n d q hn hd

end Erdos672Tools
