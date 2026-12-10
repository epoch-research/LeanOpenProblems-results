import Submission.BookCount12
import Submission.WedgeBridge20

/-! # Weighted reciprocal degree bound for the actual book-free host

Connects the per-edge `BookCount.Good` exceptional count to the weighted
`WedgeBridge.capBudget` counting inequality. All constants are explicit. -/
namespace Erdos713.BookCount

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Orienting a common-neighbour test by the incident centre or by the two
endpoints gives the same set. -/
theorem wedge_cn_eq (G : SimpleGraph V) (x z : V) :
    WedgeBridge.cn (nbr G) x z = cn G x z := by
  ext y
  simp only [WedgeBridge.cn, mem_filter, mem_univ, true_and, mem_nbr, mem_cn,
    @SimpleGraph.adj_comm _ G y x, @SimpleGraph.adj_comm _ G y z]

/-- Real indicator-sum of all bad wedges equals the natural number of
exceptional neighbours summed over oriented graph edges. -/
theorem wcount_bad_eq (G : SimpleGraph V) (T : ℕ) :
    WedgeBridge.wcount (nbr G) (fun y x z => ¬Good G T x y z) =
      ((esum G (fun x y => #(bad G T x y)) : ℕ) : ℝ) := by
  rw [←esum_comm G (fun x y => #(bad G T x y))]
  simp only [WedgeBridge.wcount, WedgeBridge.wsum, esum, bad, card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr! 7

/-- The exact cap-budget inequality in the natural `BookCount.esum` form. -/
theorem reciprocal_le_bad (G : SimpleGraph V) (T : ℕ) :
    esum G (fun x y => (G.degree x : ℝ) / (1 + (#(wing G T x y) : ℝ))) ≤
      (Fintype.card V : ℝ)^2 + ((esum G (fun x y => #(bad G T x y)) : ℕ) : ℝ) := by
  rw [← wcount_bad_eq]
  convert WedgeBridge.capBudget_le (nbr G) (fun x y => 1+#(wing G T x y))
      (fun y x z => ¬Good G T x y z) (fun y x z hxy hyz h => ?_) using 1
  · simp only [WedgeBridge.capBudget, esum, card_nbr, Nat.cast_add, Nat.cast_one]
  · rw [wedge_cn_eq]; exact (not_not.mp h).codeg_le (mem_nbr.mp hxy).symm (mem_nbr.mp hyz)

/-- Explicit finite reciprocal bound; this is the first input to the three
Cauchy estimates for the sharp ordinary book bound and its stability. -/
theorem reciprocal_bound {G : SimpleGraph V} {r T : ℕ} (hf : BookFree G r) (hT : 3*r+5 ≤ T) :
    esum G (fun x y => (G.degree x : ℝ) / (1 + (#(wing G T x y) : ℝ))) ≤
      (Fintype.card V : ℝ)^2 + (1+(r:ℝ)+4*r*T)*(arcCount G : ℝ) := by
  have h := total_bad_le hf hT
  exact (reciprocal_le_bad G T).trans (by gcongr; exact_mod_cast h)

end Erdos713.BookCount
