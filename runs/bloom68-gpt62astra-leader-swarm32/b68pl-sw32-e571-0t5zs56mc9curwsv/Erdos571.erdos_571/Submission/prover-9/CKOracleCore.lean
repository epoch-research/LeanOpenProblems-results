import Submission.CKHeavyCore
import Submission.CKOracle

/-! Extract the high-minimum-degree core supplied by a rich path oracle. -/

namespace Erdos571.CK

open scoped Classical

/-- Each rich endpoint has many distinct penultimate neighbors in the exact walk layer of `a`.
After pruning, the retained endpoints and their neighbors form a core of minimum degree `D`
disjoint from the previously placed anchor and vertices `F`. -/
theorem exists_oracle_core {V : Type*} [Fintype V] (G : SimpleGraph V) (a : V) (Y F : Finset V)
    (j D B M : ℕ) (hj : 2 ≤ j) (hY : Y.Nonempty)
    (hW : (layer G a (j-1)).card ≤ B * Y.card) (hM : (B+1) * (D+F.card) + 1 ≤ M)
    (hor : ∀ y ∈ Y, Oracle G j a y M) :
    ∃ Y' ⊆ Y, ∃ W' ⊆ layer G a (j-1), Y'.Nonempty ∧ W'.Nonempty ∧
      Disjoint Y' F ∧ Disjoint W' F ∧ (∀ y ∈ Y', D ≤ (W'.filter (G.Adj y)).card) ∧
      (∀ w ∈ W', D ≤ (Y'.filter (G.Adj w)).card) :=
  exists_minimum_core G _ _ _ D B hY hW fun y hy => hM.trans (Oracle.penultimate_bound hj (hor y hy))

end Erdos571.CK
