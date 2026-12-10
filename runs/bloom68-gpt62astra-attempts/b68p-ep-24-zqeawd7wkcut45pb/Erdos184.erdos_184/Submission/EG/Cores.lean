import Submission.EG.CoresInitial
import Submission.EG.CoresStage
import Submission.EG.CoresLedger

/-! # Core extraction, promotion and the stopping ledgers

Public API (all in `EG.Cores`):

* `initial` returns the family of nonsingleton expanding sets. Its vertex
  union is `support C` and its sparse edge set is **exactly** `remainder E C`.
  `Family.partition_edges` gives the multiset partition with the interiors.
* `enlarge` / `enlarge_to` are graph-local. `high_affiliation` chooses one
  witnessing old core per high vertex. `Affiliation.promoted_family`,
  `.card_promoted` and `.support_promoted` describe simultaneous attachment.
* `threshold_stop` works for any `Schedule`. `stop104` uses `K=100`, `P=104`;
  `initial_stop104` includes extraction. `Stopped.growth` and `.power_growth`
  account for the stage index. `scale_rpow` connects `scale` to real exponents.
* At the stop use `Stopped.contacts`, `.shell_bound` and `.retired_order`.
  `allocation_val` gives the exact edge partition after any lift using `U`;
  `Affiliation.cleanup_family` uses the *same* affiliations on that residual
  graph and only assumes expansion of the remaining individual supplies.
-/

namespace EG.Cores

/-- All shell edges are covered by the *original*-scale sparse budget. -/
theorem Stopped.shell_bound {S E C₀ g d M j C} (st : Stopped S E C₀ g d M j C)
    {m : ℝ} (h₀ : ((remainder E C₀).card : ℝ) ≤ m) :
    ((shell E S (support C) (high S E C (d j))).card : ℝ) ≤ m :=
  (show ((shell E S (support C) (high S E C (d j))).card : ℝ) ≤ (remainder E C₀).card by
    exact_mod_cast Finset.card_le_card (shell_subset_remainder st.contains)).trans h₀

/-- Cleanup is confined to at most `(1+M) * |A|` vertices. -/
theorem Stopped.retired_order {S E C₀ g d M j C} (st : Stopped S E C₀ g d M j C) :
    ((support C ∪ high S E C (d j)).card : ℝ) ≤ (1+M) * (support C).card := by
  calc
    _ ≤ ((support C).card : ℝ) + (high S E C (d j)).card := by exact_mod_cast Finset.card_union_le ..
    _ ≤ _ := by linarith only [st.test]

/-- End-to-end version with real ambient upper bound `s` (usually `S.card`).
In the small-union branch one can instead just use `initial`. -/
theorem initial_stop104 {S : VSet} {E : Edges} {s r₀ M : ℝ} (hg : On S E)
    (hs : 0 < s) (hS : (S.card : ℝ) ≤ s) (hr : 2 ≤ r₀) (hM : 0 ≤ M) :
    ∃ C₀ : Finset VSet, Family S E (s/r₀) C₀ ∧ (C₀.card : ℝ) ≤ r₀ ∧
      ((remainder E C₀).card : ℝ) ≤ (s/r₀) * S.card * S.card.log2 ∧
      ∃ j C, Stopped S E C₀ (fun k => s / scale r₀ 104 k) (fun k => s / (scale r₀ 104 k)^100) M j C := by
  have hrp : 0 < r₀ := by linarith
  have hpos := div_pos hs hrp
  obtain ⟨C₀, hc, hcount, _, hbound⟩ := initial hg hpos
  refine ⟨C₀, hc, hcount.trans ?_, hbound, stop104 hs hS hM hr hc⟩
  apply (div_le_iff₀ hpos).mpr
  simpa [mul_div_cancel₀ _ hrp.ne', mul_div_assoc', mul_comm r₀ s] using hS

end EG.Cores
