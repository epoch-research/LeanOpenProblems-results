import Submission.RankTwo.AugmentBound
import Submission.RankTwo.BipartiteLower

/-!
# Rank-two sunflowers and all-k bounds

For a 2-uniform family with at least two edges, the sunflowers are exactly
matchings or stars.  We apply the graph bound proved in `AugmentBound` and
translate it to the literal infimum defining `Erdos20.f`, then combine it
with the complete-bipartite lower example.
-/

namespace Erdos20RankTwoAll

open Finset Set Erdos20FiniteLemma

/-- At rank two, every sunflower with at least two petals is a matching or
    a star; conversely, every matching or star is a sunflower. -/
theorem fin_sunflower_iff_matching_or_star {α : Type} [DecidableEq α]
    (S : Finset (Finset α)) (hS : ∀ A ∈ S, A.card = 2) (hsize : 2 ≤ S.card) :
    FinSunflower S ↔ DisjointPacking S ∨ ∃ x, ∀ A ∈ S, x ∈ A := by
  constructor
  · rintro ⟨K, hK⟩
    by_cases hempty : K = ∅
    · left
      intro A hA B hB hAB
      apply Finset.disjoint_iff_inter_eq_empty.mpr
      rw [hK A hA B hB hAB, hempty]
    · right
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      refine ⟨x, ?_⟩
      intro A hA
      obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne (s := S) (by omega) A
      have hxI : x ∈ A ∩ B := by rw [hK A hA B hB hBA.symm]; exact hx
      exact (Finset.mem_inter.mp hxI).1
  · rintro (hmatch | ⟨x, hx⟩)
    · refine ⟨∅, ?_⟩
      intro A hA B hB hAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hmatch hA hB hAB)
    · exact star_fin_sunflower S S x hS (Finset.Subset.refl S) hx

/-- A sunflower-free rank-two family has maximum degree at most `k-1`. -/
theorem sunflower_free_degree_le {α : Type} [DecidableEq α]
    (k : ℕ) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = 2)
    (hfree : ¬ ∃ S ⊆ F, S.card = k ∧ FinSunflower S) :
    ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ k - 1 := by
  intro x
  by_contra h
  have hl : k ≤ (F.filter (fun A => x ∈ A)).card := by omega
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hl
  have hSF : S ⊆ F := hS.trans (Finset.filter_subset _ _)
  have hx : ∀ A ∈ S, x ∈ A := fun A hA => (Finset.mem_filter.mp (hS hA)).2
  exact hfree ⟨S, hSF, hScard, star_fin_sunflower F S x hF hSF hx⟩

/-- A sunflower-free rank-two family has matching number at most `k-1`. -/
theorem sunflower_free_matching_le {α : Type} [DecidableEq α]
    (k : ℕ) (F : Finset (Finset α))
    (hfree : ¬ ∃ S ⊆ F, S.card = k ∧ FinSunflower S) :
    ∀ P ⊆ F, DisjointPacking P → P.card ≤ k - 1 := by
  intro P hPF hPdisj
  by_contra h
  have hl : k ≤ P.card := by omega
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hl
  apply hfree
  refine ⟨S, hS.trans hPF, hScard, ∅, ?_⟩
  intro A hA B hB hAB
  exact Finset.disjoint_iff_inter_eq_empty.mp (hPdisj (hS hA) (hS hB) hAB)

/-- The strengthened rank-two sunflower-free edge bound. -/
theorem sunflower_free_card_le_augmented {α : Type} [DecidableEq α]
    (k : ℕ) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, A.card = 2)
    (hfree : ¬ ∃ S ⊆ F, S.card = k ∧ FinSunflower S) :
    2 * F.card ≤ (k - 1) * (2 * (k - 1) + max 2 (k - 2)) := by
  have hdeg := sunflower_free_degree_le k F hF hfree
  have hmatch := sunflower_free_matching_le k F hfree
  have hb := graph_card_le_maximum_matching F (k - 1) (k - 1) hF hdeg hmatch
  have heq : (k - 1) - 1 = k - 2 := by omega
  simpa only [heq] using hb

/-- This is a valid threshold for the original `Set.ncard` predicate. -/
theorem threshold_two_augmented (k : ℕ) :
    Erdos20Analysis.Threshold 2 k
      (((k - 1) * (2 * (k - 1) + max 2 (k - 2))) / 2 + 1) := by
  apply (Erdos20Analysis.finite_threshold_iff (by decide) (by omega)).mpr
  apply finite_threshold_of_finsets
  intro α inst F hF hlarge
  by_contra hfree
  have hle := sunflower_free_card_le_augmented k F hF hfree
  have hdiv : F.card ≤ ((k - 1) * (2 * (k - 1) + max 2 (k - 2))) / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    omega
  omega

/-- A literal all-k upper bound, derived from `sInf`, not from either
    unfinished declaration in the specification. -/
theorem f_two_le_augmented (k : ℕ) :
    Erdos20.f 2 k ≤ ((k - 1) * (2 * (k - 1) + max 2 (k - 2))) / 2 + 1 := by
  rw [Erdos20Analysis.f_def]
  exact Nat.sInf_le (threshold_two_augmented k)

/-- For `k ≥ 4`, the bound has the simpler form
    `⌊(k-1)(3(k-1)-1)/2⌋ + 1`. -/
theorem f_two_le_three_halves (k : ℕ) (hk : 4 ≤ k) :
    Erdos20.f 2 k ≤ ((k - 1) * (3 * (k - 1) - 1)) / 2 + 1 := by
  have hb := f_two_le_augmented k
  have hm : max 2 (k - 2) = k - 2 := max_eq_right (by omega)
  have heq : 2 * (k - 1) + (k - 2) = 3 * (k - 1) - 1 := by omega
  simpa only [hm, heq] using hb

/-- The new bound strictly improves the elementary maximal-matching bound
    for every `k ≥ 4`. -/
theorem augmented_strictly_improves_maximal (k : ℕ) (hk : 4 ≤ k) :
    ((k - 1) * (3 * (k - 1) - 1)) / 2 + 1 <
      (k - 1) * (2 * (k - 2) + 1) + 1 := by
  let d := k - 1
  have hd : 3 ≤ d := by dsimp [d]; omega
  have he : k - 2 + 1 = d := by dsimp [d]; omega
  have hs : (3 * d - 1) + 1 = 3 * d := by omega
  have hsq : d < d * d := by nlinarith
  have hnum : d * (3 * d - 1) < (d * (2 * (k - 2) + 1)) * 2 := by nlinarith
  have hdiv : d * (3 * d - 1) / 2 < d * (2 * (k - 2) + 1) :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr hnum
  change d * (3 * d - 1) / 2 + 1 < d * (2 * (k - 2) + 1) + 1
  omega

/-- Explicit two-sided bounds: the lower witness is `K_(k-1,k-1)`. -/
theorem f_two_bipartite_and_three_halves (k : ℕ) (hk : 4 ≤ k) :
    (k - 1)^2 + 1 ≤ Erdos20.f 2 k ∧
      Erdos20.f 2 k ≤ ((k - 1) * (3 * (k - 1) - 1)) / 2 + 1 :=
  ⟨f_two_ge_bipartite k (by omega), f_two_le_three_halves k hk⟩

/-- The maximum-matching upper bound specializes to the sharp upper bound
    already known at three petals. -/
theorem f_two_three_le_seven : Erdos20.f 2 3 ≤ 7 := by
  have hb := f_two_le_augmented 3
  norm_num at hb ⊢
  exact hb

end Erdos20RankTwoAll
