import Submission.Interfaces

/-! Greedy packing of large groups on a fixed side of the cut. -/
namespace EG184.DC
open Finset

/-- Remove a group whenever the remainder is large enough. The union of the
removed groups is labeled with one label per group, so `n * m ≤ X.card`. -/
theorem greedy {X₀ : Finset ℕ} {N m : ℕ} {R : ℕ → ℕ → Prop} (hm : 0 < m)
    (step : ∀ U ⊆ X₀, N ≤ 24 * U.card →
      ∃ G ⊆ U, m ≤ G.card ∧ ∀ a ∈ G, ∀ b ∈ G, a ≠ b → R a b)
    (U : Finset ℕ) (hU : U ⊆ X₀) :
    ∃ X ⊆ U, 24 * (U \ X).card < N ∧ ∃ (n : ℕ) (g : ℕ → ℕ), n * m ≤ X.card ∧
      (∀ x ∈ X, g x < n) ∧ ∀ a ∈ X, ∀ b ∈ X, a ≠ b → g a = g b → R a b := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases large : N ≤ 24 * U.card
    · obtain ⟨G, hG, hsize, hgood⟩ := step U hU large
      obtain ⟨X, hX, hrem, n, g, hbudget, hlabel, hcommon⟩ := ih (U \ G)
        (sdiff_ssubset hG (card_pos.mp (hm.trans_le hsize))) (sdiff_subset.trans hU)
      have outside {x} (hx : x ∈ X) : x ∉ G := (mem_sdiff.mp (hX hx)).2
      have hdis : Disjoint G X := disjoint_sdiff.mono_right hX
      have hrest : U \ (G ∪ X) = (U \ G) \ X := sdiff_sdiff_left.symm
      -- Give the new group label zero and shift the old labels up by one.
      let f (x : ℕ) := if x ∈ G then 0 else (g x).succ
      refine ⟨G ∪ X, union_subset hG (hX.trans sdiff_subset), hrest ▸ hrem,
        n+1, f, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul, card_union_of_disjoint hdis]; omega
      · intro x hx
        rcases mem_union.mp hx with h | h
        · simp [f, h]
        · simpa [f, outside h] using hlabel x h
      · intro a ha b hb hab heq
        rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
        · exact hgood a ha b hb hab
        · simp [f, ha, outside hb] at heq
        · simp [f, outside ha, hb] at heq
        · exact hcommon a ha b hb hab (by simpa [f, outside ha, outside hb] using heq)
    · exact ⟨∅, empty_subset _, by simpa using lt_of_not_ge large,
        0, fun _ => 0, by simp, by simp, by simp⟩

end EG184.DC
