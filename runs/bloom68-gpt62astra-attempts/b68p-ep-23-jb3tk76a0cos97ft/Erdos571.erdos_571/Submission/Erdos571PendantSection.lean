import Mathlib

/-! The common-section inequality in Erdos571PendantPacking.md (the tail type
can itself be a product of any finite number of neighbourhoods). No graph
upper bound or probabilistic regularity assumption is made. -/

open Finset
namespace Erdos571Pendant

variable {α β : Type*} [DecidableEq α]

/-- The selected centre set `X` is arbitrary subject to its minimum section
size. A single `t`-subset has at least `s / (2 * choose |X| t)` common tails.
The integral hypotheses deliberately do not require comparable section sizes. -/
theorem common_section (X : Finset α) (W : Finset β) (R : α → β → Prop)
    [∀ x w, Decidable (R x w)] (t s : ℕ) (hne : X.Nonempty) (ht : t ≤ X.card)
    (hrow : ∀ x ∈ X, s ≤ (W.bipartiteAbove R x).card)
    (hscale : 2 * (W.card * t) ≤ X.card * s) :
    ∃ U ∈ X.powersetCard t,
      s ≤ 2 * X.card.choose t * (W.filter fun w => U ⊆ X.bipartiteBelow R w).card := by
  classical
  let f := fun w => (X.bipartiteBelow R w).card
  let H := W.filter fun w => t ≤ f w
  have hf (w : β) : f w ≤ X.card := card_le_card (filter_subset ..)
  have tot : X.card * s ≤ ∑ w ∈ W, f w := by
    simpa only [smul_eq_mul, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R, f] using
      X.card_nsmul_le_sum (fun x => (W.bipartiteAbove R x).card) s hrow
  have up : X.card * s ≤ W.card*t + H.card*X.card := calc
    _ ≤ ∑ w ∈ W, f w := tot
    _ ≤ ∑ w ∈ W, (t + if t ≤ f w then X.card else 0) := by
      apply sum_le_sum; intro w _
      split_ifs with h <;> have := hf w <;> omega
    _ = _ := by simp [sum_add_distrib, ← sum_filter, H]
  have hh : s ≤ 2*H.card := by
    apply Nat.le_of_mul_le_mul_left (c := X.card)
    · rw [show X.card*(2*H.card) = 2*(H.card*X.card) by ring]; omega
    · exact card_pos.mpr hne
  let J : β → Finset α → Prop := fun w U => U ⊆ X.bipartiteBelow R w
  let P := X.powersetCard t
  obtain ⟨U, hU, hmax⟩ := P.exists_max_image (fun T => (W.bipartiteBelow J T).card)
    (powersetCard_nonempty.mpr ht)
  have hmeet (w : β) (hw : w ∈ H) : 1 ≤ (P.bipartiteAbove J w).card := by
    obtain ⟨D,hDX,hD⟩ := exists_subset_card_eq (mem_filter.mp hw).2
    apply card_pos.mpr
    refine ⟨D, (mem_bipartiteAbove J).mpr ⟨mem_powersetCard.mpr ⟨?_,hD⟩,hDX⟩⟩
    exact hDX.trans (filter_subset ..)
  have hbound (T : Finset α) (hT : T ∈ P) :
      (H.bipartiteBelow J T).card ≤ (W.bipartiteBelow J U).card := by
    apply le_trans _ (hmax T hT); apply card_le_card
    intro w hw
    obtain ⟨hw,hj⟩ := (mem_bipartiteBelow J).mp hw
    exact (mem_bipartiteBelow J).mpr ⟨(mem_filter.mp hw).1,hj⟩
  have count := card_mul_le_card_mul J hmeet hbound
  simp only [P,card_powersetCard,mul_one] at count
  refine ⟨U,hU,hh.trans ?_⟩
  simpa only [Nat.mul_assoc, bipartiteBelow, J] using Nat.mul_le_mul_left 2 count

end Erdos571Pendant
