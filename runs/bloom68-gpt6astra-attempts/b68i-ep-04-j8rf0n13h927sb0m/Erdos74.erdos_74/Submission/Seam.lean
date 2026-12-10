import Submission.Basic

/-! Moving the seam of a cycle away from finitely many specified labels. -/
namespace Erdos74Proof
open SimpleGraph

/-- Translation of the labels preserves cycle adjacency, for every cycle size. -/
theorem cycleGraph_adj_add_iff {q : ℕ} (a b s : Fin q) :
    (cycleGraph q).Adj (a + s) (b + s) ↔ (cycleGraph q).Adj a b := by
  cases q with
  | zero => exact a.elim0
  | succ q => simp only [cycleGraph_adj', add_sub_add_right_eq_sub]

/-- Adjacent cycle labels either differ by one as natural numbers, or form the
seam edge between `0` and `q - 1`. No parity assumption is needed. -/
theorem cycleGraph_adj_val_cases {q : ℕ} {a b : Fin q}
    (hab : (cycleGraph q).Adj a b) :
    a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val = q - 1) ∨ (b.val = 0 ∧ a.val = q - 1) := by
  rw [cycleGraph_adj'] at hab
  have ha := a.isLt
  have hb := b.isLt
  rcases hab with hab | hab
  · by_cases h : b ≤ a
    · rw [Fin.sub_val_of_le h] at hab
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)] at hab
      omega
  · by_cases h : a ≤ b
    · rw [Fin.sub_val_of_le h] at hab
      omega
    · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)] at hab
      omega

/-- If the total number of forbidden shifts is smaller than the cycle size,
one translation avoids all the forbidden labels at the selected vertices. -/
theorem exists_fin_shift_avoiding {V : Type*} {q : ℕ}
    (W : Finset V) (c : V → Fin q) (B : Finset (Fin q))
    (hcard : W.card * B.card < q) :
    ∃ s : Fin q, ∀ w ∈ W, c w + s ∉ B := by
  classical
  cases q with
  | zero => omega
  | succ q =>
    let bad : V → Finset (Fin (q + 1)) := fun w => B.image (fun x => x - c w)
    have hbad : (W.biUnion bad).card ≤ W.card * B.card := by
      apply Finset.card_biUnion_le_card_mul
      intro w _
      exact Finset.card_image_le
    have hlt : (W.biUnion bad).card < (Finset.univ : Finset (Fin (q + 1))).card := by
      simpa using hbad.trans_lt hcard
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨s, ?_⟩
    intro w hw hb
    apply hs
    apply Finset.mem_biUnion.mpr
    refine ⟨w, hw, ?_⟩
    exact Finset.mem_image.mpr ⟨c w + s, hb, by simp⟩

/-- A common translation places all specified labels at distance at least `d`
from either end of the natural-number interval representing the cycle. -/
theorem exists_cycleGraph_shift_avoiding_seam {V : Type*} {q d : ℕ}
    (W : Finset V) (c : V → Fin q) (hcard : 2 * W.card * d < q) :
    ∃ s : Fin q, ∀ w ∈ W,
      d ≤ (c w + s).val ∧ (c w + s).val ≤ q - 1 - d := by
  classical
  let lower : Finset (Fin q) := Finset.univ.filter (fun x => x.val < d)
  let B : Finset (Fin q) := lower ∪ lower.image Fin.rev
  have hlower : lower.card ≤ d := by
    dsimp only [lower]
    rw [Fin.card_filter_val_lt]
    exact min_le_right _ _
  have hB : B.card ≤ 2 * d := by
    calc
      B.card ≤ lower.card + (lower.image Fin.rev).card := Finset.card_union_le _ _
      _ ≤ lower.card + lower.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ d + d := Nat.add_le_add hlower hlower
      _ = 2 * d := by omega
  have hsmall : W.card * B.card < q := by
    calc
      W.card * B.card ≤ W.card * (2 * d) := Nat.mul_le_mul_left _ hB
      _ = 2 * W.card * d := by ring
      _ < q := hcard
  obtain ⟨s, hs⟩ := exists_fin_shift_avoiding W c B hsmall
  refine ⟨s, ?_⟩
  intro w hw
  have hlo : ¬ (c w + s).val < d := by
    intro h
    apply hs w hw
    exact Finset.mem_union_left _ (by simpa only [lower, Finset.mem_filter,
      Finset.mem_univ, true_and] using h)
  have hhi : ¬ (Fin.rev (c w + s)).val < d := by
    intro h
    apply hs w hw
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨Fin.rev (c w + s), by simpa only [lower,
      Finset.mem_filter, Finset.mem_univ, true_and] using h, Fin.rev_rev _⟩
  rw [Fin.val_rev] at hhi
  have hval := (c w + s).isLt
  omega

/-- Move the seam away from a prescribed finite vertex set without losing any
cycle adjacency. This in particular applies to odd `q ≥ 3` and `d ≥ 2`. -/
theorem exists_remote_cycleGraph_seam {V : Type*} {q d : ℕ}
    (W : Finset V) (c : V → Fin q) (hcard : 2 * W.card * d < q) :
    ∃ c' : V → Fin q,
      (∀ u v, (cycleGraph q).Adj (c u) (c v) →
        (cycleGraph q).Adj (c' u) (c' v)) ∧
      (∀ w ∈ W, d ≤ (c' w).val ∧ (c' w).val ≤ q - 1 - d) := by
  obtain ⟨s, hs⟩ := exists_cycleGraph_shift_avoiding_seam W c hcard
  refine ⟨fun v => c v + s, ?_, hs⟩
  intro u v huv
  exact (cycleGraph_adj_add_iff (c u) (c v) s).mpr huv

end Erdos74Proof
