import Submission.EG.SparseSeparator

/-! # Recursively splitting a short-cycle graph

If there are `f` splits, the total order is at most the input order plus `f*q`.
The lower ledger charges `b` per leaf, except possibly at the unsplit root.
-/

namespace EG.Sparse

/-- A subproblem with the original vertex labels. -/
abbrev Part := VSet × Edges

/-- Total order, counting copies of separator vertices in different children. -/
def orderSum (L : List Part) : ℕ := (L.map fun p => p.1.card).sum

/-- Multiset sum: equality to a finset value simultaneously certifies coverage
and lack of edge repetitions anywhere in the list. -/
def edgeSum (L : List Part) : Multiset Edge := (L.map fun p => p.2.val).sum

/-- Each part is supported on its own vertex set inside the original one. -/
def SmallParts (S : VSet) (b : ℕ) (L : List Part) : Prop :=
  ∀ p ∈ L, p.1 ⊆ S ∧ On p.1 p.2 ∧ p.1.card ≤ b

private theorem partition_aux (S : VSet) (E : Edges) {b q : ℕ} (hg : On S E)
    (hc : ShortCycles E q) (hq : 2 ≤ q) (hqb : 8*q ≤ b) :
    ∃ (L : List Part) (f : ℕ), SmallParts S b L ∧ edgeSum L = E.val ∧
      orderSum L ≤ S.card + f*q ∧ f*b + min b (4*S.card) ≤ 4*orderSum L := by
  by_cases hb : S.card ≤ b
  · refine ⟨[(S, E)], 0, ?_, by simp [edgeSum], by simp [orderSum], by simp [orderSum]⟩
    simpa [SmallParts] using And.intro hg hb
  obtain ⟨d⟩ := balanced_split hg hc hq (hqb.trans (by omega))
  obtain ⟨L, f, hL, heL, hordL, hfeeL⟩ := partition_aux d.left d.leftEdges d.leftOn
    (hc.mono d.leftEdgesSub) hq hqb
  obtain ⟨R, g, hR, heR, hordR, hfeeR⟩ := partition_aux d.right d.rightEdges d.rightOn
    (hc.mono d.rightEdgesSub) hq hqb
  refine ⟨L ++ R, f+g+1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hl | hr
    · obtain ⟨h, h'⟩ := hL p hl
      exact ⟨h.trans d.leftSub, h'⟩
    · obtain ⟨h, h'⟩ := hR p hr
      exact ⟨h.trans d.rightSub, h'⟩
  · simpa only [edgeSum, List.map_append, List.sum_append] using (heL ▸ heR ▸ d.edges_add :
      edgeSum L + edgeSum R = E.val)
  · have hsum : orderSum (L ++ R) = orderSum L + orderSum R := by simp [orderSum]
    rw [hsum, Nat.add_mul, Nat.add_mul, one_mul]
    have h := d.total_le
    omega
  · have hsum : orderSum (L ++ R) = orderSum L + orderSum R := by simp [orderSum]
    have hbl : b ≤ 4*d.left.card := (by omega : b ≤ S.card).trans d.left_lower
    have hbr : b ≤ 4*d.right.card := (by omega : b ≤ S.card).trans d.right_lower
    rw [min_eq_left hbl] at hfeeL
    rw [min_eq_left hbr] at hfeeR
    rw [hsum, Nat.add_mul, Nat.add_mul, one_mul]
    omega
termination_by S.card
decreasing_by all_goals first | exact d.left_lt | exact d.right_lt

/-- Small-order partition after the long cycles are gone. It is exact as a
multiset of edges, even though the supporting vertex sets may overlap. -/
theorem partition_short {S : VSet} {E : Edges} {b q : ℕ} (hg : On S E)
    (hc : ShortCycles E q) (hq : 2 ≤ q) (hqb : 8*q ≤ b) :
    ∃ L : List Part, SmallParts S b L ∧ edgeSum L = E.val ∧
      orderSum L ≤ S.card + 8*S.card*q/b := by
  obtain ⟨L, f, hL, he, hord, hfee⟩ := partition_aux S E hg hc hq hqb
  have hqf : 8*(f*q) ≤ f*b := by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left f hqb
  have hbf : f*b ≤ 8*S.card := by omega
  have hf : f*q ≤ 8*S.card*q/b := (Nat.le_div_iff_mul_le (by omega)).mpr <| calc
    f*q*b = f*b*q := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right q hbf
  exact ⟨L, hL, he, hord.trans (Nat.add_le_add_left hf _)⟩

end EG.Sparse
