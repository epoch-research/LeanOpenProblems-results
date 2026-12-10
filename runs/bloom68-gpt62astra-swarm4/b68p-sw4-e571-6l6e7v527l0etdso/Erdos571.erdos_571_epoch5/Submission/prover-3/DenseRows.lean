import FormalConjecturesUtil

/-!
# Distinct rows with a common set of columns

`exists_dense_rows_in` keeps a pool of column labels compatible with every row chosen so far.
Double counting permits one new row outside the forbidden set while shrinking the pool by
at most a factor of `2 * c`. `exists_dense_rows` specializes this to a square array.
-/

namespace Erdos571.Heavy

open Finset Function

/-- The number of available columns for the square dense-rows lemma. -/
abbrev denseRowsCount (c s : ℕ) : ℕ := (2 * c) ^ s * (s + 1)

/-- After excluding `W`, some admissible row retains at least a `1 / (2*c)`
fraction of the columns in `B`. The bound is stated without division. -/
private theorem exists_dense_row {V C : Type*} {c : ℕ} (hc : 1 ≤ c)
    (X W : Finset V) (B : Finset C) (R : C → V → Prop) [∀ b, DecidablePred (R b)]
    (hX : 2 * c * (W.card + 1) ≤ X.card)
    (hR : ∀ b ∈ B, X.card ≤ c * (X.filter (R b)).card) :
    ∃ x ∈ X, x ∉ W ∧ B.card ≤ 2 * c * (B.filter (fun b => R b x)).card := by
  classical
  let A := X \ W
  have hA : A.Nonempty := sdiff_nonempty_of_card_lt_card <| calc
    W.card < W.card + 1 := Nat.lt_succ_self _
    _ ≤ 2 * c * (W.card + 1) := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ X.card := hX
  have hW : 2 * c * W.card ≤ X.card :=
    (Nat.mul_le_mul_left (2 * c) (Nat.le_succ _)).trans hX
  -- Deleting `W` removes at most `W.card` neighbors from any column.
  have hcol (b : C) (hb : b ∈ B) : A.card ≤ 2 * c * (A.bipartiteAbove R b).card := by
    have he : X.filter (R b) \ W = A.bipartiteAbove R b := by
      ext x
      simp [A, and_assoc, and_comm]
    have hloss : (X.filter (R b)).card ≤ (A.bipartiteAbove R b).card + W.card := by
      rw [← he]
      exact card_le_card_sdiff_add_card
    refine (card_le_card (show A ⊆ X from sdiff_subset)).trans ?_
    linarith only [hR b hb, Nat.mul_le_mul_left c hloss, hW]
  -- Count the surviving incidences by columns, then by rows.
  have hsum : (∑ _x ∈ A, B.card) ≤ ∑ x ∈ A, 2 * c * (B.bipartiteBelow R x).card := calc
    (∑ _x ∈ A, B.card) = ∑ _b ∈ B, A.card := by simp [mul_comm]
    _ ≤ ∑ b ∈ B, 2 * c * (A.bipartiteAbove R b).card := sum_le_sum hcol
    _ = _ := by rw [← mul_sum, ← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
  obtain ⟨x, hx, hkeep⟩ := exists_le_of_sum_le hA hsum
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, hkeep⟩

/-- Rectangular version on an arbitrary finite pool `B` of column labels. Each row costs
one new forbidden value and a factor of `2 * c` in the number of candidate columns. -/
theorem exists_dense_rows_in {V C : Type*} {c s t : ℕ} (hc : 1 ≤ c)
    (X W : Finset V) (B : Finset C) (R : Fin s → C → V → Prop)
    [∀ i b, DecidablePred (R i b)]
    (hX : 2 * c * (W.card + s) ≤ X.card) (hB : (2 * c) ^ s * t ≤ B.card)
    (hR : ∀ i b, b ∈ B → X.card ≤ c * (X.filter (R i b)).card) :
    ∃ (rows : Fin s ↪ V) (cols : Fin t ↪ C),
      (∀ i, rows i ∈ X ∧ rows i ∉ W) ∧ (∀ j, cols j ∈ B) ∧
      ∀ i j, R i (cols j) (rows i) := by
  classical
  induction s generalizing W B with
  | zero =>
    have ht : Fintype.card (Fin t) ≤ B.card := by simpa using hB
    obtain ⟨cols, hcols⟩ := Embedding.exists_of_card_le_finset ht
    exact ⟨Embedding.ofIsEmpty, cols, finZeroElim, fun j => hcols ⟨j, rfl⟩, finZeroElim⟩
  | succ n ih =>
    have hX₁ : 2 * c * (W.card + 1) ≤ X.card := (Nat.mul_le_mul_left _ (by omega)).trans hX
    obtain ⟨x, hxX, hxW, hkeep⟩ := exists_dense_row hc X W B (R 0) hX₁ (hR 0)
    let B' := B.filter (fun b => R 0 b x)
    have hB' : (2 * c) ^ n * t ≤ B'.card := by
      refine Nat.le_of_mul_le_mul_left (c := 2 * c) ?_ (by omega)
      simpa only [B', pow_succ', Nat.mul_assoc] using hB.trans hkeep
    have hX' : 2 * c * ((insert x W).card + n) ≤ X.card := by
      simpa [card_insert_of_notMem hxW, Nat.add_assoc, Nat.add_comm 1 n] using hX
    obtain ⟨rows, cols, hrows, hcols, hrel⟩ := ih (insert x W) B' (fun i => R i.succ)
      hX' hB' (fun i b hb => hR i.succ b (mem_filter.mp hb).1)
    have hfresh : x ∉ Set.range rows := by
      rintro ⟨i, hi⟩
      exact (hrows i).2 (mem_insert.mpr (.inl hi))
    refine ⟨Fin.Embedding.cons rows hfresh, cols, ?_, fun j => (mem_filter.mp (hcols j)).1, ?_⟩
    · exact Fin.cases ⟨hxX, hxW⟩ fun i =>
        ⟨(hrows i).1, fun h => (hrows i).2 (mem_insert_of_mem h)⟩
    · exact Fin.cases (fun j => (mem_filter.mp (hcols j)).2) hrel

/-- Choose distinct row values from `X` outside `W` and distinct column labels common to
all the rows. The relation may depend on the row index as well as the column label. -/
theorem exists_dense_rows {V : Type*} {c s : ℕ} (hc : 1 ≤ c) (X W : Finset V)
    (R : Fin s → Fin (denseRowsCount c s) → V → Prop) [∀ i b, DecidablePred (R i b)]
    (hX : 2 * c * (W.card + s + 1) ≤ X.card)
    (hR : ∀ i b, X.card ≤ c * (X.filter (R i b)).card) :
    ∃ (rows : Fin s ↪ V) (cols : Fin s ↪ Fin (denseRowsCount c s)),
      (∀ i, rows i ∈ X) ∧ (∀ i, rows i ∉ W) ∧ ∀ i j, R i (cols j) (rows i) := by
  have hB : (2 * c) ^ s * s ≤ (univ : Finset (Fin (denseRowsCount c s))).card := by
    rw [card_fin]
    exact Nat.mul_le_mul_left _ (Nat.le_succ s)
  obtain ⟨rows, cols, hrows, _, hrel⟩ := exists_dense_rows_in hc X W univ R
    ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hX) hB (fun i b _ => hR i b)
  exact ⟨rows, cols, fun i => (hrows i).1, fun i => (hrows i).2, hrel⟩

end Erdos571.Heavy
