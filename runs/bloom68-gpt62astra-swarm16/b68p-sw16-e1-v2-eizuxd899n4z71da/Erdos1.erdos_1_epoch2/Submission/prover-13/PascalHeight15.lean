import FormalConjecturesUtil

/-!
# Height of a Pascal splitter block

Entries in consecutive rows of a Pascal triangle interlace if all integer
residuals `2 * z i j - z (i+1) j - z (i+1) (j+1)` have magnitude at most
one and the terminal row is increasing.  Recycling an upper tail of the
terminal row into the root gives a lower bound for the sum of all residuals.
-/

namespace PascalHeight15

open Finset

def diff (z : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  2 * z i j - z (i+1) j - z (i+1) (j+1)

def height (m : ℕ) (z : ℕ → ℕ → ℤ) : ℤ :=
  ∑ i ∈ range m, ∑ j ∈ range (i+1), diff z i j

private def rowGood (z : ℕ → ℕ → ℤ) (i : ℕ) : Prop :=
  (∀ j ≤ i, 0 ≤ z i j ∧ z i j ≤ z 0 0) ∧ (∀ j < i, z i j ≤ z i (j+1))

private theorem straddle {z : ℕ → ℕ → ℤ} {i j : ℕ}
    (hs : |diff z i j| ≤ 1) (hab : z (i+1) j ≤ z (i+1) (j+1)) :
    z (i+1) j ≤ z i j ∧ z i j ≤ z (i+1) (j+1) := by
  have h := abs_le.mp hs
  unfold diff at h
  omega

private theorem good {m a : ℕ} (z : ℕ → ℕ → ℤ)
    (ht : ∀ j ≤ m, z m j = if j < a then 0 else z 0 0)
    (hs : ∀ i < m, ∀ j ≤ i, |diff z i j| ≤ 1) (hT : 0 ≤ z 0 0)
    (i : ℕ) (hi : i ≤ m) : rowGood z i := by
  apply Nat.decreasingInduction' (m := i) (n := m) (P := rowGood z) _ hi
  · constructor
    · intro j hj; rw [ht j hj]; split <;> omega
    · intro j hj; rw [ht j (by omega), ht (j+1) (by omega)]; split <;> split <;> omega
  · intro k hk _ ih
    have sep (j : ℕ) (hj : j ≤ k) := straddle (hs k hk j hj) (ih.2 j (by omega))
    constructor
    · intro j hj
      exact ⟨((ih.1 j (by omega)).1.trans (sep j hj).1), ((sep j hj).2.trans (ih.1 _ (by omega)).2)⟩
    · intro j hj
      exact (sep j (by omega)).2.trans (sep (j+1) (by omega)).1

private theorem boundary {m a : ℕ} (z : ℕ → ℕ → ℤ)
    (ht : ∀ j ≤ m, z m j = if j < a then 0 else z 0 0)
    (hs : ∀ i < m, ∀ j ≤ i, |diff z i j| ≤ 1) (hT : 0 ≤ z 0 0) :
    ∀ i ≤ m, z i i = z 0 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have rg := good z ht hs hT (i+1) hi
    have hs' := straddle (hs i (by omega) i le_rfl) (rg.2 i (by omega))
    exact le_antisymm (rg.1 (i+1) le_rfl).2 ((ih (by omega)) ▸ hs'.2)

private def row (z : ℕ → ℕ → ℤ) (i : ℕ) : ℤ := ∑ j ∈ range (i+1), z i j

private theorem sum_diff {z : ℕ → ℕ → ℤ} (i : ℕ) :
    ∑ j ∈ range (i+1), diff z i j =
    2 * (row z i - row z (i+1)) + (z (i+1) 0 + z (i+1) (i+1)) := by
  have hleft : row z (i+1) = (∑ j ∈ range (i+1), z (i+1) j) + z (i+1) (i+1) :=
    sum_range_succ _ _
  have hright : row z (i+1) = (∑ j ∈ range (i+1), z (i+1) (j+1)) + z (i+1) 0 :=
    sum_range_succ' _ _
  simp only [diff, sum_sub_distrib, ← mul_sum]
  change 2 * row z i - _ - _ = _
  linarith

private theorem row_last {m a : ℕ} (ha : a ≤ m+1) (z : ℕ → ℕ → ℤ)
    (ht : ∀ j ≤ m, z m j = if j < a then 0 else z 0 0) :
    row z m = ((m : ℤ)+1-a) * z 0 0 := by
  unfold row
  rw [← sum_range_add_sum_Ico (z m) ha]
  have hz : ∑ j ∈ range a, z m j = 0 := by
    apply sum_eq_zero
    intro j hj
    have hja := mem_range.mp hj
    simp [ht j (by omega), hja]
  have he : ∑ j ∈ Ico a (m+1), z m j = ∑ _ ∈ Ico a (m+1), z 0 0 := by
    apply sum_congr rfl
    intro j hj
    have hja := mem_Ico.mp hj
    simp [ht j (by omega), not_lt.mpr hja.1]
  rw [hz, he]
  simp [Int.natCast_sub ha]

private theorem lower_nonneg {m a : ℕ} (ha : a ≤ m+1) (z : ℕ → ℕ → ℤ)
    (ht : ∀ j ≤ m, z m j = if j < a then 0 else z 0 0)
    (hs : ∀ i < m, ∀ j ≤ i, |diff z i j| ≤ 1) (hT : 0 ≤ z 0 0) :
    (2 * (a:ℤ) - m) * z 0 0 ≤ height m z := by
  have hed : ∑ i ∈ range m, z 0 0 ≤ ∑ i ∈ range m, (z (i+1) 0 + z (i+1) (i+1)) := by
    apply sum_le_sum
    intro i hi
    have hle : i+1 ≤ m := mem_range.mp hi
    have hp := ((good z ht hs hT (i+1) hle).1 0 (by omega)).1
    rw [boundary z ht hs hT _ hle]
    omega
  simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at hed
  unfold height
  simp only [sum_diff, sum_add_distrib, ← mul_sum, sum_range_sub', row_last ha z ht]
  have h0 : row z 0 = z 0 0 := by simp [row]
  rw [h0]
  nlinarith [hed]

@[simp] theorem diff_neg (z : ℕ → ℕ → ℤ) (i j : ℕ) :
    diff (fun t s => - z t s) i j = -diff z i j := by unfold diff; ring

@[simp] theorem height_neg (z : ℕ → ℕ → ℤ) (m : ℕ) :
    height m (fun t s => - z t s) = -height m z := by simp [height]

/-- Any nontrivial short integer image of one Pascal block has large height. -/
theorem large {m a : ℕ} (ha : a ≤ m+1) (z : ℕ → ℕ → ℤ)
    (ht : ∀ j ≤ m, z m j = if j < a then 0 else z 0 0)
    (hs : ∀ i < m, ∀ j ≤ i, |diff z i j| ≤ 1)
    (hn : ∃ i < m, ∃ j ≤ i, z i j ≠ 0) :
    (2 * (a:ℤ) - m) ≤ |height m z| := by
  by_cases hr : 0 ≤ (2 * (a:ℤ) - m)
  · by_cases hT : 0 ≤ z 0 0
    · have hpos : 1 ≤ z 0 0 := by
        obtain ⟨i,hi,j,hj,h⟩ := hn
        have := (good z ht hs hT i (by omega)).1 j hj
        omega
      have hmul := mul_le_mul_of_nonneg_left hpos hr
      have hh := lower_nonneg ha z ht hs hT
      simpa using (hmul.trans hh).trans (le_abs_self _)
    · have ht' (j : ℕ) (hj : j ≤ m) : -z m j = if j < a then 0 else -z 0 0 := by
        rw [ht j hj]; split <;> simp
      have hh := lower_nonneg ha (fun t s => -z t s) ht'
        (fun i hi j hj => by simpa using hs i hi j hj) (by omega)
      have hmul := mul_le_mul_of_nonneg_left (by omega : 1 ≤ -z 0 0) hr
      rw [height_neg] at hh
      simpa using (hmul.trans hh).trans (neg_le_abs _)
  · exact (le_of_not_ge hr).trans (abs_nonneg _)

end PascalHeight15
