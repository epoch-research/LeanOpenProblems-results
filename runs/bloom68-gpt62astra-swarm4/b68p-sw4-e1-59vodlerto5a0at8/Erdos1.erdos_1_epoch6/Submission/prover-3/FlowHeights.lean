import Submission.FlowDefs

namespace DSSCounter.Flow

/-- Group sibling leaves together, so a parent of height `x` contributes heights
`x + 1` and `x - 1`. -/
private theorem height_step (n : ℕ) (f : ℤ → ℤ) :
    (∑ i : Leaf (n + 1), f (1 + score (n + 1) i)) =
      ∑ i : Leaf n, (f (1 + score n i + 1) + f (1 + score n i - 1)) := by
  change (∑ i : Leaf n ⊕ Leaf n,
    f (1 + Sum.elim (fun j => score n j + 1) (fun j => score n j - 1) i)) = _
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib,
    sub_eq_add_neg, add_assoc]

private theorem height_second (n : ℕ) :
    (∑ i : Leaf n, (1 + score n i) ^ 2) = ((n : ℤ) + 1) * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [height_step n (· ^ 2)]
    have h (x : ℤ) : (x + 1) ^ 2 + (x - 1) ^ 2 = 2 * x ^ 2 + 2 := by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp [card_leaf, pow_succ]
    ring

private theorem height_fourth (n : ℕ) :
    (∑ i : Leaf n, (1 + score n i) ^ 4) =
      (3 * ((n : ℤ) + 1) ^ 2 - 2 * ((n : ℤ) + 1)) * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [height_step n (· ^ 4)]
    have h (x : ℤ) : (x + 1) ^ 4 + (x - 1) ^ 4 = 2 * x ^ 4 + 12 * x ^ 2 + 2 := by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ih, height_second n]
    simp [card_leaf, pow_succ]
    ring

/-- A quartic majorant for the leaf cost. On a high leaf this follows from
`(x² - 2t)² ≥ 0`; on a low leaf we have `8x² ≤ t`. -/
private theorem height_cost_le (D t x : ℤ) (ht : 8 * D ^ 2 ≤ t) :
    8 * t ^ 2 * (if D ≤ |x| then 1 else 2 : ℤ) + 8 * t * x ^ 2 ≤
      2 * x ^ 4 + 17 * t ^ 2 := by
  split_ifs with hx
  · nlinarith only [sq_nonneg (x ^ 2 - 2 * t), sq_nonneg t]
  · have hsq : x ^ 2 ≤ D ^ 2 := by
      have h := le_of_lt (lt_of_not_ge hx)
      simpa using pow_le_pow_left₀ (abs_nonneg x) h 2
    have ht0 : 0 ≤ t := le_trans (by positivity) ht
    have hsmall : 8 * x ^ 2 ≤ t := by linarith
    nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr hsmall), sq_nonneg (x ^ 2)]

/-- At depth `n = (8D²).toNat`, at least one eighth of the leaves have shifted
height of absolute value at least `D`: such leaves cost one instead of two. -/
theorem exists_depth_good (D : ℤ) : ∃ n : ℕ,
    (∑ i : Leaf n, (if D ≤ |1 + score n i| then 1 else 2 : ℤ)) * 8 ≤ 15 * 2 ^ n := by
  let n := (8 * D ^ 2).toNat
  refine ⟨n, ?_⟩
  let t : ℤ := (n : ℤ) + 1
  have ht : 8 * D ^ 2 ≤ t := by
    dsimp only [t, n]
    rw [Int.toNat_of_nonneg (by positivity)]
    omega
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Leaf n) _ =>
    height_cost_le D t (1 + score n i) ht)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, height_second, height_fourth,
    Finset.sum_const, Finset.card_univ, card_leaf, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (n : ℤ) + 1 = t from rfl] at h
  apply (mul_le_mul_iff_right₀ (show 0 < t ^ 2 by positivity)).mp
  nlinarith only [h, show 0 ≤ t * 2 ^ n by positivity]

end DSSCounter.Flow
