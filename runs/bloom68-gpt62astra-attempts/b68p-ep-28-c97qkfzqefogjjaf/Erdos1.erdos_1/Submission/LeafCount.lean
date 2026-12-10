import Submission.Tree

/-!
# Counting leaves below a height threshold

The second and fourth moments of the signed path sum control the number of leaves
in the central interval. Reflection then gives a one-sided count.
-/

namespace DSS
namespace LeafCount

private theorem card_leaf (d : ℕ) : Fintype.card (Leaf d) = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card (Leaf d ⊕ Leaf d) = _
    rw [Fintype.card_sum, ih, pow_succ]
    omega

private theorem sum_step (d : ℕ) (f : ℤ → ℤ) :
    (∑ p : Leaf (d + 1), f (height (d + 1) p)) =
      ∑ p : Leaf d, (f (height d p + 1) + f (height d p - 1)) := by
  change (∑ p : Leaf d ⊕ Leaf d, f (height (d + 1) p)) = _
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

private theorem sum_reflect (d : ℕ) (f : ℤ → ℤ) :
    (∑ p : Leaf d, f (-height d p)) = ∑ p : Leaf d, f (height d p) := by
  induction d generalizing f with
  | zero => simp [height]
  | succ d ih =>
    rw [sum_step d (fun x => f (-x)), sum_step d f]
    have pair (x : ℤ) : f (-(x + 1)) + f (-(x - 1)) = f (-x + 1) + f (-x - 1) := by
      rw [show -(x + 1) = -x - 1 by ring, show -(x - 1) = -x + 1 by ring, add_comm]
    simp only [pair]
    exact ih (fun x => f (x + 1) + f (x - 1))

private theorem second_moment (d : ℕ) :
    (∑ p : Leaf d, height d p ^ 2) = (d : ℤ) * 2 ^ d := by
  induction d with
  | zero => simp [height]
  | succ d ih =>
    rw [sum_step d (fun x => x ^ 2)]
    have pair (x : ℤ) : (x + 1) ^ 2 + (x - 1) ^ 2 = 2 * x ^ 2 + 2 := by ring
    simp only [pair, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
      Finset.card_univ, card_leaf, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ]
    rw [pow_succ (2 : ℤ) d]
    ring

private theorem fourth_moment (d : ℕ) :
    (∑ p : Leaf d, height d p ^ 4) ≤ 3 * (d : ℤ) ^ 2 * 2 ^ d := by
  induction d with
  | zero => simp [height]
  | succ d ih =>
    rw [sum_step d (fun x => x ^ 4)]
    have pair (x : ℤ) : (x + 1) ^ 4 + (x - 1) ^ 4 = 2 * x ^ 4 + 12 * x ^ 2 + 2 := by ring
    simp only [pair, Finset.sum_add_distrib, ← Finset.mul_sum, second_moment, Finset.sum_const,
      Finset.card_univ, card_leaf, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ]
    rw [pow_succ (2 : ℤ) d]
    nlinarith only [ih, show 0 ≤ (2 : ℤ) ^ d by positivity]

private def failures (d t : ℕ) : Finset (Leaf d) :=
  Finset.univ.filter (fun p => height d p < (t : ℤ))

/-- Unless both signs fail, there is at most one failure. If both fail, then `2*x² ≤ n`,
so the square `(7*n - 2*x²)²` pays for the second failure as well. -/
private theorem pair_bound (t n x : ℤ) (hn : 2 * t ^ 2 ≤ n) :
    36 * n ^ 2 * ((if x < t then (1 : ℤ) else 0) + (if -x < t then 1 else 0)) ≤
      4 * x ^ 4 - 28 * n * x ^ 2 + 85 * n ^ 2 := by
  by_cases h : x < t ∧ -x < t
  · have hx : x ^ 2 ≤ t ^ 2 := sq_le_sq' (by omega) h.1.le
    have hn' : 0 ≤ n := by nlinarith only [hn, sq_nonneg t]
    have hs : (6 * n) ^ 2 ≤ (7 * n - 2 * x ^ 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    simp only [if_pos h.1, if_pos h.2]
    nlinarith only [hs]
  · have hcnt : (if x < t then (1 : ℤ) else 0) + (if -x < t then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    calc
      _ ≤ 36 * n ^ 2 * 1 := mul_le_mul_of_nonneg_left hcnt (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (7 * n - 2 * x ^ 2)]

private theorem failure_bound (d t : ℕ) (ht : 0 < t) (hd : 2 * t ^ 2 ≤ d) :
    24 * (failures d t).card ≤ 23 * 2 ^ d := by
  classical
  let B (x : ℤ) : ℤ := if x < (t : ℤ) then 1 else 0
  have hpos : (0 : ℤ) < d := by exact_mod_cast (lt_of_lt_of_le (by positivity) hd)
  have hcnt : (∑ p : Leaf d, B (height d p)) = ((failures d t).card : ℤ) := by
    simp [B, failures]
  have hneg := (sum_reflect d B).trans hcnt
  have hd' : 2 * (t : ℤ) ^ 2 ≤ d := by exact_mod_cast hd
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Leaf d)))
    (fun p _ => pair_bound t d (height d p) hd')
  change (∑ p : Leaf d, 36 * (d : ℤ) ^ 2 * (B (height d p) + B (-height d p))) ≤
    ∑ p : Leaf d, (4 * height d p ^ 4 - 28 * (d : ℤ) * height d p ^ 2 + 85 * (d : ℤ) ^ 2) at hsum
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcnt, hneg,
    second_moment, Finset.sum_const, Finset.card_univ, card_leaf, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hsum
  have hscaled : 3 * (d : ℤ) ^ 2 * (24 * ((failures d t).card : ℤ)) ≤
      3 * (d : ℤ) ^ 2 * (23 * 2 ^ d) := by
    linear_combination hsum + 4 * fourth_moment d
  exact_mod_cast le_of_mul_le_mul_left hscaled (by positivity)

private theorem exists_nonpos (d : ℕ) : ∃ p : Leaf d, height d p ≤ 0 := by
  induction d with
  | zero => exact ⟨(), le_rfl⟩
  | succ d ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨Sum.inr p, show height d p - 1 ≤ 0 by omega⟩

end LeafCount

open LeafCount in
/-- At depth `2*t²`, at most `23/24` of the leaves have height less than `t`. -/
theorem exists_good_depth (t : ℕ) (ht : 0 < t) :
    ∃ (d : ℕ) (F : Finset (Leaf d)), F.Nonempty ∧
      (∀ p, p ∉ F → (t : ℤ) ≤ height d p) ∧ 24 * F.card ≤ 23 * 2^d := by
  let d := 2 * t ^ 2
  refine ⟨d, failures d t, ?_, ?_, failure_bound d t ht le_rfl⟩
  · obtain ⟨p, hp⟩ := exists_nonpos d
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hp (by exact_mod_cast ht)⟩⟩
  · intro p hp
    exact le_of_not_gt (fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

end DSS
