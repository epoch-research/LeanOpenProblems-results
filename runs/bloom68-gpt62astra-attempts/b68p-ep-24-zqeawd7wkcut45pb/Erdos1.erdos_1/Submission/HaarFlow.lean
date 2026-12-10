import Submission.Base

/-! # Short flows on the binary tree

The bound on each detail coordinate propagates nonnegativity of the root
sum down to the leaves. After choosing the overall sign this makes every
contribution to the tag nonnegative, so at most one leaf can contribute.
-/

namespace Erdos1Construction

open Finset

private theorem sum_leaves_succ (d : ℕ) (f : Leaf (d + 1) → ℤ) :
    ∑ p, f p = (∑ p : Leaf d, f (.inl p)) + ∑ p : Leaf d, f (.inr p) :=
  Fintype.sum_sum_type (show Leaf d ⊕ Leaf d → ℤ from f)

/-- A nonnegative subtree total with ternary details has nonnegative coefficients. -/
private theorem coeffs_nonneg (d : ℕ) (u : Leaf d → ℤ)
    (h : ∀ v, |∑ p, u p * path d p v| ≤ 1) (hs : 0 ≤ ∑ p, u p) :
    ∀ p, 0 ≤ u p := by
  induction d with
  | zero =>
    intro p
    cases p
    exact hs.trans_eq (Fintype.sum_unique (show Unit → ℤ from u))
  | succ d ih =>
    have hroot := h none
    simp only [sum_leaves_succ, path, mul_one, mul_neg_one, sum_neg_distrib, abs_le] at hroot
    rw [sum_leaves_succ] at hs
    rintro (p | p)
    · apply ih (fun q => u (.inl q)) ?_ (by omega) p
      intro v
      simpa [sum_leaves_succ, path] using h (some (.inl v))
    · apply ih (fun q => u (.inr q)) ?_ (by omega) p
      intro v
      simpa [sum_leaves_succ, path] using h (some (.inr v))

private theorem sum_path (d : ℕ) (p : Leaf d) : ∑ v, path d p v = walk d p := by
  induction d with
  | zero => exact Fintype.sum_empty (show Empty → ℤ from path 0 p)
  | succ d ih =>
    let f : Option (Node d ⊕ Node d) → ℤ := path (d + 1) p
    change (∑ v, f v) = _
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    rcases p with p | p <;> simp [f, path, walk, ih, sub_eq_add_neg, add_comm]

private theorem sum_row {d : ℕ} (w : Leaf d → ℤ) (p : Leaf d) :
    ∑ i, row w p i = w p + walk d p := by
  simp [Fintype.sum_option, row, sum_path]

private theorem flow_neg {d : ℕ} (w u : Leaf d → ℤ) : flow w (-u) = -flow w u := by
  funext i
  simp [flow, sum_neg_distrib]

/-- With nonnegative coefficients, a single nonzero term uses the entire tag budget. -/
private theorem short_of_nonneg {d : ℕ} (w u : Leaf d → ℤ) (hw : ∀ p, 1 ≤ w p)
    (hu : ∀ p, 0 ≤ u p) (ht : ∑ p, u p * w p ≤ 1) :
    flow w u = 0 ∨ ∃ p, w p = 1 ∧ flow w u = row w p := by
  classical
  by_cases hz : ∀ p, u p = 0
  · left
    funext i
    simp [flow, hz]
  obtain ⟨p, hp⟩ := not_forall.mp hz
  have wpos (q) : 0 < w q := lt_of_lt_of_le zero_lt_one (hw q)
  have nn (q) : 0 ≤ u q * w q := mul_nonneg (hu q) (wpos q).le
  have pos (q) (hq : u q ≠ 0) : 0 < u q * w q := mul_pos ((hu q).lt_of_ne hq.symm) (wpos q)
  have hmul : u p * w p = 1 := by
    have hle := (single_le_sum (fun q _ => nn q) (mem_univ p)).trans ht
    have hpos := pos p hp
    omega
  have hoff (q) (hqp : q ≠ p) : u q = 0 := by
    by_contra hq
    have hlt := single_lt_sum hqp (mem_univ p) (mem_univ q) (pos q hq) (fun k _ _ => nn k)
    omega
  have hup := Int.eq_one_of_mul_eq_one_right (hu p) hmul
  refine Or.inr ⟨p, by simpa [hup] using hmul, ?_⟩
  funext i
  calc
    flow w u i = u p * row w p i :=
      Fintype.sum_eq_single p fun q hqp => by simp [hoff q hqp]
    _ = row w p i := by rw [hup, one_mul]

/-- Every nonzero flow in the ternary box has absolute coordinate sum at least `T`. -/
theorem flow_short (d T : ℕ) (w : Leaf d → ℤ) (hw : ∀ p, 1 ≤ w p)
    (hw1 : ∀ p, w p = 1 → (T : ℤ) ≤ |1 + walk d p|) (u : Leaf d → ℤ)
    (h : ∀ i, |flow w u i| ≤ 1) : flow w u = 0 ∨ (T : ℤ) ≤ |∑ i, flow w u i| := by
  wlog hs : 0 ≤ ∑ p, u p generalizing u
  · have hs' : 0 ≤ ∑ p, (-u) p := by
      simpa only [Pi.neg_apply, sum_neg_distrib, neg_nonneg] using le_of_not_ge hs
    have h' : ∀ i, |flow w (-u) i| ≤ 1 := by simpa only [flow_neg, Pi.neg_apply, abs_neg] using h
    simpa only [flow_neg, neg_eq_zero, Pi.neg_apply, sum_neg_distrib, abs_neg] using this (-u) h' hs'
  have hu := coeffs_nonneg d u (fun v => h (some v)) hs
  obtain hzero | ⟨p, hprice, hrow⟩ := short_of_nonneg w u hw hu (abs_le.mp (h none)).2
  · exact Or.inl hzero
  · right
    rw [hrow, sum_row, hprice]
    exact hw1 p hprice

end Erdos1Construction
