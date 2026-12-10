import Submission.Trace

/-!
# Adding a universal vertex to a blocker

We compare the lifted clique to the star when `n ≥ (r*k-1) + (k-1)`, and to
the next clique otherwise. Both estimates use just the first and last Pascal
summands of a binomial increment.
-/

namespace Erdos1020.Critical

/-- Bound a telescoping binomial increment by bounding each of its `n-b`
Pascal summands between the first and the last. -/
private lemma choose_interval {b n r : ℕ} (hb : b ≤ n) (hr : 0 < r) :
    b.choose r + (n-b) * b.choose (r-1) ≤ n.choose r ∧
    n.choose r ≤ b.choose r + (n-b) * (n-1).choose (r-1) := by
  induction n, hb using Nat.le_induction with
  | base => simp
  | succ n hb ih =>
    obtain ⟨lo, hi⟩ := ih
    simp only [Nat.choose_succ_left n r hr, Nat.succ_sub hb, Nat.succ_sub_one, Nat.succ_mul]
    have hfirst := Nat.choose_le_choose (r-1) hb
    have hlast := Nat.mul_le_mul_left (n-b) (Nat.choose_le_choose (r-1) (Nat.sub_le n 1))
    omega

/-- If `r*(n-b) ≤ n`, at most the fraction `(r-1)/r` of the `(r-1)`-sets
is lost by restricting from `n` to `b`. The proof clears all denominators. -/
private lemma choose_short_gap {b n r : ℕ} (hb : b ≤ n) (hr : 2 ≤ r) (h : r*(n-b) ≤ n) :
    n.choose (r-1) ≤ r * b.choose (r-1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show d+2-1 = d+1 by omega]
  cases n with
  | zero => simp
  | succ m =>
    have hi := Nat.mul_le_mul_left (d+2) (choose_interval hb (Nat.zero_lt_succ d)).2
    simp only [Nat.succ_sub_one] at hi
    have hgap := Nat.mul_le_mul_right (m.choose d) h
    have he := Nat.add_one_mul_choose_eq m d
    nlinarith only [hi, hgap, he]

/-- Adding a universal vertex to either endpoint for `k` gives no more than
one of the two endpoints for `k+1`. -/
theorem lift_one {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) (hn : r*(k+1)-1 ≤ n+1) :
    max ((r*k-1).choose r) (Trace.starCount n (k-1) r) + n.choose (r-1) ≤
      max ((r*(k+1)-1).choose r) (Trace.starCount (n+1) k r) := by
  let b := r*k-1
  let s := k-1
  have hr₁ : 1 ≤ r := by omega
  have hs : s+1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
  have hb : b+1 = r*k := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
  have hbs : b+1 = r*s+r := by rw [hb, ← hs, Nat.mul_succ]
  have hnext : r*(k+1)-1 = b+r := by rw [Nat.mul_succ]; omega
  rw [hnext] at hn ⊢
  change max (b.choose r) (Trace.starCount n s r) + n.choose (r-1) ≤ _
  have hstar : Trace.starCount n s r + n.choose (r-1) = Trace.starCount (n+1) k r := by
    unfold Trace.starCount
    rw [Nat.choose_succ_left n r hr₁, show n+1-k = n-s by omega]
    have := Nat.choose_le_choose r (Nat.sub_le n s)
    omega
  rw [← max_add_add_right, hstar]
  apply max_le _ (le_max_right _ _)
  by_cases h : b+s ≤ n
  · -- Beyond the threshold, the old star already dominates the old clique.
    apply le_trans _ (le_max_right _ _)
    rw [← hstar]
    apply Nat.add_le_add_right
    have hclique : b.choose r = s * b.choose (r-1) := by
      have he := Nat.choose_succ_right_eq b (r-1)
      rw [Nat.sub_add_cancel hr₁, show b-(r-1) = r*s by omega] at he
      apply Nat.eq_of_mul_eq_mul_right (m := r) hr₁
      rw [he]; ring
    rw [hclique, Trace.starCount]
    have hlo := (choose_interval (Nat.sub_le n s) hr₁).1
    rw [show n-(n-s) = s by omega] at hlo
    have := Nat.mul_le_mul_left s (Nat.choose_le_choose (r-1) (show b ≤ n-s by omega))
    omega
  · -- Below the threshold, the increment fits in the `r` new clique layers.
    apply le_trans _ (le_max_left _ _)
    have hbn : b ≤ n := by omega
    have hgap : r*(n-b) ≤ n := calc
      r*(n-b) ≤ r*s := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := by omega
    have hi := choose_short_gap hbn (by omega : 2 ≤ r) hgap
    have hlo := (choose_interval (Nat.le_add_right b r) hr₁).1
    rw [Nat.add_sub_cancel_left] at hlo
    exact (Nat.add_le_add_left hi _).trans hlo

end Erdos1020.Critical
