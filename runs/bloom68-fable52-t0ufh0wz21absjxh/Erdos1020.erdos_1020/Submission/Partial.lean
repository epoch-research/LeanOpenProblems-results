import Submission.Frankl

/-!
# Erdős 1020: summary of the cases proved in this development

`erdos_1020_partial` is literally the statement of `Erdos1020.erdos_1020` with ONE extra
hypothesis: `k ≤ 2`, or `n ≤ r*k`, or `n ≥ (2k-1)r - (k-1)` (Frankl's range).
The remaining range `r*k < n < (2k-1)r - (k-1)` with `k ≥ 3` is the open part of the
Erdős Matching Conjecture and is NOT proved here.
-/

namespace Erdos1020

/-- All cases of `erdos_1020` proved in this development, in one statement. -/
theorem erdos_1020_partial (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n)
    (h : k ≤ 2 ∨ n ≤ r * k ∨ (2 * k - 1) * r ≤ n + (k - 1)) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  rcases h with h | h | h
  · have hk' : k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl
    · exact erdos_1020_k1 r hr n hrk
    · exact erdos_1020_k2 r hr n hrk
  · have hcase : n = r * k - 1 ∨ n = r * k := by omega
    rcases hcase with h' | h'
    · exact erdos_1020_of_eq r hr n k hk h'
    · exact erdos_1020_kleitman r hr n k hk h'
  · exact erdos_1020_frankl r hr n k hk hrk h

end Erdos1020
