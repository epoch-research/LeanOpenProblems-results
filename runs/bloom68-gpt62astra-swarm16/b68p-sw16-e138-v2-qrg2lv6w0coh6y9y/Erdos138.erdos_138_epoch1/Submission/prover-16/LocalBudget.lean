import Submission.LocalPair
import Submission.RowCondition
import Submission.PureRows

/-! # Local goodness at the pure-radix scales -/

open Filter

namespace Erdos138.LocalBudget

/-- A uniformly sampled pair of tables passes both row tests with probability
at least `1 - 1/(4*n^13)` for all sufficiently large `n`, uniformly over the
height and prime in the indicated ranges. -/
theorem ready (C : ℝ) (hC : 0 ≤ C) (L M : ℕ) (hL : 2 ≤ L) (hM : 2 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ (H ell : ℕ) [Fact ell.Prime],
      (H : ℝ) ≤ Real.exp (C*(n : ℝ)^7) → 2^(n^4) < ell → ell ≤ 2^(2*n^4) →
      1 - 1/(4*((n^13 : ℕ) : ℝ)) ≤ RowCondition.prob
        (fun w : (ZMod ell → Fin L) × (Fin (H+1) → Fin M) =>
          LocalQuad.GoodH ell (n^5) (n^13) L w.1 ∧
          LocalJ.GoodJ H (n^8) (fun x => LocalQuad.hit w.1 (x.val : ZMod ell)) w.2) := by
  have hMp : 0 < M := by omega
  filter_upwards [eventually_ge_atTop 13, PureRows.eventual_h L (by omega),
    PureRows.eventual_poly_tail 7 (by decide) C (8*(M : ℝ)) hC (by positivity) 2 1 1 0 3]
    with n hn hshort hlong
  intro H ell _ hH hl hu
  have hk : n^13 ≤ ell := calc
    n^13 ≤ (2^n)^13 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = 2^(n*13) := (pow_mul 2 n 13).symm
    _ ≤ 2^(n^4) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        n*13 ≤ n*n^3 := Nat.mul_le_mul_left n (hn.trans (Nat.le_self_pow (by decide) n))
        _ = n^4 := by ring
    _ ≤ ell := hl.le
  have hj : 3 ≤ n^8 := (show 3 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
  have hlocJ : 2 * ((H+1 : ℕ) : ℝ)^3 * Real.exp (-((n^8 : ℕ) : ℝ)/(8*(M : ℝ)))
      ≤ 1/(8*((n^13 : ℕ) : ℝ)) := by simpa using hlong H hH
  calc
    1 - 1/(4*((n^13 : ℕ) : ℝ)) = 1 - 2*(1/(8*((n^13 : ℕ) : ℝ))) := by
      simp only [one_div, mul_inv_rev]; ring
    _ ≤ _ := LocalPair.prob_good_row hk hj hL hM _ (by positivity)
      (hshort ell hu) hlocJ (fun h x => LocalQuad.hit h (x.val : ZMod ell))

end Erdos138.LocalBudget
