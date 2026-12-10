import FormalConjecturesUtil
import Submission.CriticalWindow

/-!
# Lower-rank star dominance for the critical-window reduction

Only binomial arithmetic is proved here. The adjacent-coefficient identity and
star monotonicity are reused from `CriticalWindow`, with no duplicated names.
-/

namespace Erdos1020Aux.WindowLink

open CriticalWindow

/-- A first-order lower bound from Pascal's rule. -/
theorem choose_add_lower (n t s : ℕ) (hs : 0 < s) :
    n.choose s + t * n.choose (s - 1) ≤ (n + t).choose s := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmono := Nat.choose_le_choose (s - 1) (Nat.le_add_right n t)
    have hpascal := Nat.choose_eq_choose_pred_add (Nat.succ_pos (n + t)) hs
    simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_assoc] using
      (calc
        n.choose s + (t + 1) * n.choose (s - 1)
            ≤ (n + t).choose (s - 1) + (n + t).choose s := by nlinarith
        _ = (n + t + 1).choose s := hpascal.symm)

/-- At the first partition endpoint, the link star dominates its clique. -/
theorem link_star_dominates_at_mul (s k : ℕ) (hs : 0 < s) (hk : 0 < k) :
    (s * k - 1).choose s ≤ ((s + 1) * k - 1).choose s - (s * k).choose s := by
  have hlin := choose_add_lower (s * k) (k - 1) s hs
  have hid : s * k + (k - 1) = (s + 1) * k - 1 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hid] at hlin
  have hsmall : (s * k - 1).choose (s - 1) ≤ (s * k).choose (s - 1) :=
    Nat.choose_le_choose _ (Nat.sub_le _ _)
  rw [CriticalWindow.choose_mul_sub_one_eq s k hs hk]
  have hscale := Nat.mul_le_mul_left (k - 1) hsmall
  omega

/-- The lower-rank star dominates the lower-rank clique throughout the
range needed for the deletion/link recurrence. -/
theorem link_star_dominates (r k n : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (hn : r * k ≤ n + 1) :
    ((r - 1) * k - 1).choose (r - 1) ≤ star (r - 1) k n := by
  have h := link_star_dominates_at_mul (r - 1) k (by omega) hk
  rw [show r - 1 + 1 = r by omega] at h
  have hkn : k < r * k := by nlinarith
  have hsub : r * k - 1 - k + 1 = (r - 1) * k := by
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hbase : ((r - 1) * k - 1).choose (r - 1) ≤
      star (r - 1) k (r * k - 1) := by
    simpa only [CriticalWindow.star, hsub] using h
  exact hbase.trans (star_mono (r - 1) k hk (by omega))

end Erdos1020Aux.WindowLink
