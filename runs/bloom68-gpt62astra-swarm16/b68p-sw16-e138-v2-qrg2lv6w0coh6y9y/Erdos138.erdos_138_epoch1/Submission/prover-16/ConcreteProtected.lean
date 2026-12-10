import Submission.RowProtect
import Submission.ProjectionLayout
import Submission.LocalPair
import Submission.PureRadix

/-! Deterministic protection for actual progressions at the pure-radix scales. -/

namespace Erdos138.ConcreteProtected
open Finset ProjectionLayout

/-- A balanced baseline and a prime palette with few exceptional labels protect
all actual progressions in the concrete layout. -/
theorem ready {b C n p L M : ℕ} (sc : PureRadix.Scales b C n p) [Fact p.Prime]
    (ell : ZMod p → ℕ) (base : ZMod p → Bool) (hL : 0 < L)
    (hell : ∀ z, (ell z).Prime ∧ 2^(n^4) < ell z ∧ ell z ≤ 2^(2*n^4))
    (hbad : ∀ a : ActualAP (p^(n^6)) (n^13), ∀ E : ℕ, 0 < E → E ≤ 9*(n^6)*p^2*(n^13)^2 →
      ((univ.image (lab p (n^6) (n^13) a)).filter (fun z => ell z ∣ E)).card < n^4)
    (hbal : ∀ a, RowProtect.Balanced (lab p (n^6) (n^13) a) base (n^5)) :
    ∀ a, Protection.Protected (layout p (n^6) (n^13) ell) base
      (fun z => LocalQuad.GoodH (ell z) (n^5) (n^13) L)
      (fun z w => LocalJ.GoodJ (n^6*p^2) (n^8) (fun x => LocalQuad.hit w.1 (x.val : ZMod (ell z)))
        (w.2 : Fin (n^6*p^2+1) → Fin M)) a := by
  have hn : 13 ≤ n := le_trans (by decide) sc.nlarge
  have hnpos : 0 < n := by omega
  intro a
  by_cases hinj : Function.Injective (lab p (n^6) (n^13) a)
  · exact RowProtect.protected_injective (ell := ell) (rad := rad p (n^6) (n^13)) hinj
      (Nat.one_le_pow 5 n hnpos) (hbal a)
  · have hk : 3 ≤ n^13 := (show 3 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
    have hkp : n^13 < p := calc
      n^13 ≤ (n^13)^2 := Nat.le_self_pow (by decide) _
      _ ≤ 10*(n^6)*(n^13)^2 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 10*(n^6)*(n^13)^2*((n^13)^3)^(n^6) := Nat.le_mul_of_pos_right _ (by positivity)
      _ < p := sc.separated
    obtain ⟨E,hE,hbound,hprof⟩ := collided_profile hk hkp sc.separated a hinj
    have hkell (z : ZMod p) : n^13 ≤ ell z := calc
      n^13 ≤ (2^n)^13 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(n*13) := (pow_mul 2 n 13).symm
      _ ≤ 2^(n^4) := by
        apply Nat.pow_le_pow_right (by decide)
        calc n*13 ≤ n*n^3 := Nat.mul_le_mul_left n (hn.trans (Nat.le_self_pow (by decide) n))
             _ = n^4 := by ring
      _ ≤ ell z := (hell z).2.1.le
    have hcard : (((univ.image (lab p (n^6) (n^13) a)).filter (fun z => ell z ∣ E)).card : ℝ)
        ≤ (n : ℝ)^4 := by exact_mod_cast (hbad a E hE hbound).le
    refine RowProtect.protected_collided (ell := ell) (lab := lab p (n^6) (n^13))
      (rad := rad p (n^6) (n^13)) (a := a) (j0 := n^8)
      hE hprof (fun z => (hell z).1) hkell hL ?_ ?_ (hbal a) ?_
    · simpa only [Nat.cast_pow, Protection.Layout.visited] using
        (mul_le_mul_of_nonneg_right hcard (pow_nonneg (Nat.cast_nonneg n) 8)).trans sc.lostLong
    · simpa only [Nat.cast_pow, Protection.Layout.visited] using
        (mul_le_mul_of_nonneg_right hcard (pow_nonneg (Nat.cast_nonneg n) 5)).trans sc.lostClip
    · exact fun z w hw => LocalPair.long_of_good (k := n^13) w.1 w.2 hw

end Erdos138.ConcreteProtected
