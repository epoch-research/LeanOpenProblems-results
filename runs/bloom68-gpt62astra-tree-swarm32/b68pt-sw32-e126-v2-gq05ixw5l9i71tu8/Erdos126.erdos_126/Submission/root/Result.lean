import Submission.Estimate
import Submission.Pivot
import Submission.Factors
import Submission.Gram
import Submission.Counting

/-!
# Bound on the size of a set with restricted prime factors of its sums

Write `r` for the number of primes in the off-diagonal sums. For a sufficiently
large set of positive integers, pick a point `x` from which at least half the
set is far in reduced-ratio height. The sum `rs x y` for every far point `y`
must receive substantial weight from one of the `r` primes. For each prime the
corresponding points form a prime-power congruence cluster; positivity of the
signed congruence kernels bounds its size by `8 * r^2`.
-/

namespace Erdos126

lemma card_pos_bound (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hbig : 256 < A.card) :
    A.card ≤ 16 * (primes A).card ^ 3 := by
  obtain ⟨M, x, B, hM, hmax, hx, hBA, hxB, hcard, hfar⟩ := get_pivot A hpos hbig
  have hprime : ∀ p ∈ primes A, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hxr : ∀ y ∈ B, 0 < rs x y := fun _ _ => pos_rs_of_pos (hpos x hx)
  have hcl := cluster_bound B (x := x) (M := M) (primes A) (fun a ha => hpos a (hBA ha))
    (hpos x hx) (by omega) hprime
    (fun a ha b hb hab => off_energy (hBA ha) (hBA hb) hab
      (hmax a (hBA ha) b (hBA hb)))
    (fun a _ => diag_energy (primes A) a (by omega) hprime) (by
      intro p hp y hy k hdiv
      exact Nat.le_log_of_pow_le (hprime p hp).one_lt
        ((Nat.le_of_dvd (hxr y hy) hdiv).trans ((rs_le_twice_ht _ _).trans
          (Nat.mul_le_mul_left 2 (hmax x hx y (hBA hy))))))
  have hb := count_far (B := B) hM hprime (fun y hy => log_rs_eq hx (hBA hy)
    (fun e => hxB (e ▸ hy))) hfar hcl
  omega


lemma card_bound (A : Finset ℕ) (h : 258 ≤ A.card) : A.card ≤ 32 * (primes A).card ^ 3 := by
  have hA : A.card - 1 ≤ (A.erase 0).card := Finset.pred_card_le_card_erase
  have hb := card_pos_bound (A.erase 0) (fun a ha => Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
    (by omega)
  have hm := Nat.pow_le_pow_left (Finset.card_le_card (primes_subset_of_subset (Finset.erase_subset 0 A))) 3
  omega

end Erdos126
