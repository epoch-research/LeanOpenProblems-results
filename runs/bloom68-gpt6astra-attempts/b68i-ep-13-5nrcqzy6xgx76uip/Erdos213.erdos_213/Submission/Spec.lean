import FormalConjecturesUtil
import Submission.Hyperbola
import Submission.NormalForm
import Submission.PrimeObstruction
import Submission.ParityObstruction
import Submission.Dilation

/-!
# Erdős Problem 213

*Reference:* [erdosproblems.com/213](https://www.erdosproblems.com/213)
-/

open EuclideanGeometry

namespace Erdos213

/--
The predicate (on $n$) that there exist $n$ points in $\mathbb{R}^2$,
no three on a line and no four on a circle,
such that all pairwise distances are integers.
-/
def Erdos213For (n : ℕ) : Prop := ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

/-- The verified seven-point construction and all its smaller subsets. -/
theorem erdos213For_of_le_seven (n : ℕ) (hn : n ≤ 7) : Erdos213For n :=
  Erdos213Finite.goodConfig_of_le_seven n hn

/-- The configuration property is inherited by smaller cardinalities. -/
theorem Erdos213For.mono {m n : ℕ} (hm : Erdos213For m) (hn : n ≤ m) :
    Erdos213For n :=
  Erdos213Finite.GoodConfig.mono hm hn

/-- A sufficient arithmetic criterion; existence of its data is a separate requirement. -/
theorem erdos213For_of_twisted_hyperbola {n : ℕ} (q : ℚ) (hq : 0 < q)
    (hnonsquare : ¬ IsSquare q) (t : Fin n → ℚ)
    (ht : ∀ i, t i ≠ 0) (hinj : Function.Injective t)
    (hsquare : ∀ i j, i ≠ j → IsSquare ((t i * t j) ^ 2 + q)) : Erdos213For n :=
  Erdos213Hyperbola.goodConfig_of_twisted_hyperbola q hq hnonsquare t ht hinj hsquare

/-- Necessary and sufficient integer data for the exact configuration predicate. -/
theorem erdos213For_iff_integerCertificate {n : ℕ} (hn : 3 ≤ n) :
    Erdos213For n ↔ Nonempty (Erdos213NormalForm.IntegerCertificate n) :=
  Erdos213NormalForm.goodConfig_iff_integerCertificate hn

/-- The integer data can be normalized at three distinguished points. -/
theorem erdos213For_iff_integerNormalForm {n : ℕ} (hn : 3 ≤ n) :
    Erdos213For n ↔ Nonempty (Erdos213NormalForm.IntegerNormalForm n hn) :=
  Erdos213NormalForm.goodConfig_iff_integerNormalForm hn

/-- Rational distances give the same finite existence problem. -/
theorem erdos213For_iff_rationalRealization {n : ℕ} (hn : 3 ≤ n) :
    Erdos213For n ↔ Nonempty (Erdos213NormalForm.RationalRealization n) :=
  Erdos213NormalForm.goodConfig_iff_rationalRealization hn

/-- In any good witness, every odd prime below its cardinality divides a distance.
This supplies a necessary condition, not an absolute bound on the cardinality. -/
theorem erdos213For_with_prime_divisors {n : ℕ} (h : Erdos213For n) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun x y => dist x y ∈ Set.range Int.cast) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p < n →
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
          ∃ d : ℤ, (d : ℝ) = dist x y ∧ (p : ℤ) ∣ d := by
  obtain ⟨S, hfin, hcard, htri, hcircle, hdist⟩ := h
  refine ⟨S, hfin, hcard, htri, hcircle, hdist, ?_⟩
  intro p hp hodd hsmall
  let : Fact p.Prime := ⟨hp⟩
  exact Erdos213Prime.exists_distance_dvd_prime hodd S hfin hdist
    (by simpa only [hcard] using hsmall)

/-- With at least four points, the necessary divisibility condition includes the prime two. -/
theorem erdos213For_with_all_prime_divisors {n : ℕ} (h : Erdos213For n) (hn : 4 ≤ n) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      (S.Pairwise fun x y => dist x y ∈ Set.range Int.cast) ∧
      ∀ p : ℕ, p.Prime → p < n →
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
          ∃ d : ℤ, (d : ℝ) = dist x y ∧ (p : ℤ) ∣ d :=
  Erdos213Parity.goodConfig_with_prime_divisors h hn

/-- Prescribing a positive common divisor for all distances does not change existence. -/
theorem erdos213For_iff_divisibleDistances {n : ℕ} (hn : 3 ≤ n) (M : ℤ) (hM : 0 < M) :
    Erdos213For n ↔ Erdos213Dilation.GoodConfigWithDivisibleDistances n M :=
  Erdos213Dilation.goodConfig_iff_divisibleDistances hn M hM

/--
Let $n \geq 4$. Are there $n$ points in $\mathbb{R}^2$, no three on a line and no four on a circle,
such that all pairwise distances are integers?
-/
theorem erdos_213 : ∀ n : ℕ, n ≥ 4 → Erdos213For n := by sorry

end Erdos213

theorem Erdos213.erdos_213.disproof : ¬ (type_of% @Erdos213.erdos_213) := sorry
