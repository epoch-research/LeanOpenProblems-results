import Submission.TypeI
import Submission.TypeII
import Submission.PrimeSum
import Submission.Abundant
/-! Conclusion of the weighted sieve. -/
namespace E821.Frame
open Finset Real
open scoped ArithmeticFunction

variable (a : Frame)

def Smooth (D : Finset ℕ) (r : ℕ) :=
  ∀ d ∈ D, ∀ u : ℕ, 0 < u → u ≤ a.X → d ∣ u → ∀ q ∈ u.primeFactors, q^r ≤ a.X

theorem finish (D : Finset ℕ) (r : ℕ) (hr : 1 ≤ r) (hk : a.K^(40*r) ≤ a.X)
    (hD : a.Stock D) (ha : a.Arrange D) (hs : a.Smooth D r) (hd : 1/(a.K:ℝ) ≤ harm D)
    (hl : (a.X:ℝ)/a.K^2 ≤ ∑ n ∈ a.patch, Λ n) :
    a.X^(r-1) ≤ (Good r a.X).card ^ r := by
  have hh := abundant a D r hs hd hl (prime_sum a D (typeI hD) (typeII ha))
  apply Nat.le_of_mul_le_mul_right _ a.xpos
  calc
    a.X^(r-1)*a.X = a.X^r := by rw [← pow_succ,Nat.sub_add_cancel hr]
    _ ≤ ((Good r a.X).card * a.K^40)^r := Nat.pow_le_pow_left hh _
    _ ≤ _ := by rw [mul_pow,← pow_mul]; exact Nat.mul_le_mul_left _ hk
end E821.Frame
