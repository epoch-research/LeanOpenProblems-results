import Submission.DescentSupport

/-!
# A non-extension gate for adjacent totients

A seed `a = g * h`, `b = a + 1` can be transferred to a larger
collision by replacing `a` with `h * p`, provided the lost `g`-part and
the added `(h±1)`-part only use existing prime factors, and a specific
new number `p` is prime. The output need not be divisible by the seed.
These are conditional constructions; they do not establish an infinite
sequence of collisions.
-/

namespace Erdos1003.TransferGate

open Erdos1003.Descent

/-- In the plus gate the new upper neighbor is `(g*h+1)*(h+1)`. -/
theorem plus_gate {g h : ℕ}
    (hg : 0 < g) (hh : 0 < h)
    (hseed : Nat.totient (g*h) = Nat.totient (g*h+1))
    (hg_support : g.primeFactors ⊆ h.primeFactors)
    (hplus_support : (h+1).primeFactors ⊆ (g*h+1).primeFactors)
    (hp : Nat.Prime (g*(h+1)+1)) :
    Nat.totient (h*(g*(h+1)+1)) =
      Nat.totient (h*(g*(h+1)+1)+1) := by
  have hP : h < g*(h+1)+1 := by nlinarith
  have hcop : h.Coprime (g*(h+1)+1) := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt hh hP
  have hleft : Nat.totient (g*h) = g*Nat.totient h := by
    simpa [Nat.mul_comm] using totient_mul_support_smooth hh hg hg_support
  have hright : Nat.totient ((g*h+1)*(h+1)) = (h+1)*Nat.totient (g*h+1) :=
    totient_mul_support_smooth (by positivity) (by positivity) hplus_support
  have hdet : h*(g*(h+1)+1)+1 = (g*h+1)*(h+1) := by ring
  rw [hdet, hright, ← hseed, hleft, Nat.totient_mul hcop, Nat.totient_prime hp]
  have hpred : g*(h+1)+1-1 = g*(h+1) := by omega
  rw [hpred]
  ring

/-- In the minus gate the new lower neighbor is `(g*h+1)*(h-1)`.
The explicit coprimality condition matters when `g = 1`. -/
theorem minus_gate {g h : ℕ}
    (hg : 0 < g) (hh : 1 < h)
    (hseed : Nat.totient (g*h) = Nat.totient (g*h+1))
    (hg_support : g.primeFactors ⊆ h.primeFactors)
    (hminus_support : (h-1).primeFactors ⊆ (g*h+1).primeFactors)
    (hp : Nat.Prime (g*(h-1)+1)) (hcop : h.Coprime (g*(h-1)+1)) :
    Nat.totient ((g*h+1)*(h-1)) =
      Nat.totient ((g*h+1)*(h-1)+1) := by
  have hhpos : 0 < h := by omega
  have hsubpos : 0 < h-1 := by omega
  have hleft : Nat.totient (g*h) = g*Nat.totient h := by
    simpa [Nat.mul_comm] using totient_mul_support_smooth hhpos hg hg_support
  have hright : Nat.totient ((g*h+1)*(h-1)) = (h-1)*Nat.totient (g*h+1) :=
    totient_mul_support_smooth (by positivity) hsubpos hminus_support
  have hdet : (g*h+1)*(h-1)+1 = h*(g*(h-1)+1) := by
    have h : h-1+1=h := by omega
    nlinarith
  rw [hdet, hright, ← hseed, hleft, Nat.totient_mul hcop, Nat.totient_prime hp]
  have hpred : g*(h-1)+1-1 = g*(h-1) := by omega
  rw [hpred]
  ring

end Erdos1003.TransferGate
