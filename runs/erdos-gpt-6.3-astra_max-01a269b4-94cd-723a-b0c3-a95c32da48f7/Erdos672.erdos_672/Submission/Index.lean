import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite indexing of the progression, and reduction to prime exponents. -/

namespace Erdos672

open Finset

/-- Product in the order in which the progression is generated. -/
def apProd (n d k : ℕ) := ∏ i ∈ range k, (n + i * d)

variable {k l n d : ℕ}

theorem prod_of_isAP {s : Finset ℕ} (hd : 0 < d) (hs : Set.IsAPOfLengthWith s k n d) :
    ∏ i ∈ s, i = apProd n d k := by
  have he : s = (range k).image (fun i => n + i * d) := by
    ext x
    change x ∈ (s : Set ℕ) ↔ _
    rw [hs.eq]
    simp
  rw [he, prod_image]
  · rfl
  · intro i _ j _ h
    exact Nat.mul_right_cancel hd (Nat.add_left_cancel h)

/-- The property to prove after reduction to prime powers. -/
def PrimeObstruction (k p : ℕ) : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d → n.Coprime d → ∀ q : ℕ, apProd n d k ≠ q ^ p

theorem prime_reduction {s : Finset ℕ}
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ l → PrimeObstruction k p)
    (hl : 1 < l) (hn : 0 < n) (hd : 0 < d) (hco : n.gcd d = 1)
    (hs : Set.IsAPOfLengthWith s k n d) (q : ℕ) : ∏ i ∈ s, i ≠ q ^ l := by
  obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd hl.ne'
  have ho := h p hp hpl n d hn hd hco
  obtain ⟨m, hm⟩ := hpl
  rw [prod_of_isAP hd hs, hm, mul_comm p m, pow_mul]
  exact ho (q ^ m)

theorem apProd_four (n d : ℕ) :
    apProd n d 4 = n * (n + d) * (n + 2 * d) * (n + 3 * d) := by
  simp [apProd, prod_range_succ]

end Erdos672
