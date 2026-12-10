import Submission.SupportObstruction.SixIndices
import Submission.PowerFree
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Dist

/-!
# Uniform prime-support obstruction for square kernels of AP terms

In a positive primitive arithmetic progression of length at least 24, there is
no index `h` such that every prime divisor of the square kernel of term `i`
divides `Nat.dist i h`. In particular this holds for every length at least 25.

No hypothesis about the product being a perfect power is used. This is a
necessary support obstruction, not a proof of the Erdős conjecture.
-/

namespace Erdos672.SupportObstruction

/-- A squarefree natural number divides any number containing all its prime divisors.
The target number may be zero. -/
lemma squarefree_dvd_of_prime_support {a r : ℕ} (ha : Squarefree a)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ r) : a ∣ r := by
  by_cases hr : r = 0
  · simp [hr]
  apply (Nat.factorization_le_iff_dvd ha.ne_zero hr).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpa : p ∣ a
    · exact le_trans (ha.natFactorization_le_one p)
        ((hp.dvd_iff_one_le_factorization hr).mp (hsupp p hp hpa))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime a hp]
    exact Nat.zero_le _

/-- The canonical square kernel of a positive natural number is squarefree. -/
lemma powerFreePart_two_squarefree {m : ℕ} (hm : 0 < m) :
    Squarefree (powerFreePart 2 m) := by
  apply Nat.squarefree_of_factorization_le_one
    (powerFreePart_pos (by decide : 0 < 2) hm).ne'
  intro p
  have := powerFreePart_factorization_lt (by decide : 0 < 2) m p
  omega

/-- Prime support in `r` is enough to make the square kernel a divisor of `r`. -/
lemma powerFreePart_two_dvd_of_prime_support {m r : ℕ} (hm : 0 < m)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ powerFreePart 2 m → p ∣ r) :
    powerFreePart 2 m ∣ r :=
  squarefree_dvd_of_prime_support (powerFreePart_two_squarefree hm) hsupp

/-- Uniform obstruction in terms of arbitrary divisor coefficients.
No squarefreeness of the coefficients is assumed. -/
theorem no_divisor_support_anchor {n d k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hnd : n.Coprime d) (hk : 24 ≤ k) :
    ¬ ∃ h < k, ∀ i < k, ∃ a x : ℕ,
      a ∣ Nat.dist i h ∧ n + i * d = a * x ^ 2 := by
  rintro ⟨h, hh, hcoeff⟩
  have hN : (0 : ℤ) < (n + h * d : ℕ) := by
    exact_mod_cast (show 0 < n + h * d by omega)
  have hcop : Int.gcd (n + h * d : ℕ) (d : ℤ) = 1 := by
    simpa only [Int.gcd_natCast_natCast] using (apTerm_coprime hnd h).gcd_eq_one
  by_cases hright : h + 12 < k
  · apply six_index_obstruction (N := (n + h * d : ℕ)) (D := (d : ℤ)) hN
      (by exact_mod_cast hd.ne') hcop
    · intro r hr
      positivity
    · intro r hr
      have hrle := supportIndices_le_twelve hr
      obtain ⟨a, x, ha, heq⟩ := hcoeff (h + r) (by omega)
      refine ⟨a, x, ?_, ?_⟩
      · have hdist : Nat.dist (h + r) h = r := by unfold Nat.dist; omega
        simpa only [hdist] using ha
      · calc
          ((n + h * d : ℕ) : ℤ) + (r : ℤ) * d = (n + (h + r) * d : ℕ) := by
            push_cast
            ring
          _ = (a : ℤ) * (x : ℤ) ^ 2 := by exact_mod_cast heq
  · have hleft : 12 ≤ h := by omega
    have hterm (r : ℕ) (hr : r ∈ supportIndices) :
        ((n + h * d : ℕ) : ℤ) + (r : ℤ) * -(d : ℤ) = (n + (h - r) * d : ℕ) := by
      have hrh : r ≤ h := le_trans (supportIndices_le_twelve hr) hleft
      push_cast [Nat.cast_sub hrh]
      ring
    apply six_index_obstruction (N := (n + h * d : ℕ)) (D := -(d : ℤ)) hN
      (by exact neg_ne_zero.mpr (by exact_mod_cast hd.ne')) (by simpa using hcop)
    · intro r hr
      rw [hterm r hr]
      exact_mod_cast (show 0 < n + (h - r) * d by omega)
    · intro r hr
      have hrh : r ≤ h := le_trans (supportIndices_le_twelve hr) hleft
      obtain ⟨a, x, ha, heq⟩ := hcoeff (h - r) (by omega)
      refine ⟨a, x, ?_, ?_⟩
      · have hdist : Nat.dist (h - r) h = r := by unfold Nat.dist; omega
        simpa only [hdist] using ha
      · rw [hterm r hr]
        exact_mod_cast heq

/-- Uniform global support obstruction, already valid for length at least 24.
This does not assume a square or perfect-power AP product. -/
theorem no_prime_support_anchor {n d k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hnd : n.Coprime d) (hk : 24 ≤ k) :
    ¬ ∃ h < k, ∀ i < k, ∀ p : ℕ, p.Prime →
      p ∣ powerFreePart 2 (n + i * d) → p ∣ Nat.dist i h := by
  rintro ⟨h, hh, hsupp⟩
  apply no_divisor_support_anchor hn hd hnd hk
  refine ⟨h, hh, ?_⟩
  intro i hi
  exact ⟨powerFreePart 2 (n + i * d), Nat.floorRoot 2 (n + i * d),
    powerFreePart_two_dvd_of_prime_support (by omega) (hsupp i hi),
    eq_powerFreePart_mul_floorRoot_pow 2 (n + i * d)⟩

/-- The requested length-25 endpoint, as a corollary of the stronger bound 24. -/
theorem no_prime_support_anchor_of_length_ge_25 {n d k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d) (hk : 25 ≤ k) :
    ¬ ∃ h < k, ∀ i < k, ∀ p : ℕ, p.Prime →
      p ∣ powerFreePart 2 (n + i * d) → p ∣ Nat.dist i h :=
  no_prime_support_anchor hn hd hnd (by omega)

end Erdos672.SupportObstruction
