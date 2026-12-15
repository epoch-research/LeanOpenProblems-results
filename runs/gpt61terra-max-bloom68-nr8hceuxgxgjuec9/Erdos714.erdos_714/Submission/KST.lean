import FormalConjecturesUtil
import Submission.KSTPolynomial

/-!
# Kővári–Sós–Turán upper bound

This is an independent proof of the upper bound for the exact extremal number
in Erdős problem 714; the conjecture itself concerns a lower bound.  We derive
the real-power result from the kernel-checked finite star count and polynomial
inequality in the two companion files.  Neither `Submission.Spec` nor any of
its admitted statements is imported.
-/

open Finset SimpleGraph

namespace Erdos714KST

/-- Extract an `s`-th root from the natural polynomial KST inequality.
    This numerical lemma also covers `n = 0` and `t = 1`. -/
theorem polynomial_to_real (n m s t : ℕ) (hs : 1 ≤ s)
    (hpoly : (2*m - n*(s-1))^s ≤ (t-1) * n^(2*s-1)) :
    2*(m : ℝ) ≤ ((t-1 : ℕ) : ℝ) ^ (1/(s : ℝ)) *
        (n : ℝ) ^ ((2 : ℝ) - 1/(s : ℝ)) +
      (n : ℝ) * ((s-1 : ℕ) : ℝ) := by
  let a : ℕ := 2*m - n*(s-1)
  let α : ℝ := 2 - 1/(s : ℝ)
  let q : ℝ := ((t-1 : ℕ) : ℝ)
  have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsne : (s : ℝ) ≠ 0 := ne_of_gt hspos
  have hsne_nat : s ≠ 0 := by omega
  have hα : α * (s : ℝ) = ((2*s-1 : ℕ) : ℝ) := by
    have hsub : 1 ≤ 2*s := by omega
    rw [Nat.cast_sub (R := ℝ) hsub]
    push_cast
    dsimp [α]
    field_simp
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqroot : (q ^ (1/(s : ℝ)))^s = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    have h : (1 : ℝ) / (s : ℝ) * (s : ℝ) = 1 := by field_simp
    rw [h, Real.rpow_one]
  have hnroot : (((n : ℝ)^α)^s) = (n : ℝ)^(2*s-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), hα,
      Real.rpow_natCast]
  have hBnonneg : 0 ≤ q ^ (1/(s : ℝ)) * (n : ℝ)^α :=
    mul_nonneg (Real.rpow_nonneg hq _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hcast : (a : ℝ)^s ≤ q * (n : ℝ)^(2*s-1) := by
    dsimp [a, q]
    exact_mod_cast hpoly
  have hroot : (a : ℝ) ≤ q ^ (1/(s : ℝ)) * (n : ℝ)^α := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg a) hBnonneg hsne_nat).mp
    rw [mul_pow, hqroot, hnroot]
    exact hcast
  have hsum : 2*m ≤ a + n*(s-1) := by dsimp [a]; omega
  have hsum' : 2*(m : ℝ) ≤ (a : ℝ) + (n : ℝ)*((s-1 : ℕ) : ℝ) := by
    exact_mod_cast hsum
  dsimp [q, α] at hroot
  linarith

/-- The standard KST bound with its explicit leading coefficient and linear
    correction, for the exact unbalanced `K_{s,t}` extremal number. -/
theorem extremal_kst_real (n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    2 * (extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ≤
      ((t-1 : ℕ) : ℝ) ^ (1/(s : ℝ)) * (n : ℝ)^((2 : ℝ) - 1/(s : ℝ)) +
        (n : ℝ) * ((s-1 : ℕ) : ℝ) := by
  exact polynomial_to_real n _ s t hs (extremal_kst_polynomial n s t hs ht)

/-- The KST estimate in its familiar form, with the leading coefficient
    `(t-1)^(1/s)/2` and the additive correction `(s-1)*n/2`. -/
theorem extremal_kst_classical (n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) ≤
      (1/2 : ℝ) * (((t-1 : ℕ) : ℝ) ^ (1/(s : ℝ))) *
        (n : ℝ)^((2 : ℝ) - 1/(s : ℝ)) +
      (1/2 : ℝ) * ((s-1 : ℕ) : ℝ) * (n : ℝ) := by
  have h := extremal_kst_real n s t hs ht
  linarith

/-- Combining the classical leading term and correction yields a uniform
    constant valid for every `n ≥ 1` in the balanced case. -/
theorem balanced_kst_uniform (r n : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) ≤
      ((((r-1 : ℕ) : ℝ) ^ (1/(r : ℝ)) + ((r-1 : ℕ) : ℝ)) / 2) *
        (n : ℝ)^((2 : ℝ) - 1/(r : ℝ)) := by
  let q : ℝ := ((r-1 : ℕ) : ℝ)
  let α : ℝ := 2 - 1/(r : ℝ)
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : 0 < (r : ℝ) := by linarith
  have hfrac : 1 / (r : ℝ) ≤ 1 := (div_le_one hrpos).2 hr1
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnα : (n : ℝ) ≤ (n : ℝ)^α := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ)^α := Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp [α]; linarith)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hlinear : (n : ℝ) * q ≤ q * (n : ℝ)^α := by
    have h := mul_le_mul_of_nonneg_left hnα hq
    nlinarith only [h]
  have hkst := extremal_kst_real n r r hr hr
  change 2 * (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) ≤
    q ^ (1/(r : ℝ)) * (n : ℝ)^α + (n : ℝ)*q at hkst
  change (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) ≤
    ((q ^ (1/(r : ℝ)) + q) / 2) * (n : ℝ)^α
  nlinarith only [hkst, hlinear]

/-- In the balanced case, the simple explicit constant `r-1` works for every
    `n ≥ 1` and `r ≥ 2`. -/
theorem balanced_kst_explicit (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) ≤
      (((r-1 : ℕ) : ℝ)) * (n : ℝ)^((2 : ℝ) - 1/(r : ℝ)) := by
  let q : ℝ := ((r-1 : ℕ) : ℝ)
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hrpos : 0 < (r : ℝ) := by linarith
  have hq1 : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 1 ≤ r-1 by omega)
  have hfrac : 1 / (r : ℝ) ≤ 1 := (div_le_one hrpos).2 hr1
  have hqpow : q ^ (1/(r : ℝ)) ≤ q := by
    calc
      q ^ (1/(r : ℝ)) ≤ q ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq1 hfrac
      _ = q := Real.rpow_one q
  have hcoeff : (q ^ (1/(r : ℝ)) + q) / 2 ≤ q := by linarith
  calc
    (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)
        ≤ ((q ^ (1/(r : ℝ)) + q) / 2) * (n : ℝ)^((2 : ℝ) - 1/(r : ℝ)) :=
          balanced_kst_uniform r n (by omega) hn
    _ ≤ q * (n : ℝ)^((2 : ℝ) - 1/(r : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The exact-exponent upper estimate corresponding to the unconditional
    `K₂,₂` lower bound. -/
theorem kst_r2 (n : ℕ) (hn : 1 ≤ n) :
    (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) ≤
      (n : ℝ)^(3/2 : ℝ) := by
  have h := balanced_kst_explicit 2 n (by norm_num) hn
  norm_num at h ⊢
  exact h

/-- The exact-exponent upper estimate corresponding to the unconditional
    `K₃,₃` lower bound. -/
theorem kst_r3 (n : ℕ) (hn : 1 ≤ n) :
    (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ≤
      2 * (n : ℝ)^(5/3 : ℝ) := by
  have h := balanced_kst_explicit 3 n (by norm_num) hn
  norm_num at h ⊢
  exact h

/-- Kővári–Sós–Turán for the exact balanced extremal number, uniformly for
    every `n ≥ 1`.  This is an upper bound, not the conjectured lower bound. -/
theorem kst_upper_bound :
    ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ) ≤
        C * (n : ℝ)^((2 : ℝ) - 1/(r : ℝ)) := by
  intro r hr
  refine ⟨((r-1 : ℕ) : ℝ), ?_, ?_⟩
  · exact_mod_cast (show 0 < r-1 by omega)
  · intro n hn
    exact balanced_kst_explicit r n hr hn

#print axioms polynomial_to_real
#print axioms extremal_kst_real
#print axioms extremal_kst_classical
#print axioms balanced_kst_uniform
#print axioms balanced_kst_explicit
#print axioms kst_r2
#print axioms kst_r3
#print axioms kst_upper_bound

end Erdos714KST
