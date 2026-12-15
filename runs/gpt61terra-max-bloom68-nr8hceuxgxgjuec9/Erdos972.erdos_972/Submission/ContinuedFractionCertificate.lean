import Submission.ClosedSlopes

/-!
# Finite continued-fraction cylinder certificate

For every tail `t ∈ (4/11, 3/4)`, the seven displayed fractional-linear
slopes have a prime output at one of the prime inputs 11, 17, 29, or 41.
These are finite certificates, not a proof or disproof of Erdős 972.
The connection to continued-fraction prefixes is explained in the accompanying
`/workspace/erdos972-notes/ContinuedFractionTree.md`.
-/

namespace Erdos972.ContinuedFractionCertificate

open Erdos972.ClosedSlopes

/-- A pair of cross-multiplied inequalities certifies one prime window. -/
theorem fraction_prime_window (t a b c d : ℝ) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime)
    (hd : 0 < c + d * t)
    (hl : (q : ℝ) * (c + d * t) < (a + b * t) * p)
    (hu : (a + b * t) * p < ((q : ℝ) + 1) * (c + d * t)) :
    p ∈ primeSet ((a + b * t) / (c + d * t)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  apply prime_of_window hp hq
  · exact (div_lt_div_iff₀ hpR hd).2 hl
  · exact (div_lt_div_iff₀ hd hpR).2 hu

/-- Prefix `111`: input 41, output 107. -/
theorem row111 {t : ℝ} (hl : (4 : ℝ) / 11 < t) (hu : t < (3 : ℝ) / 4) :
    (41 : ℕ) ∈ primeSet ((8 + 5*t) / (3 + 2*t)) := by
  apply fraction_prime_window t 8 5 3 2 41 107 (by norm_num) (by norm_num)
  · linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- Prefix `112`: input 17, output 43. -/
theorem row112 {t : ℝ} (hl : (4 : ℝ) / 11 < t) (hu : t < (3 : ℝ) / 4) :
    (17 : ℕ) ∈ primeSet ((13 + 5*t) / (5 + 2*t)) := by
  apply fraction_prime_window t 13 5 5 2 17 43 (by norm_num) (by norm_num)
  · linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- Prefix `1211`: input 11, output 29. -/
theorem row1211 {t : ℝ} (hl : (4 : ℝ) / 11 < t) (hu : t < (3 : ℝ) / 4) :
    (11 : ℕ) ∈ primeSet ((19 + 11*t) / (7 + 4*t)) := by
  apply fraction_prime_window t 19 11 7 4 11 29 (by norm_num) (by norm_num)
  · linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- Prefix `1212`: input 29, output 79. -/
theorem row1212 {t : ℝ} (hl : (4 : ℝ) / 11 < t) (_hu : t < (3 : ℝ) / 4) :
    (29 : ℕ) ∈ primeSet ((30 + 11*t) / (11 + 4*t)) := by
  apply fraction_prime_window t 30 11 11 4 29 79 (by norm_num) (by norm_num)
  · linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- Prefix `122`: input 11, output 29. -/
theorem row122 {t : ℝ} (hl : (4 : ℝ) / 11 < t) (_hu : t < (3 : ℝ) / 4) :
    (11 : ℕ) ∈ primeSet ((19 + 8*t) / (7 + 3*t)) := by
  apply fraction_prime_window t 19 8 7 3 11 29 (by norm_num) (by norm_num)
  · linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- Prefix `21`: input 41, output 97. -/
theorem row21 {t : ℝ} (hl : (4 : ℝ) / 11 < t) (hu : t < (3 : ℝ) / 4) :
    (41 : ℕ) ∈ primeSet ((7 + 5*t) / (3 + 2*t)) := by
  apply fraction_prime_window t 7 5 3 2 41 97 (by norm_num) (by norm_num)
  · linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

/-- Prefix `22`: input 17, output 41. -/
theorem row22 {t : ℝ} (hl : (4 : ℝ) / 11 < t) (hu : t < (3 : ℝ) / 4) :
    (17 : ℕ) ∈ primeSet ((12 + 5*t) / (5 + 2*t)) := by
  apply fraction_prime_window t 12 5 5 2 17 41 (by norm_num) (by norm_num)
  · linarith
  · norm_num at *; linarith
  · norm_num at *; linarith

end Erdos972.ContinuedFractionCertificate
