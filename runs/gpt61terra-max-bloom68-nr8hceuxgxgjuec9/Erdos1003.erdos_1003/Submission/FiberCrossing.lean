import FormalConjecturesUtil
import Mathlib.NumberTheory.LucasPrimality

/-!
# A finite sign crossing in one totient fiber

Prime certificates use kernel-reduced Lucas proofs; `product_coprime`,
`predecessor_data`, the totient equalities, and signed gap arithmetic are
kernel checked. The standard group classification and the unbounded
amplification are ordinary mathematics in the research report, not formalized.
This finite example does not prove infinitely many adjacent collisions.
-/

namespace Erdos1003.FiberCrossing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fpow {α : Type} [Monoid α] (a : α) (n : ℕ) : α :=
  if n = 0 then 1 else (fpow a (n/2))^2 * a^(n%2)
termination_by n
decreasing_by omega

private theorem fpow_eq {α : Type} [Monoid α] (a : α) (n : ℕ) : fpow a n = a^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [fpow]
    split
    next h => subst n; simp
    next h =>
      rw [ih (n/2) (by omega), ← pow_mul, ← pow_add]
      congr 1
      omega

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p59 : Nat.Prime 59 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p2311 : Nat.Prime 2311 := by norm_num

private theorem p3499 : Nat.Prime 3499 := by norm_num

private theorem p9011 : Nat.Prime 9011 := by norm_num

private theorem p10847 : Nat.Prime 10847 := by norm_num

private theorem p11131 : Nat.Prime 11131 := by norm_num

private theorem p13399 : Nat.Prime 13399 := by norm_num

private theorem p34511 : Nat.Prime 34511 := by norm_num

private theorem p52259 : Nat.Prime 52259 := by norm_num

private theorem p162691 : Nat.Prime 162691 := by
  apply lucas_primality 162691 (7 : ZMod 162691)
  · rw [← fpow_eq]
    decide +kernel
  · intro q hq hd
    have h : q ∣ 2*3*5*11*17*29 := hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)] at h
    have h' : q=2 ∨ q=3 ∨ q=5 ∨ q=11 ∨ q=17 ∨ q=29 := by tauto
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [← fpow_eq]; decide +kernel)

private theorem p1138831 : Nat.Prime 1138831 := by
  apply lucas_primality 1138831 (12 : ZMod 1138831)
  · rw [← fpow_eq]
    decide +kernel
  · intro q hq hd
    have h : q ∣ 2*3*5*7*11*17*29 := hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)] at h
    have h' : q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=17 ∨ q=29 := by tauto
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [← fpow_eq]; decide +kernel)

private theorem p2081311 : Nat.Prime 2081311 := by
  apply lucas_primality 2081311 (3 : ZMod 2081311)
  · rw [← fpow_eq]
    decide +kernel
  · intro q hq hd
    have h : q ∣ 2*3*5*7*11*17*53 := hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at h
    have h' : q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=17 ∨ q=53 := by tauto
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [← fpow_eq]; decide +kernel)

private theorem p5487091 : Nat.Prime 5487091 := by
  apply lucas_primality 5487091 (3 : ZMod 5487091)
  · rw [← fpow_eq]
    decide +kernel
  · intro q hq hd
    have h : q ∣ 2*3*5*7*17*29*53 := hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at h
    have h' : q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=17 ∨ q=29 ∨ q=53 := by tauto
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [← fpow_eq]; decide +kernel)

private theorem p12071599 : Nat.Prime 12071599 := by
  apply lucas_primality 12071599 (3 : ZMod 12071599)
  · rw [← fpow_eq]
    decide +kernel
  · intro q hq hd
    have h : q ∣ 2*3*7*11*17*29*53 := hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at h
    have h' : q=2 ∨ q=3 ∨ q=7 ∨ q=11 ∨ q=17 ∨ q=29 ∨ q=53 := by tauto
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [← fpow_eq]; decide +kernel)

private theorem p20119331 : Nat.Prime 20119331 := by
  apply lucas_primality 20119331 (18 : ZMod 20119331)
  · rw [← fpow_eq]
    decide +kernel
  · intro q hq hd
    have h : q ∣ 2*5*7*11*17*29*53 := hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at h
    have h' : q=2 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=17 ∨ q=29 ∨ q=53 := by tauto
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [← fpow_eq]; decide +kernel)

private theorem p60357991 : Nat.Prime 60357991 := by
  apply lucas_primality 60357991 (3 : ZMod 60357991)
  · rw [← fpow_eq]
    decide +kernel
  · intro q hq hd
    have h : q ∣ 2*3*5*7*11*17*29*53 := hd
    simp only [hq.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 53)] at h
    have h' : q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=17 ∨ q=29 ∨ q=53 := by tauto
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [← fpow_eq]; decide +kernel)

def m0 : ℕ := 3*60357991
def m1 : ℕ := 7*20119331
def m2 : ℕ := 11*12071599
def m3 : ℕ := 23*5487091
def m4 : ℕ := 59*2081311
def m5 : ℕ := 107*1138831
def m6 : ℕ := 743*162691
def m7 : ℕ := 2311*52259
def m8 : ℕ := 3499*34511
def m9 : ℕ := 9011*13399
def m10 : ℕ := 10847*11131

private theorem phi_m0 : Nat.totient m0 = 120715980 := by
  rw [m0, Nat.totient_mul (by norm_num : Nat.Coprime 3 60357991),
    Nat.totient_prime p3, Nat.totient_prime p60357991]

private theorem phi_m1 : Nat.totient m1 = 120715980 := by
  rw [m1, Nat.totient_mul (by norm_num : Nat.Coprime 7 20119331),
    Nat.totient_prime p7, Nat.totient_prime p20119331]

private theorem phi_m2 : Nat.totient m2 = 120715980 := by
  rw [m2, Nat.totient_mul (by norm_num : Nat.Coprime 11 12071599),
    Nat.totient_prime p11, Nat.totient_prime p12071599]

private theorem phi_m3 : Nat.totient m3 = 120715980 := by
  rw [m3, Nat.totient_mul (by norm_num : Nat.Coprime 23 5487091),
    Nat.totient_prime p23, Nat.totient_prime p5487091]

private theorem phi_m4 : Nat.totient m4 = 120715980 := by
  rw [m4, Nat.totient_mul (by norm_num : Nat.Coprime 59 2081311),
    Nat.totient_prime p59, Nat.totient_prime p2081311]

private theorem phi_m5 : Nat.totient m5 = 120715980 := by
  rw [m5, Nat.totient_mul (by norm_num : Nat.Coprime 107 1138831),
    Nat.totient_prime p107, Nat.totient_prime p1138831]

private theorem phi_m6 : Nat.totient m6 = 120715980 := by
  rw [m6, Nat.totient_mul (by norm_num : Nat.Coprime 743 162691),
    Nat.totient_prime p743, Nat.totient_prime p162691]

private theorem phi_m7 : Nat.totient m7 = 120715980 := by
  rw [m7, Nat.totient_mul (by norm_num : Nat.Coprime 2311 52259),
    Nat.totient_prime p2311, Nat.totient_prime p52259]

private theorem phi_m8 : Nat.totient m8 = 120715980 := by
  rw [m8, Nat.totient_mul (by norm_num : Nat.Coprime 3499 34511),
    Nat.totient_prime p3499, Nat.totient_prime p34511]

private theorem phi_m9 : Nat.totient m9 = 120715980 := by
  rw [m9, Nat.totient_mul (by norm_num : Nat.Coprime 9011 13399),
    Nat.totient_prime p9011, Nat.totient_prime p13399]

private theorem phi_m10 : Nat.totient m10 = 120715980 := by
  rw [m10, Nat.totient_mul (by norm_num : Nat.Coprime 10847 11131),
    Nat.totient_prime p10847, Nat.totient_prime p11131]

/-- Each of the eleven explicitly factored entries lies in the same fiber. -/
theorem all_fiber_totients :
    Nat.totient m0 = 120715980 ∧
    Nat.totient m1 = 120715980 ∧
    Nat.totient m2 = 120715980 ∧
    Nat.totient m3 = 120715980 ∧
    Nat.totient m4 = 120715980 ∧
    Nat.totient m5 = 120715980 ∧
    Nat.totient m6 = 120715980 ∧
    Nat.totient m7 = 120715980 ∧
    Nat.totient m8 = 120715980 ∧
    Nat.totient m9 = 120715980 ∧
    Nat.totient m10 = 120715980 := by
  exact ⟨phi_m0, phi_m1, phi_m2, phi_m3, phi_m4, phi_m5, phi_m6, phi_m7, phi_m8, phi_m9, phi_m10⟩

/-- All eleven entries are pairwise coprime. -/
theorem product_coprime :
    [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10].Pairwise Nat.Coprime := by decide

/-- Exact predecessor gcds and residues; these imply the common group
    `C₂ × C_(120715980/2)` by the standard CRT classification. -/
theorem predecessor_data :
    Nat.gcd (3-1) (60357991-1) = 2 ∧
    (3 : ℕ)%4 = 3 ∧
    (60357991 : ℕ)%4 = 3 ∧
    Nat.gcd (7-1) (20119331-1) = 2 ∧
    (7 : ℕ)%4 = 3 ∧
    (20119331 : ℕ)%4 = 3 ∧
    Nat.gcd (11-1) (12071599-1) = 2 ∧
    (11 : ℕ)%4 = 3 ∧
    (12071599 : ℕ)%4 = 3 ∧
    Nat.gcd (23-1) (5487091-1) = 2 ∧
    (23 : ℕ)%4 = 3 ∧
    (5487091 : ℕ)%4 = 3 ∧
    Nat.gcd (59-1) (2081311-1) = 2 ∧
    (59 : ℕ)%4 = 3 ∧
    (2081311 : ℕ)%4 = 3 ∧
    Nat.gcd (107-1) (1138831-1) = 2 ∧
    (107 : ℕ)%4 = 3 ∧
    (1138831 : ℕ)%4 = 3 ∧
    Nat.gcd (743-1) (162691-1) = 2 ∧
    (743 : ℕ)%4 = 3 ∧
    (162691 : ℕ)%4 = 3 ∧
    Nat.gcd (2311-1) (52259-1) = 2 ∧
    (2311 : ℕ)%4 = 3 ∧
    (52259 : ℕ)%4 = 3 ∧
    Nat.gcd (3499-1) (34511-1) = 2 ∧
    (3499 : ℕ)%4 = 3 ∧
    (34511 : ℕ)%4 = 3 ∧
    Nat.gcd (9011-1) (13399-1) = 2 ∧
    (9011 : ℕ)%4 = 3 ∧
    (13399 : ℕ)%4 = 3 ∧
    Nat.gcd (10847-1) (11131-1) = 2 ∧
    (10847 : ℕ)%4 = 3 ∧
    (11131 : ℕ)%4 = 3 := by decide

def Aplus : ℕ := m4*m6*m7*m8*m9
def Bplus : ℕ := m0*m1*m2*m3*m5
def Aminus : ℕ := m5*m6*m7*m8*m9
def Bminus : ℕ := m0*m1*m2*m3*m4

private theorem phi_Aplus : Nat.totient Aplus = 120715980^5 := by
  have h4 : Nat.Coprime (m4*m6*m7*m8) m9 := by norm_num [m4, m6, m7, m8, m9, Nat.Coprime]
  have h3 : Nat.Coprime (m4*m6*m7) m8 := by norm_num [m4, m6, m7, m8, m9, Nat.Coprime]
  have h2 : Nat.Coprime (m4*m6) m7 := by norm_num [m4, m6, m7, m8, m9, Nat.Coprime]
  have h1 : Nat.Coprime (m4) m6 := by norm_num [m4, m6, m7, m8, m9, Nat.Coprime]
  rw [Aplus, Nat.totient_mul h4, Nat.totient_mul h3, Nat.totient_mul h2, Nat.totient_mul h1,
    phi_m4, phi_m6, phi_m7, phi_m8, phi_m9]; norm_num

private theorem phi_Bplus : Nat.totient Bplus = 120715980^5 := by
  have h4 : Nat.Coprime (m0*m1*m2*m3) m5 := by norm_num [m0, m1, m2, m3, m5, Nat.Coprime]
  have h3 : Nat.Coprime (m0*m1*m2) m3 := by norm_num [m0, m1, m2, m3, m5, Nat.Coprime]
  have h2 : Nat.Coprime (m0*m1) m2 := by norm_num [m0, m1, m2, m3, m5, Nat.Coprime]
  have h1 : Nat.Coprime (m0) m1 := by norm_num [m0, m1, m2, m3, m5, Nat.Coprime]
  rw [Bplus, Nat.totient_mul h4, Nat.totient_mul h3, Nat.totient_mul h2, Nat.totient_mul h1,
    phi_m0, phi_m1, phi_m2, phi_m3, phi_m5]; norm_num

private theorem phi_Aminus : Nat.totient Aminus = 120715980^5 := by
  have h4 : Nat.Coprime (m5*m6*m7*m8) m9 := by norm_num [m5, m6, m7, m8, m9, Nat.Coprime]
  have h3 : Nat.Coprime (m5*m6*m7) m8 := by norm_num [m5, m6, m7, m8, m9, Nat.Coprime]
  have h2 : Nat.Coprime (m5*m6) m7 := by norm_num [m5, m6, m7, m8, m9, Nat.Coprime]
  have h1 : Nat.Coprime (m5) m6 := by norm_num [m5, m6, m7, m8, m9, Nat.Coprime]
  rw [Aminus, Nat.totient_mul h4, Nat.totient_mul h3, Nat.totient_mul h2, Nat.totient_mul h1,
    phi_m5, phi_m6, phi_m7, phi_m8, phi_m9]; norm_num

private theorem phi_Bminus : Nat.totient Bminus = 120715980^5 := by
  have h4 : Nat.Coprime (m0*m1*m2*m3) m4 := by norm_num [m0, m1, m2, m3, m4, Nat.Coprime]
  have h3 : Nat.Coprime (m0*m1*m2) m3 := by norm_num [m0, m1, m2, m3, m4, Nat.Coprime]
  have h2 : Nat.Coprime (m0*m1) m2 := by norm_num [m0, m1, m2, m3, m4, Nat.Coprime]
  have h1 : Nat.Coprime (m0) m1 := by norm_num [m0, m1, m2, m3, m4, Nat.Coprime]
  rw [Bminus, Nat.totient_mul h4, Nat.totient_mul h3, Nat.totient_mul h2, Nat.totient_mul h1,
    phi_m0, phi_m1, phi_m2, phi_m3, phi_m4]; norm_num

/-- Both unequal product pairs have exactly the same totient. -/
theorem crossing_totients :
    Nat.totient (2*Aplus) = 120715980^5 ∧
    Nat.totient Bplus = 120715980^5 ∧
    Nat.totient (2*Aminus) = 120715980^5 ∧
    Nat.totient Bminus = 120715980^5 := by
  refine ⟨?_, phi_Bplus, ?_, phi_Bminus⟩
  · have h : Nat.Coprime 2 Aplus := by norm_num [Aplus, m4, m6, m7, m8, m9, Nat.Coprime]
    rw [Nat.totient_mul h, Nat.totient_two, phi_Aplus]; norm_num
  · have h : Nat.Coprime 2 Aminus := by norm_num [Aminus, m5, m6, m7, m8, m9, Nat.Coprime]
    rw [Nat.totient_mul h, Nat.totient_two, phi_Aminus]; norm_num

/-- Exact positive/negative signed gaps, residues, and clean products. -/
theorem crossing_arithmetic :
    2*Aplus = Bplus + 197153916200482695903868450366066208677 ∧
    Bminus = 2*Aminus + 606785870687004028242900199144010442875 ∧
    (197153916200482695903868450366066208677 : ℕ)%12 = 1 ∧ (606785870687004028242900199144010442875 : ℕ)%12 = 11 ∧
    Nat.Coprime (2*Aplus) Bplus ∧ Nat.Coprime (2*Aminus) Bminus := by
  norm_num [Aplus, Bplus, Aminus, Bminus, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, Nat.Coprime]

/-- Margin needed when multiplying the eleven entries by fresh near-neutral blocks. -/
theorem crossing_robustness :
    Bplus*1000000^10 < 2*Aplus*999999^10 ∧
    2*Aminus*1000000^10 < Bminus*999999^10 := by
  norm_num [Aplus, Bplus, Aminus, Bminus, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9]

end Erdos1003.FiberCrossing

#print axioms Erdos1003.FiberCrossing.all_fiber_totients
#print axioms Erdos1003.FiberCrossing.product_coprime
#print axioms Erdos1003.FiberCrossing.predecessor_data
#print axioms Erdos1003.FiberCrossing.crossing_totients
#print axioms Erdos1003.FiberCrossing.crossing_arithmetic
#print axioms Erdos1003.FiberCrossing.crossing_robustness
