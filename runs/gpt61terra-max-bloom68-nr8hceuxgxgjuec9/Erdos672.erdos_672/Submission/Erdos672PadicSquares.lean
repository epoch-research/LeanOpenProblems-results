import Submission.Erdos672LocallySquare
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

open Polynomial
open scoped BigOperators

namespace Erdos672PadicSquares

set_option maxHeartbeats 2000000

theorem square_of_hensel_bound {p : ℕ} [Fact p.Prime] (u : ℤ_[p])
    (h : ‖1-u‖ < ‖(2 : ℤ_[p])‖^2) : ∃ z : ℤ_[p], z^2 = u := by
  let F : Polynomial ℤ_[p] := X^2 - C u
  have hval : F.aeval (1 : ℤ_[p]) = 1-u := by simp [F]
  have hder : F.derivative.aeval (1 : ℤ_[p]) = 2 := by simp [F]; norm_num
  have hh : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖^2 := by
    simpa only [hval, hder] using h
  obtain ⟨z, hz, _⟩ := hensels_lemma hh
  refine ⟨z, ?_⟩
  have hz' : z^2-u = 0 := by simpa [F] using hz
  exact sub_eq_zero.mp hz'

theorem square_one_add_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) :
    ∃ z : ℤ_[p], z^2 = 1 + (p : ℤ_[p])*x := by
  have hp : p.Prime := Fact.out
  have hpgt : 2 < p := by
    have hple := hp.two_le
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by norm_num) hpgt)
  have hnorm2 : ‖(2 : ℤ_[p])‖ = 1 := by
    simpa using (PadicInt.norm_natCast_eq_one_iff (p:=p) (n:=2)).mpr hcop
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnormp : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ hpR
  have hxnorm : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  have hmul : ‖(p : ℤ_[p])*x‖ ≤ ‖(p : ℤ_[p])‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg (p : ℤ_[p]), norm_nonneg x]
  apply square_of_hensel_bound
  rw [hnorm2]
  norm_num only [one_pow]
  simpa using lt_of_le_of_lt hmul hnormp

theorem square_one_add_eight (x : ℤ_[2]) : ∃ z : ℤ_[2], z^2 = 1 + (8 : ℤ_[2])*x := by
  let : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hnorm2 : ‖(2 : ℤ_[2])‖ = (1/2 : ℝ) := by
    have h := (PadicInt.norm_p (p:=2))
    norm_num at h ⊢
    exact h
  have hnorm8 : ‖(8 : ℤ_[2])‖ = (1/8 : ℝ) := by
    have h8 : (8 : ℤ_[2]) = (2 : ℤ_[2])^3 := by norm_num
    rw [h8, norm_pow, hnorm2]
    norm_num
  have hxnorm : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  have hmul : ‖(8 : ℤ_[2])*x‖ ≤ (1/8 : ℝ) := by
    rw [norm_mul, hnorm8]
    nlinarith [norm_nonneg x]
  apply square_of_hensel_bound
  rw [hnorm2]
  have hh : ‖(8 : ℤ_[2])*x‖ < (1/2 : ℝ)^2 := by nlinarith
  simpa using hh

/-- The exact CRT progression has a square product in `ℤ_p` for every
prime `p ≤ 200`; this uses the kernel-checked congruences and Hensel's lemma. -/
theorem local_product_square_padicInt (p : ℕ) (hp : p.Prime) [Fact p.Prime] (hpk : p ≤ 200) :
    ∃ z : ℤ_[p], z^2 = (Erdos672LocallySquare.localF : ℤ_[p]) := by
  let F := Erdos672LocallySquare.localF
  let m := Erdos672LocallySquare.localM p
  let a := Erdos672LocallySquare.localA p
  let q := F / p^(m+a)
  have hfac : F = p^m * (1+p^a*q) := by
    have hquot : F = p^m + p^(m+a)*q := by
      have h := (Nat.mod_add_div F (p^(m+a))).symm
      have hrem : F % p^(m+a) = p^m :=
        Erdos672LocallySquare.local_all_congruences p hp hpk
      rw [hrem] at h
      simpa only [q] using h
    rw [hquot, pow_add]
    ring
  obtain ⟨b, hb⟩ : 2 ∣ m := Erdos672LocallySquare.local_m_even p hp
  have hunit : ∃ z : ℤ_[p], z^2 = 1+(p : ℤ_[p])^a*(q : ℤ_[p]) := by
    by_cases h2 : p=2
    · subst p
      have h := square_one_add_eight (q : ℤ_[2])
      have hpow : (2 : ℤ_[2])^3 = 8 := by norm_num
      simpa [a, Erdos672LocallySquare.localA, hpow] using h
    · have h := square_one_add_odd_prime h2 (q : ℤ_[p])
      simpa [a, Erdos672LocallySquare.localA, h2] using h
  obtain ⟨u, hu⟩ := hunit
  have hcast : (F : ℤ_[p]) = (p : ℤ_[p])^m *
      (1+(p : ℤ_[p])^a*(q : ℤ_[p])) := by
    exact_mod_cast hfac
  refine ⟨(p : ℤ_[p])^b * u, ?_⟩
  calc
    ((p : ℤ_[p])^b*u)^2 = (p : ℤ_[p])^(2*b)*u^2 := by
      simp only [mul_pow, ← pow_mul, Nat.mul_comm]
    _ = (F : ℤ_[p]) := by rw [hu, ← hb, ← hcast]

#print axioms square_of_hensel_bound
#print axioms square_one_add_odd_prime
#print axioms square_one_add_eight
#print axioms local_product_square_padicInt

end Erdos672PadicSquares
