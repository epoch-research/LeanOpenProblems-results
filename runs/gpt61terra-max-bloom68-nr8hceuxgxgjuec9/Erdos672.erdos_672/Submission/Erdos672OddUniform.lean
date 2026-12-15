import Mathlib

/-!
# Algebraic cores for the odd-exponent investigation

No part of this file imports the specification or assumes its conjecture.
The exponent equation and the no-three-powers inputs are explicit hypotheses.
The Diophantine and global-geometry theorems in the accompanying report are
not claimed to be formalized here.
-/

open scoped BigOperators

namespace Erdos672OddUniform

def apProd (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i*d)

/-- Exact scaling of an arithmetic progression's full product. -/
theorem apProd_scale (m n d k : ℕ) :
    apProd (m*n) (m*d) k = m^k * apProd n d k := by
  unfold apProd
  have heq : (fun i : ℕ => m*n + i*(m*d)) = (fun i => m*(n+i*d)) := by
    funext i
    ring
  simp_rw [heq, Finset.prod_mul_distrib]
  simp

/-- If `k*e + 1 = l*t`, scaling any AP by its product to the power `e`
produces an exact l-th-power product. Coprimality is not claimed. -/
theorem algebraic_scaled_family (n d k e l t : ℕ)
    (h : k*e + 1 = l*t) :
    apProd ((apProd n d k)^e*n) ((apProd n d k)^e*d) k =
      ((apProd n d k)^t)^l := by
  rw [apProd_scale]
  calc
    (apProd n d k ^ e) ^ k * apProd n d k =
        (apProd n d k) ^ (e*k+1) := by rw [pow_succ, pow_mul]
    _ = (apProd n d k) ^ (l*t) := by rw [Nat.mul_comm e k, h]
    _ = ((apProd n d k)^t)^l := by rw [Nat.mul_comm l t, pow_mul]

/-- The construction's common gcd is exactly the scale when the original
start and step are coprime. -/
theorem scaled_gcd (m n d : ℕ) (h : Nat.Coprime n d) :
    Nat.gcd (m*n) (m*d) = m := by
  rw [Nat.gcd_mul_left, h.gcd_eq_one, mul_one]

/-- One concrete positive four-term cube-product AP after nonprimitive scaling. -/
theorem explicit_nonprimitive_four :
    apProd 576 576 4 = 13824^3 ∧ Nat.gcd 576 576 = 576 := by
  norm_num [apProd, Finset.prod_range_succ]

/-- The signed cube-profile in the report is not a positive AP. -/
theorem signed_mixed_cubic_point :
    (9 : ℤ) = 9*(1 : ℤ)^3 ∧
    9+(-5 : ℤ) = 4*(1 : ℤ)^3 ∧
    9+2*(-5 : ℤ) = (-1 : ℤ)^3 ∧
    9+3*(-5 : ℤ) = 6*(-1 : ℤ)^3 ∧
    (9 : ℤ)*4*(-1)*(-6) = 6^3 ∧
    Nat.gcd 9 5 = 1 := by
  norm_num

/-- The key exceptional parity pattern in a hypothetical cube-product
three-term AP gives three signed cubes in AP. -/
theorem cubic_parity_reduction (a b c : ℚ)
    (h : 2*a^3 + 4*c^3 = 2*b^3) :
    (-a)^3 + b^3 = 2*c^3 := by
  nlinarith [h]

/-- The exceptional parity pattern is incompatible with the no-three-cubes
hypothesis. This makes the external number-theoretic input explicit. -/
theorem no_positive_cubic_parity_pattern
    (a b c : ℚ) (ha : 0 < a) (_hb : 0 < b) (hc : 0 < c)
    (h : 2*a^3 + 4*c^3 = 2*b^3)
    (hno : ∀ x y z : ℚ, x^3 + z^3 = 2*y^3 →
       (x = y ∧ y = z) ∨ (y = 0 ∧ x = -z)) : False := by
  have hAP := cubic_parity_reduction a b c h
  rcases hno (-a) c b hAP with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · linarith
  · linarith

/-- Three selected two-factor products form an AP, with positive increment
for positive inputs. -/
theorem pair_group_identity (n d : ℚ) :
    (n*(n+9*d)) + ((n+5*d)*(n+12*d)) =
      2*((n+3*d)*(n+10*d)) ∧
    (n+3*d)*(n+10*d) - n*(n+9*d) = 4*n*d+30*d^2 := by
  constructor <;> ring

/-- The two algebraic identities behind the all-odd-exponent common-anchor
argument. The corresponding index offsets have identical pair products. -/
theorem centered_pair_identities (t d : ℚ) :
    ((t-4*d)*(t+d)) + ((t-d)*(t+4*d)) =
      2*((t-2*d)*(t+2*d)) ∧
    ((t-2*d)*(t+2*d)) - ((t-4*d)*(t+d)) = 3*t*d ∧
    ((t+9*d)*(t+10*d)) + ((t+5*d)*(t+18*d)) =
      2*((t+6*d)*(t+15*d)) ∧
    ((t+6*d)*(t+15*d)) - ((t+9*d)*(t+10*d)) = 2*t*d := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- A nonconstant positive AP of three positive rationals cannot have one
common l-th-power class, provided the no-three-powers theorem is supplied
as an explicit hypothesis. This lemma does not assert that theorem itself. -/
theorem no_common_class_in_positive_group_AP
    (G₀ G₁ G₂ C x₀ x₁ x₂ : ℚ) (l : ℕ)
    (hC : 0 < C) (hpos : 0 < G₀) (hstep : G₀ < G₁)
    (hAP : G₀ + G₂ = 2*G₁)
    (h₀ : G₀ = C*x₀^l) (h₁ : G₁ = C*x₁^l) (h₂ : G₂ = C*x₂^l)
    (hno : ∀ a b c : ℚ, 0 < a^l → a^l < b^l →
      a^l + c^l = 2*b^l → False) : False := by
  have ha : 0 < x₀^l := by nlinarith [h₀]
  have hab : x₀^l < x₁^l := by nlinarith [h₀, h₁]
  have heq : x₀^l + x₂^l = 2*x₁^l := by nlinarith [h₀, h₁, h₂]
  exact hno x₀ x₁ x₂ ha hab heq

/-- Polynomial identity underlying the degree-three isogeny example in the
report. It checks the curve equation, not the degree or the elliptic-curve
interpretation. -/
theorem cubic_isogeny_polynomial_identity (x y : ℚ) :
    y^2*(x^3-8)^2 - ((x^3+4)^3-27*x^6) =
      (x^3-8)^2*(y^2-x^3-1) := by
  ring

/-- Given the split-prime divisor supplied by a cyclotomic argument, it
must divide either the step or the difference of the indices. The divisor's
existence is an explicit hypothesis, not an axiom of this file. -/
theorem split_prime_in_step_or_index_gap
    (ell x y h d : ℕ)
    (hAP : x^ell + h*d = y^ell)
    (hsplit : ∃ p, p.Prime ∧ p % ell = 1 ∧ p ∣ y^ell - x^ell) :
    (∃ p, p.Prime ∧ p % ell = 1 ∧ p ∣ d) ∨
      (∃ p, p.Prime ∧ p % ell = 1 ∧ p ∣ h) := by
  obtain ⟨p, hp, hc, hd⟩ := hsplit
  have heq : y^ell - x^ell = h*d := by omega
  rw [heq] at hd
  rcases hp.dvd_mul.mp hd with hg | hd
  · exact Or.inr ⟨p, hp, hc, hg⟩
  · exact Or.inl ⟨p, hp, hc, hd⟩

/-- A prime congruent to 1 modulo an odd prime ell is at least 2*ell+1. -/
theorem split_prime_lower_bound
    (ell p : ℕ) (he : ell.Prime) (ho : Odd ell)
    (hp : p.Prime) (hc : p % ell = 1) :
    2*ell + 1 ≤ p := by
  have he3 : 3 ≤ ell := by
    have he2 := he.two_le
    obtain ⟨a, ha⟩ := ho
    omega
  have hp_ne : p ≠ 2 := by
    intro h
    subst p
    have hm : 2 % ell = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hpo : Odd p := hp.odd_of_ne_two hp_ne
  have heq : p = ell*(p/ell)+1 := by
    have hm := Nat.mod_add_div p ell
    omega
  have hq : 2 ≤ p/ell := by
    by_contra hn
    have hq' : p/ell = 0 ∨ p/ell = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hn))
    rcases hq' with h0 | h1
    · simp [h0] at heq
      have hp2 := hp.two_le
      omega
    · simp [h1] at heq
      obtain ⟨a, ha⟩ := ho
      obtain ⟨b, hb⟩ := hpo
      omega
  have hmul := Nat.mul_le_mul_left ell hq
  omega

/-- Conditional index-gap deduction; the split-prime existence for a
power difference remains an explicit arithmetic input. -/
theorem power_gap_of_no_split_prime
    (ell x y h d : ℕ) (he : ell.Prime) (ho : Odd ell) (hh : 0 < h)
    (hAP : x^ell + h*d = y^ell)
    (hno : ∀ p, p.Prime → p % ell = 1 → ¬p ∣ d)
    (hsplit : ∃ p, p.Prime ∧ p % ell = 1 ∧ p ∣ y^ell - x^ell) :
    2*ell + 1 ≤ h := by
  rcases split_prime_in_step_or_index_gap ell x y h d hAP hsplit with
    ⟨p, hp, hc, hd⟩ | ⟨p, hp, hc, hg⟩
  · exact False.elim (hno p hp hc hd)
  · exact le_trans (split_prime_lower_bound ell p he ho hp hc) (Nat.le_of_dvd hh hg)

#print axioms apProd_scale
#print axioms algebraic_scaled_family
#print axioms scaled_gcd
#print axioms explicit_nonprimitive_four
#print axioms signed_mixed_cubic_point
#print axioms cubic_parity_reduction
#print axioms no_positive_cubic_parity_pattern
#print axioms pair_group_identity
#print axioms centered_pair_identities
#print axioms no_common_class_in_positive_group_AP
#print axioms cubic_isogeny_polynomial_identity
#print axioms split_prime_in_step_or_index_gap
#print axioms split_prime_lower_bound
#print axioms power_gap_of_no_split_prime

end Erdos672OddUniform
