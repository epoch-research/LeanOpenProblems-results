import Submission.AgentAK_LimCoherence
import Submission.AgentAK_MixedLog

/-!
# Actual mixed collisions in the concrete stage tower

The marked-code equality is converted to a quantitatively close pair of
integer products.  In particular sufficiently close stages are completely
protected.  No assertion about the number of remote collisions is made.
-/

open AgentAK

namespace AgentAKLim

/-- Disjointness of exponentially separated prime bands. -/
theorem primeTop_le_later_bottom (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    primeTop i ≤ primeBottom j := by
  rw [primeTop_eq_pow, primeBottom_eq_pow]
  apply Nat.pow_le_pow_right (by norm_num)
  have hsq := Nat.pow_le_pow_left (show i+1 ≤ j by omega) 4
  have hdiff : primeExponent i+6 ≤ primeExponent j := by
    unfold primeExponent
    have hn2 : 0 ≤ i^2 := Nat.zero_le _
    have hn3 : 0 ≤ i^3 := Nat.zero_le _
    nlinarith [hsq, hn2, hn3]
  omega

theorem realLogLabels_pairwise_disjoint (i j : ℕ) (hij : i < j) :
    Disjoint (realLogLabels i) (realLogLabels j) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have hi' := realLogLabels_spec i p hi
  have hiBand : p ∈ primeBand i := by simpa [realLogLabels, hi'.1] using hi
  have hj' := realLogLabels_spec j p hj
  have hjBand : p ∈ primeBand j := by simpa [realLogLabels, hj'.1] using hj
  have hpTop := (mem_primeBand i p).mp hiBand |>.2.2
  have hpBottom := (mem_primeBand j p).mp hjBand |>.2.1
  have hsep := primeTop_le_later_bottom i j (by omega) hij
  omega

/-- Unique prime factorization, combined with band disjointness, makes the
products of a nontrivial mixed collision different. -/
theorem realLog_mixed_products_ne (i j p q r s : ℕ) (hij : i < j)
    (hp : p ∈ realLogLabels j) (hq : q ∈ realLogLabels j)
    (_hr : r ∈ realLogLabels i) (hs : s ∈ realLogLabels i)
    (hpq : p ≠ q) : p*r ≠ q*s := by
  have hpP := (realLogLabels_spec j p hp).2.1
  have hqP := (realLogLabels_spec j q hq).2.1
  have hsP := (realLogLabels_spec i s hs).2.1
  intro hprod
  have hdiv : p ∣ q*s := hprod ▸ dvd_mul_right p r
  rcases hpP.dvd_mul.mp hdiv with h | h
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp h)
  · have he : p = s := (Nat.prime_dvd_prime_iff_eq hpP hsP).mp h
    have hdis := realLogLabels_pairwise_disjoint i j hij
    have hpi : p ∈ realLogLabels i := by simpa [he] using hs
    exact (Finset.disjoint_left.mp hdis) hpi hp

/-- Every actual mixed-code collision satisfies the indicated deterministic
integer-product gap. The estimate is independent of all phases and any
probabilistic hypothesis. -/
theorem realLog_mixed_collision_product_gap
    (α : ℝ) (i j p q r s : ℕ) (hij : i < j)
    (hp : p ∈ realLogLabels j) (hq : q ∈ realLogLabels j)
    (hr : r ∈ realLogLabels i) (hs : s ∈ realLogLabels i)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32)
    (heq : AgentP.markedCode realRadix (realLogDigit α j p) j +
        AgentP.markedCode realRadix (realLogDigit α i r) i =
      AgentP.markedCode realRadix (realLogDigit α j q) j +
        AgentP.markedCode realRadix (realLogDigit α i s) i) :
    |((p*r : ℕ) : ℝ) - ((q*s : ℕ) : ℝ)| <
      128*((primeTop j : ℝ)*(primeTop i : ℝ))/(realPrecision i : ℝ) := by
  have hp' := realLogLabels_spec j p hp
  have hq' := realLogLabels_spec j q hq
  have hr' := realLogLabels_spec i r hr
  have hs' := realLogLabels_spec i s hs
  have ht : 128 ≤ realPrecision i := by
    change 2^7 ≤ 2^(precisionExponent i)
    apply Nat.pow_le_pow_right (by norm_num)
    have hprec := precisionExponent_ge_twice i
    have hc := Nat.pow_le_pow_left hr'.1 3
    norm_num at hc
    omega
  have hprefix := realLog_mixed_prefix_reflection α i j p q r s hij heq
  exact circular_mixed_product_gap (primeTop j) (primeTop i) (realPrecision i)
    p q r s α hp'.2.1.pos hq'.2.1.pos hr'.2.1.pos hs'.2.1.pos
    hp'.2.2.1 hq'.2.2.1 hr'.2.2.1 hs'.2.2.1
    hp'.2.2.2 hq'.2.2.2 hr'.2.2.2 hs'.2.2.2 halow haup ht hprefix

/-- Two distinct natural integers differ by at least one when viewed in `ℝ`. -/
theorem one_le_abs_nat_difference (a b : ℕ) (hne : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ)-(b : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hh : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]
    linarith
  · have hh : (b : ℝ) + 1 ≤ a := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]
    linarith

/-- Nearby stages whose lower prefix resolves the asymmetric prime product
have no nontrivial mixed collision. This is an unconditional exact
statement, including repeated summands. -/
theorem realLog_nearby_mixed_unique
    (α : ℝ) (i j p q r s : ℕ) (hij : i < j)
    (hp : p ∈ realLogLabels j) (hq : q ∈ realLogLabels j)
    (hr : r ∈ realLogLabels i) (hs : s ∈ realLogLabels i)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32)
    (hprotect : 128*primeTop j*primeTop i ≤ realPrecision i)
    (heq : AgentP.markedCode realRadix (realLogDigit α j p) j +
        AgentP.markedCode realRadix (realLogDigit α i r) i =
      AgentP.markedCode realRadix (realLogDigit α j q) j +
        AgentP.markedCode realRadix (realLogDigit α i s) i) :
    p = q ∧ r = s := by
  have hgap := realLog_mixed_collision_product_gap α i j p q r s hij hp hq hr hs halow haup heq
  have hTpos : (0 : ℝ) < realPrecision i := by unfold realPrecision; positivity
  have hprotectR : (128 : ℝ)*(primeTop j : ℝ)*(primeTop i : ℝ) ≤ realPrecision i := by
    exact_mod_cast hprotect
  have hfrac : (128 : ℝ)*((primeTop j : ℝ)*(primeTop i : ℝ))/(realPrecision i : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hTpos).2
    nlinarith [hprotectR]
  have hpq : p = q := by
    by_contra hne
    have hprod := realLog_mixed_products_ne i j p q r s hij hp hq hr hs hne
    have h1 := one_le_abs_nat_difference (p*r) (q*s) hprod
    linarith
  subst q
  have hecodes : AgentP.markedCode realRadix (realLogDigit α i r) i =
      AgentP.markedCode realRadix (realLogDigit α i s) i := by omega
  have hrs := realLogStage_code_injOn α i halow haup hr hs hecodes
  exact ⟨rfl, hrs⟩

/-- More generally, a nontrivial actual mixed collision can only use a
lower stage whose product-resolution inequality fails. This is a concrete
eligible-stage criterion for collision counting. -/
theorem realLog_mixed_collision_is_eligible
    (α : ℝ) (i j p q r s : ℕ) (hij : i < j)
    (hp : p ∈ realLogLabels j) (hq : q ∈ realLogLabels j)
    (hr : r ∈ realLogLabels i) (hs : s ∈ realLogLabels i)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32)
    (hpq : p ≠ q)
    (heq : AgentP.markedCode realRadix (realLogDigit α j p) j +
        AgentP.markedCode realRadix (realLogDigit α i r) i =
      AgentP.markedCode realRadix (realLogDigit α j q) j +
        AgentP.markedCode realRadix (realLogDigit α i s) i) :
    realPrecision i < 128*primeTop j*primeTop i := by
  by_contra h
  have hh := realLog_nearby_mixed_unique α i j p q r s hij hp hq hr hs halow haup
    (Nat.le_of_not_gt h) heq
  exact hpq hh.1

#print axioms primeTop_le_later_bottom
#print axioms realLogLabels_pairwise_disjoint
#print axioms realLog_mixed_products_ne
#print axioms realLog_mixed_collision_product_gap
#print axioms one_le_abs_nat_difference
#print axioms realLog_nearby_mixed_unique
#print axioms realLog_mixed_collision_is_eligible

end AgentAKLim
