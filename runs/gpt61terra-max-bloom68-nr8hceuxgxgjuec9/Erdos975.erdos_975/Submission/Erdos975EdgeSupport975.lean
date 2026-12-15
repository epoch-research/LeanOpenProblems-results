import Submission.Erdos975PrimeCofactor975
import Mathlib

/-!
# Prime quotients for divisors just below the input

These finite and eventual facts are independent of the admitted statement in
`Spec`.  They prove no summatory asymptotic.  In the classified prime-cofactor
case, there is at most one divisor in the top half of the small-divisor range.
For actual admissible higher-degree polynomials, a divisor in that interval
has prime complementary factor exactly when the literal middle band is empty.
-/

open Polynomial Finset Filter
open Erdos975QuadraticTransferGrowth Erdos975MiddlePairingReduction
open Erdos975CutoffSmoothing Erdos975PrimeCofactor975

namespace Erdos975EdgeSupport975

/-- The strict top half of the divisors at most `n`. -/
def upperHalfEdge (m n : ℕ) : Finset ℕ :=
  m.divisors.filter (fun q => q ≤ n ∧ n < 2 * q)

/-- A divisor in `(n/2,n]` of a large-prime times a cofactor at most `n`
must equal the whole small cofactor. -/
theorem prime_cofactor_upper_edge_unique
    (m n p q : ℕ) (hm : 0 < m) (hp : p.Prime)
    (hpm : p ∣ m) (hpn : n < p) (ha : m / p ≤ n)
    (hqm : q ∣ m) (hqn : q ≤ n) (hnear : n < 2 * q) :
    q = m / p := by
  have hqpos : 0 < q := by omega
  have hnot : ¬p ∣ q := Nat.not_dvd_of_pos_of_lt hqpos (lt_of_le_of_lt hqn hpn)
  have hfac : p * (m / p) = m := Nat.mul_div_cancel' hpm
  have hqa : q ∣ m / p :=
    (hp.coprime_iff_not_dvd.mpr hnot).symm.dvd_of_dvd_mul_left
      (by rw [hfac]; exact hqm)
  obtain ⟨b, hb⟩ := hqa
  have hbpos : 0 < b := by
    have hapos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
    rw [hb] at hapos
    exact Nat.pos_of_mul_pos_left hapos
  by_contra hne
  have hbne : b ≠ 1 := by
    intro hb1
    apply hne
    simpa [hb1] using hb.symm
  have hb2 : 2 ≤ b := by omega
  have hbound : 2 * q ≤ q * b := by nlinarith
  rw [← hb] at hbound
  omega

/-- The top-half edge of a prime-cofactor input has at most one element. -/
theorem upperHalfEdge_card_le_one_of_prime_cofactor
    (m n p : ℕ) (hm : 0 < m) (hp : p.Prime)
    (hpm : p ∣ m) (hpn : n < p) (ha : m / p ≤ n) :
    (upperHalfEdge m n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro q hq r hr
  have hq' := Finset.mem_filter.mp hq
  have hr' := Finset.mem_filter.mp hr
  have hqdvd := (Nat.mem_divisors.mp hq'.1).1
  have hrdvd := (Nat.mem_divisors.mp hr'.1).1
  exact (prime_cofactor_upper_edge_unique m n p q hm hp hpm hpn ha
    hqdvd hq'.2.1 hq'.2.2).trans
      (prime_cofactor_upper_edge_unique m n p r hm hp hpm hpn ha
        hrdvd hr'.2.1 hr'.2.2).symm

/-- If `a|m` and the complementary factor `m/a` is a prime larger than
`n`, then the strict middle is empty.  This version takes `a` rather than
the prime as the given divisor. -/
theorem middle_free_of_upper_edge_prime_quotient
    (m n a : ℕ) (hm : 0 < m) (ham : a ∣ m)
    (han : a ≤ n) (hprime : (m / a).Prime) (hlarge : n * n < m) :
    MiddleFree m n := by
  let p := m / a
  have hfac : a * p = m := Nat.mul_div_cancel' ham
  have hpm : p ∣ m := by
    rw [← hfac]
    exact dvd_mul_left p a
  have hpbig : n < p := by
    by_contra hh
    have hp_le : p ≤ n := Nat.le_of_not_gt hh
    have hle : a * p ≤ n * n := Nat.mul_le_mul han hp_le
    rw [hfac] at hle
    omega
  have hquot : m / p = a := by
    rw [← hfac]
    simp [p, hprime.pos]
  apply middle_free_of_prime_cofactor m n p hm hprime hpm
  simpa [hquot] using han

/-- The pointwise edge-primality criterion for the literal real middle band.
This is an exact eventual statement, not a mean-value theorem. -/
theorem eventual_upper_edge_quotient_prime_iff_middle_empty
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ,
      a ∣ value f n → a ≤ n → n < 2 * a →
      ((value f n / a).Prime ↔ realMiddleBand f n = 0) := by
  filter_upwards [eventual_realMiddleBand_eq_zero_iff_prime_cofactor f hdeg hirr hpos,
    Erdos975DiagonalGrowthReduction.eventually_square_lt_value f hdeg hpos]
    with n hclass hlarge
  have hm : 0 < value f n := by omega
  have hsquare : n * n < value f n := by simpa only [pow_two] using hlarge
  intro a ham han hnear
  constructor
  · intro hprime
    have hfree := middle_free_of_upper_edge_prime_quotient (value f n) n a hm
      ham han hprime hsquare
    have hz : middle (value f n) n = 0 :=
      (middle_free_iff_middle_eq_zero (value f n) n hm).mp hfree
    rw [← diagonalMiddle_eq_realMiddleBand f n (by omega)]
    exact hz
  · intro hzero
    obtain ⟨p, hp, hpm, hpn, hsmall⟩ := hclass.mp hzero
    have heq := prime_cofactor_upper_edge_unique (value f n) n p a hm hp hpm
      hpn hsmall ham han hnear
    have hfac : p * (value f n / p) = value f n := Nat.mul_div_cancel' hpm
    have hquot : value f n / a = p := by
      have hsmallpos : 0 < value f n / p :=
        Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
      rw [heq]
      nth_rw 1 [← hfac]
      exact Nat.mul_div_cancel p hsmallpos
    simpa only [hquot] using hp

/-- The empty-middle edge has cardinality at most one for every sufficiently
large input of every polynomial satisfying the specification's hypotheses. -/
theorem eventual_empty_middle_upper_edge_card_le_one
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop,
      realMiddleBand f n = 0 → (upperHalfEdge (value f n) n).card ≤ 1 := by
  filter_upwards [eventual_realMiddleBand_eq_zero_iff_prime_cofactor f hdeg hirr hpos,
    Erdos975DiagonalGrowthReduction.eventually_square_lt_value f hdeg hpos]
    with n hclass hlarge
  intro hzero
  obtain ⟨p, hp, hpm, hpn, ha⟩ := hclass.mp hzero
  exact upperHalfEdge_card_le_one_of_prime_cofactor (value f n) n p
    (by omega) hp hpm hpn ha

/-- The stronger weighted finite statement: any nonnegative natural weight
of the top-half edge is bounded by the weight of the prime cofactor's
small factor.  No monotonicity assumption on the weight is needed. -/
theorem upperHalfEdge_weight_le_of_prime_cofactor
    (m n p : ℕ) (w : ℕ → ℕ) (hm : 0 < m) (hp : p.Prime)
    (hpm : p ∣ m) (hpn : n < p) (ha : m / p ≤ n) :
    (∑ q ∈ upperHalfEdge m n, w q) ≤ w (m / p) := by
  have hsub : upperHalfEdge m n ⊆ {m / p} := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqdvd := (Nat.mem_divisors.mp hq'.1).1
    apply Finset.mem_singleton.mpr
    exact prime_cofactor_upper_edge_unique m n p q hm hp hpm hpn ha
      hqdvd hq'.2.1 hq'.2.2
  calc
    (∑ q ∈ upperHalfEdge m n, w q) ≤ ∑ q ∈ ({m / p} : Finset ℕ), w q :=
      Finset.sum_le_sum_of_subset hsub
    _ = w (m / p) := Finset.sum_singleton w (m / p)

/-- The exact eventual weighted edge-to-cofactor bound, for arbitrary
natural-valued weights.  This statement does not estimate their sums. -/
theorem eventual_empty_middle_upper_edge_weight_le
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) (w : ℕ → ℕ) :
    ∀ᶠ n : ℕ in atTop, realMiddleBand f n = 0 →
      ∃ p : ℕ, p.Prime ∧ p ∣ value f n ∧ n < p ∧ value f n / p ≤ n ∧
        (∑ q ∈ upperHalfEdge (value f n) n, w q) ≤ w (value f n / p) := by
  filter_upwards [eventual_realMiddleBand_eq_zero_iff_prime_cofactor f hdeg hirr hpos,
    Erdos975DiagonalGrowthReduction.eventually_square_lt_value f hdeg hpos]
    with n hclass hlarge
  intro hzero
  obtain ⟨p, hp, hpm, hpn, ha⟩ := hclass.mp hzero
  refine ⟨p, hp, hpm, hpn, ha, ?_⟩
  exact upperHalfEdge_weight_le_of_prime_cofactor (value f n) n p w
    (by omega) hp hpm hpn ha

/-- In particular, two distinct top-half divisors force a nonempty middle. -/
theorem eventual_two_upper_edge_divisors_force_middle
    (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (upperHalfEdge (value f n) n).card →
      0 < realMiddleBand f n := by
  filter_upwards [eventual_empty_middle_upper_edge_card_le_one f hdeg hirr hpos]
    with n hedge htwo
  have hne : realMiddleBand f n ≠ 0 := by
    intro hzero
    have hle := hedge hzero
    omega
  exact Nat.pos_of_ne_zero hne

#print axioms prime_cofactor_upper_edge_unique
#print axioms upperHalfEdge_card_le_one_of_prime_cofactor
#print axioms middle_free_of_upper_edge_prime_quotient
#print axioms eventual_upper_edge_quotient_prime_iff_middle_empty
#print axioms eventual_empty_middle_upper_edge_card_le_one
#print axioms upperHalfEdge_weight_le_of_prime_cofactor
#print axioms eventual_empty_middle_upper_edge_weight_le
#print axioms eventual_two_upper_edge_divisors_force_middle

end Erdos975EdgeSupport975
