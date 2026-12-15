import Submission.Erdos672AnchorCut
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Tactic

/-!
# Perfect-factorial second term

We study primitive positive progressions whose second term is `(k!)^e`,
`e ≥ 2`.  The product is not any nontrivial perfect power.  The proof uses
Bertrand's postulate and prime valuation arithmetic only.
-/

open scoped BigOperators
namespace Erdos672FactorialSecond

set_option maxHeartbeats 3000000

/-- An integer with every prime valuation divisible by `l` is an `l`th power. -/
theorem exists_power_of_prime_valuations {n l : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p.Prime → l ∣ padicValNat p n) : ∃ z, n = z^l := by
  let z := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / l)
  refine ⟨z, ?_⟩
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / l))^l := by
      apply Finset.prod_congr rfl
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hd : l ∣ n.factorization p := by simpa [Nat.factorization_def _ hprime] using h p hprime
      rw [← pow_mul, Nat.mul_comm, Nat.mul_div_cancel' hd]
    _ = z^l := by simp only [z, Finset.prod_pow]

/-- Two consecutive positive integers do not have a nontrivial perfect-power
product. -/
theorem consecutive_product_not_power {m l z : ℕ} (hm : 1 ≤ m) (hl : 1 < l) :
    m*(m+1) ≠ z^l := by
  intro hpow
  have hcop : m.Coprime (m+1) := by simp [Nat.Coprime]
  have hg : IsUnit (gcd m (m+1)) := by simpa [hcop.gcd_eq_one]
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hg hpow
  have hcop' : (m+1).Coprime m := hcop.symm
  have hg' : IsUnit (gcd (m+1) m) := by simpa [hcop'.gcd_eq_one]
  have hpow' : (m+1)*m = z^l := by simpa [Nat.mul_comm] using hpow
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hg' hpow'
  have hapos : 0 < a := by
    by_contra! h
    have : a=0 := by omega
    subst a
    have hl0 : l ≠ 0 := by omega
    simp [hl0] at ha
    omega
  have ha_le_b : a < b := by
    by_contra! hba
    have hpowle := Nat.pow_le_pow_left hba l
    rw [← hb, ← ha] at hpowle
    omega
  have hAB : a^(l-1) < b^(l-1) := Nat.pow_lt_pow_left ha_le_b (by omega)
  have haP : 0 < a^(l-1) := pow_pos hapos _
  have hmul : (a^(l-1)+1)*(a+1) ≤ b^(l-1)*b :=
    Nat.mul_le_mul (by omega) (by omega)
  have haeq : a^(l-1)*a = m := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l), ← ha]
  have hbeq : b^(l-1)*b = m+1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l), ← hb]
  nlinarith

/-- The usual upper-half prime supplied by Bertrand's postulate. -/
theorem upper_prime_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ p, p.Prime ∧ p ≤ m ∧ m < 2*p := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (m/2) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

/-- For `m ≥ 4` one can choose it strictly below `m`. -/
theorem upper_prime_lt {m : ℕ} (hm : 4 ≤ m) :
    ∃ p, p.Prime ∧ p < m ∧ m < 2*p := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (m/2) (by omega)
  have hlt : p < m := by
    rcases hp.eq_two_or_odd with hp2 | hpodd <;> omega
  exact ⟨p, hp, hlt, by omega⟩

/-- If the prime valuation at a center dominates the valuation of an index
difference, the other term has the same valuation as that difference. -/
theorem off_center_of_distance_lt {n d p i j : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hp : p.Prime) (hpnd : ¬p ∣ d)
    (hij : i ≠ j)
    (hlt : padicValNat p (Nat.dist i j) < padicValNat p (n+j*d)) :
    padicValNat p (n+i*d) = padicValNat p (Nat.dist i j) := by
  let : Fact p.Prime := ⟨hp⟩
  let A : ℚ := ((n+i*d : ℕ) : ℚ)
  let B : ℚ := ((n+j*d : ℕ) : ℚ)
  have hA : A ≠ 0 := by
    dsimp [A]
    exact_mod_cast (show n+i*d ≠ 0 by omega)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast (show n+j*d ≠ 0 by omega)
  have hdiff : A-B ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp [A,B]
    intro h
    have hz : n+i*d = n+j*d := by exact_mod_cast h
    exact hij (Nat.mul_right_cancel hd (Nat.add_left_cancel hz))
  have hvdiff : padicValRat p (A-B) = (padicValNat p (Nat.dist i j) : ℤ) :=
    Erdos672PrimeRows.ap_difference_valuation hp hpnd hij
  have hvlt : padicValRat p (A-B) < padicValRat p B := by
    rw [hvdiff]
    dsimp [B]
    rw [padicValRat.of_nat]
    exact_mod_cast hlt
  have hv := padicValRat.add_eq_of_lt (p := p) (q := A-B) (r := B)
    (by simpa using hA) hdiff hB hvlt
  have heq : A-B+B=A := by ring
  rw [heq, hvdiff] at hv
  dsimp [A] at hv
  rw [padicValRat.of_nat] at hv
  exact_mod_cast hv

/-- A second term with valuation greater than the factorial's valuation
dominates all nonzero index distances for this prime. -/
theorem second_row_of_big_center {n d k p i : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d)
    (hp : p.Prime) (hpk : p ≤ k) (hi : i < k) (hij : i ≠ 1)
    (hbig : padicValNat p k.factorial < padicValNat p (n+1*d)) :
    padicValNat p (n+i*d) = padicValNat p (Nat.dist i 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hfactdv : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
  have hfactpos : 1 ≤ padicValNat p k.factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) hfactdv
  have hpdiv : p ∣ n+1*d := dvd_of_one_le_padicValNat (by omega)
  have hpnd : ¬p ∣ d := Erdos672AnchorCut.prime_not_step_of_term hcop hp hpdiv
  have hdistpos : 0 < Nat.dist i 1 := Nat.dist_pos_of_ne hij
  have hdistle : Nat.dist i 1 ≤ k := by unfold Nat.dist; omega
  have hdistdv : Nat.dist i 1 ∣ k.factorial := Nat.dvd_factorial hdistpos hdistle
  have hdistv : padicValNat p (Nat.dist i 1) ≤ padicValNat p k.factorial := by
    have h := ((Nat.factorization_le_iff_dvd hdistpos.ne' (Nat.factorial_ne_zero _)).mpr hdistdv) p
    simpa only [Nat.factorization_def _ hp] using h
  apply off_center_of_distance_lt hn hd hp hpnd hij
  omega

/-- Exact row off a factorial-power second term. -/
theorem factorial_second_row {n d k e p i : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (_hk : 2 ≤ k)
    (he : 2 ≤ e) (hanchor : n+1*d = k.factorial^e)
    (hp : p.Prime) (hpk : p ≤ k) (hi : i < k) (hij : i ≠ 1) :
    padicValNat p (n+i*d) = padicValNat p (Nat.dist i 1) := by
  let : Fact p.Prime := ⟨hp⟩
  apply second_row_of_big_center hn hd hcop hp hpk hi hij
  have hfactpos : 1 ≤ padicValNat p k.factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _)
      (Nat.dvd_factorial hp.pos hpk)
  rw [hanchor, padicValNat.pow]
  have hmul := Nat.mul_le_mul_right (padicValNat p k.factorial) he
  omega

/-- Factorial valuations as a sum over its factors. -/
theorem factorial_valuation_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    padicValNat p m.factorial = ∑ i ∈ Finset.range m, padicValNat p (i+1) := by
  rw [← Nat.factorization_def _ hp, Nat.factorial_eq_prod_range_add_one,
    Nat.factorization_prod_apply (fun i _ => by omega)]
  simp only [Nat.factorization_def _ hp]

/-- Total valuation when the second term dominates all index distances. -/
theorem second_sum_of_big_center {n d k p : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 2 ≤ k)
    (hp : p.Prime) (hpk : p ≤ k)
    (hbig : padicValNat p k.factorial < padicValNat p (n+1*d)) :
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
      padicValNat p (n+1*d) + padicValNat p (k-2).factorial := by
  have hzero : padicValNat p n = 0 := by
    have h := second_row_of_big_center hn hd hcop hp hpk (i:=0) (by omega) (by omega) hbig
    simpa only [Nat.zero_mul, Nat.add_zero, Nat.dist_zero_left, padicValNat_one_right] using h
  have hs : (∑ i ∈ Finset.range (k-2), padicValNat p (n+(2+i)*d)) =
      ∑ i ∈ Finset.range (k-2), padicValNat p (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := second_row_of_big_center hn hd hcop hp hpk (i:=2+i) (by omega) (by omega) hbig
    have hdist : Nat.dist (2+i) 1 = i+1 := by unfold Nat.dist; omega
    simpa [hdist] using h
  have hsplit : k = 2+(k-2) := by omega
  calc
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
        (∑ i ∈ Finset.range 2, padicValNat p (n+i*d)) +
          (∑ i ∈ Finset.range (k-2), padicValNat p (n+(2+i)*d)) := by
      conv_lhs => rw [hsplit, Finset.sum_range_add]
    _ = padicValNat p (n+1*d) + padicValNat p (k-2).factorial := by
      rw [hs, ← factorial_valuation_sum hp]
      simp [Finset.sum_range_succ, hzero]

/-- Exact total valuation, simultaneously for every prime at most the length. -/
theorem factorial_second_sum {n d k e p : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 2 ≤ k)
    (he : 2 ≤ e) (hanchor : n+1*d = k.factorial^e)
    (hp : p.Prime) (hpk : p ≤ k) :
    (∑ i ∈ Finset.range k, padicValNat p (n+i*d)) =
      e*padicValNat p k.factorial + padicValNat p (k-2).factorial := by
  let : Fact p.Prime := ⟨hp⟩
  have hcent : padicValNat p (n+1*d) = e*padicValNat p k.factorial := by
    rw [hanchor, padicValNat.pow]
  have hbig : padicValNat p k.factorial < padicValNat p (n+1*d) := by
    have hfactpos : 1 ≤ padicValNat p k.factorial :=
      one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _)
        (Nat.dvd_factorial hp.pos hpk)
    rw [hcent]
    have hmul := Nat.mul_le_mul_right (padicValNat p k.factorial) he
    omega
  rw [second_sum_of_big_center hn hd hcop hk hp hpk hbig, hcent]

/-- The factorial split used in the second-anchor identity. -/
theorem factorial_split {k : ℕ} (hk : 2 ≤ k) :
    k.factorial = (k*(k-1)) * (k-2).factorial := by
  have h1 : k = (k-2)+1+1 := by omega
  conv_lhs => rw [h1, Nat.factorial_succ, Nat.factorial_succ]
  have h2 : (k-2)+1+1 = k := by omega
  have h3 : (k-2)+1 = k-1 := by omega
  rw [h2, h3]
  ring

/-- The factorial skeleton `(k!)^e * (k-2)!` has an irreducible
valuation obstruction for every exponent `e`. -/
theorem factorial_skeleton_impossible {k e l : ℕ} (hk : 4 ≤ k) (hl : 1 < l)
    (hsum : ∀ r, r.Prime → r ≤ k →
      l ∣ e*padicValNat r k.factorial + padicValNat r (k-2).factorial) : False := by
  obtain ⟨p, hp, hpk, hpk2⟩ := upper_prime_lt hk
  have hvK : padicValNat p k.factorial = 1 :=
    Erdos672AnchorCut.upper_factorial_valuation hp (by omega) hpk2
  by_cases hend : p = k-1
  · have hvM : padicValNat p (k-2).factorial = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hdiv
      have hle := hp.dvd_factorial.mp hdiv
      omega
    have hediv : l ∣ e := by
      have h := hsum p hp (by omega)
      simpa [hvK, hvM] using h
    obtain ⟨q, hq, hqle, hq2⟩ := upper_prime_le (m:=k-2) (by omega)
    have hqvM : padicValNat q (k-2).factorial = 1 :=
      Erdos672AnchorCut.upper_factorial_valuation hq hqle hq2
    have hqsum := hsum q hq (by omega)
    rw [hqvM] at hqsum
    have heMul : l ∣ e*padicValNat q k.factorial := dvd_mul_of_dvd_left hediv _
    have hone : l ∣ 1 := by
      have h := Nat.dvd_sub hqsum heMul
      simpa using h
    have : l ≤ 1 := Nat.le_of_dvd (by decide) hone
    omega
  · have hple : p ≤ k-2 := by omega
    have hvM : padicValNat p (k-2).factorial = 1 :=
      Erdos672AnchorCut.upper_factorial_valuation hp hple (by omega)
    have hediv : l ∣ e+1 := by
      have h := hsum p hp (by omega)
      simpa [hvK, hvM] using h
    have hfactorval (r : ℕ) (hr : r.Prime) :
        padicValNat r k.factorial =
          padicValNat r (k*(k-1)) + padicValNat r (k-2).factorial := by
      let : Fact r.Prime := ⟨hr⟩
      rw [factorial_split (by omega : 2 ≤ k), padicValNat.mul
        (Nat.mul_ne_zero (by omega) (by omega)) (Nat.factorial_ne_zero _)]
    have hsmall (r : ℕ) (hr : r.Prime) : l ∣ padicValNat r (k*(k-1)) := by
      by_cases hrk : r ≤ k
      · have h := hsum r hr hrk
        have hmult : l ∣ (e+1)*padicValNat r k.factorial := dvd_mul_of_dvd_left hediv _
        have heq : (e+1)*padicValNat r k.factorial =
            (e*padicValNat r k.factorial + padicValNat r (k-2).factorial) +
              padicValNat r (k*(k-1)) := by
          have hh := hfactorval r hr
          nlinarith
        rw [heq] at hmult
        have hh := Nat.dvd_sub hmult h
        simpa using hh
      · have hrgt : k < r := by omega
        have hnd : ¬ r ∣ k*(k-1) := by
          intro hdiv
          rcases hr.dvd_mul.mp hdiv with hdiv | hdiv
          · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < k) hrgt) hdiv
          · exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < k-1) (by omega : k-1 < r)) hdiv
        rw [padicValNat.eq_zero_of_not_dvd hnd]
        exact dvd_zero l
    obtain ⟨x, hx⟩ := exists_power_of_prime_valuations (n:=k*(k-1))
      (Nat.mul_ne_zero (by omega) (by omega)) hsmall
    have hx' : (k-1)*((k-1)+1) = x^l := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mul_comm] using hx
    exact consecutive_product_not_power (by omega) hl hx'

/-- A standalone factorial identity: this skeleton is never a nontrivial
perfect power, for any exponent `e` (including zero). -/
theorem factorial_skeleton_no_power {k e l z : ℕ} (hk : 4 ≤ k) (hl : 1 < l) :
    k.factorial^e * (k-2).factorial ≠ z^l := by
  intro hprod
  apply factorial_skeleton_impossible hk hl
  intro r hr hrk
  let : Fact r.Prime := ⟨hr⟩
  have hv := congrArg (padicValNat r) hprod
  rw [padicValNat.mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.pow, padicValNat.pow] at hv
  exact ⟨padicValNat r z, hv⟩

/-- Even more generally, only the prime valuations of the second term below
the length matter.  They must dominate the factorial's valuations and lie
in one common factorial power class modulo the putative exponent. -/
theorem factorial_residue_second_no_power {n d k e l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k) (hl : 1 < l)
    (hbig : ∀ p, p.Prime → p ≤ k →
      padicValNat p k.factorial < padicValNat p (n+1*d))
    (hclass : ∀ p, p.Prime → p ≤ k →
      ((padicValNat p (n+1*d) : ℕ) : ZMod l) =
        ((e*padicValNat p k.factorial : ℕ) : ZMod l)) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  apply factorial_skeleton_impossible hk hl
  intro r hr hrk
  have h := Erdos672AnchorCut.power_forces_sum_dvd hn hr hprod
  rw [second_sum_of_big_center hn hd hcop (by omega) hr hrk (hbig r hr hrk)] at h
  have hz : ((padicValNat r (n+1*d) + padicValNat r (k-2).factorial : ℕ) : ZMod l) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, hclass r hr hrk] at hz
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add] using hz

/-- Concrete power-class form: an arbitrary `l`th-power multiplier on the
factorial-power second term does not help. -/
theorem factorial_powerclass_second_no_power {n d k e c l z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hc : 0 < c) (hcop : n.Coprime d)
    (hk : 4 ≤ k) (he : 2 ≤ e) (hl : 1 < l)
    (hanchor : n+1*d = k.factorial^e * c^l) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  apply factorial_skeleton_impossible hk hl
  intro r hr hrk
  let : Fact r.Prime := ⟨hr⟩
  have hcent : padicValNat r (n+1*d) =
      e*padicValNat r k.factorial + l*padicValNat r c := by
    rw [hanchor, padicValNat.mul (pow_ne_zero _ (Nat.factorial_ne_zero _))
      (pow_ne_zero _ hc.ne'), padicValNat.pow, padicValNat.pow]
  have hbig : padicValNat r k.factorial < padicValNat r (n+1*d) := by
    have hfactpos : 1 ≤ padicValNat r k.factorial :=
      one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _)
        (Nat.dvd_factorial hr.pos hrk)
    rw [hcent]
    have hmul := Nat.mul_le_mul_right (padicValNat r k.factorial) he
    omega
  have h := Erdos672AnchorCut.power_forces_sum_dvd hn hr hprod
  rw [second_sum_of_big_center hn hd hcop (by omega) hr hrk hbig, hcent] at h
  have h' : l ∣ (e*padicValNat r k.factorial + padicValNat r (k-2).factorial) +
      l*padicValNat r c := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hmul : l ∣ l*padicValNat r c := dvd_mul_right _ _
  have hsub := Nat.dvd_sub h' hmul
  simpa using hsub

/-- For all lengths at least four, a primitive progression whose second term
is a perfect factorial power (exponent at least two) has no nontrivial
perfect-power product. -/
theorem factorial_second_no_power {n d k e : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.Coprime d) (hk : 4 ≤ k)
    (he : 2 ≤ e) (hanchor : n+1*d = k.factorial^e)
    (l : ℕ) (hl : 1 < l) (z : ℕ) :
    (∏ i ∈ Finset.range k, (n+i*d)) ≠ z^l := by
  intro hprod
  apply factorial_skeleton_impossible hk hl
  intro r hr hrk
  have h := Erdos672AnchorCut.power_forces_sum_dvd hn hr hprod
  rwa [factorial_second_sum hn hd hcop (by omega) he hanchor hr hrk] at h

/-- Explicit primitive algebraic family: all permissible choices of the
initial term give a non-power product. -/
theorem factorial_second_family {k e s : ℕ}
    (hk : 4 ≤ k) (he : 2 ≤ e) (hs : 0 < s)
    (hslt : s < k.factorial^e) (hcop : s.Coprime k.factorial)
    (l : ℕ) (hl : 1 < l) (z : ℕ) :
    (∏ i ∈ Finset.range k, (s+i*(k.factorial^e-s))) ≠ z^l := by
  have hcop' : s.Coprime (k.factorial^e-s) :=
    (Nat.coprime_sub_self_right hslt.le).mpr (hcop.pow_right e)
  have hanchor : s+1*(k.factorial^e-s) = k.factorial^e := by omega
  exact factorial_second_no_power hs (by omega) hcop' hk he hanchor l hl z

/-- The corresponding explicit family with an arbitrary perfect-power
multiplier on the anchor, with primitivity stated directly. -/
theorem factorial_powerclass_family {k e s c l z : ℕ}
    (hk : 4 ≤ k) (he : 2 ≤ e) (hl : 1 < l) (hc : 0 < c) (hs : 0 < s)
    (hslt : s < k.factorial^e * c^l) (hcop : s.Coprime (k.factorial^e * c^l)) :
    (∏ i ∈ Finset.range k, (s+i*(k.factorial^e*c^l-s))) ≠ z^l := by
  have hcop' : s.Coprime (k.factorial^e*c^l-s) :=
    (Nat.coprime_sub_self_right hslt.le).mpr hcop
  have hanchor : s+1*(k.factorial^e*c^l-s) = k.factorial^e*c^l := by omega
  exact factorial_powerclass_second_no_power hs (by omega) hc hcop' hk he hl hanchor

/-- The family is not excluded by an exponent-one small prime: every prime
at most the length has its square dividing the full product. -/
theorem factorial_second_prime_squares {n d k e p : ℕ}
    (hk : 2 ≤ k) (he : 2 ≤ e) (hanchor : n+1*d = k.factorial^e)
    (hp : p.Prime) (hpk : p ≤ k) :
    p^2 ∣ ∏ i ∈ Finset.range k, (n+i*d) := by
  let : Fact p.Prime := ⟨hp⟩
  have hfact : p ∣ k.factorial := Nat.dvd_factorial hp.pos hpk
  have hv : 1 ≤ padicValNat p k.factorial :=
    one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) hfact
  have hvcent : 2 ≤ padicValNat p (n+1*d) := by
    rw [hanchor, padicValNat.pow]
    nlinarith
  have hne : n+1*d ≠ 0 := by rw [hanchor]; exact pow_ne_zero _ (Nat.factorial_ne_zero _)
  have hdvd : p^2 ∣ n+1*d := (padicValNat_dvd_iff_le hne).mpr hvcent
  exact hdvd.trans (Finset.dvd_prod_of_mem (fun i => n+i*d) (Finset.mem_range.mpr (by omega)))

#print axioms factorial_skeleton_impossible
#print axioms factorial_skeleton_no_power
#print axioms factorial_residue_second_no_power
#print axioms factorial_powerclass_second_no_power
#print axioms factorial_powerclass_family
#print axioms factorial_second_family
#print axioms factorial_second_prime_squares
#print axioms factorial_second_no_power
#print axioms factorial_second_sum
#print axioms exists_power_of_prime_valuations
#print axioms consecutive_product_not_power

end Erdos672FactorialSecond
