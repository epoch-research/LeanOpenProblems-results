import Mathlib

/-!
# A finite two-prime lambda-square sieve certificate

This file proves a finite upper bound, not `OriginalErdos821`. No result from
`Submission` is imported. The weights are arbitrary real numbers on a finite
set of positive integers at most the sieve level, with weight 1 at 1.
The residue count is explicit; no prime-distribution hypothesis is used.
-/

namespace Erdos821.PrimePairCertificate

open Finset

/-- The polynomial whose small prime divisors are removed. -/
def pairPolynomial (a n : ℕ) : ℕ := n * (a * n + 1)

/-- The prime pairs counted in the question, with the inclusive upper endpoint. -/
def primePairs (a N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun q => Nat.Prime q ∧ Nat.Prime (a * q + 1)

def primePairCount (a N : ℕ) : ℕ := (primePairs a N).card

/-- Exact number of polynomial multiples in `[1,N]`. -/
def multipleCount (a N d : ℕ) : ℕ :=
  ((Icc 1 N).filter fun n => d ∣ pairPolynomial a n).card

/-- Explicit roots in the complete residue system `0,...,d-1`. -/
def rootCount (a d : ℕ) : ℕ :=
  ((range d).filter fun r => d ∣ pairPolynomial a r).card

/-- The residue definition agrees with the roots in the finite ring `ZMod d`. -/
theorem rootCount_eq_card_zmod (a d : ℕ) [NeZero d] :
    rootCount a d = Fintype.card {x : ZMod d // x * ((a : ZMod d) * x + 1) = 0} := by
  classical
  rw [rootCount, Fintype.card_subtype]
  apply card_bij (fun (r : ℕ) _ => (r : ZMod d))
  · intro r hr
    simp only [mem_filter, mem_univ, true_and]
    have h : ((pairPolynomial a r : ℕ) : ZMod d) = 0 := by
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp hr).2
    simpa [pairPolynomial] using h
  · intro r hr s hs h
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hr).1),
      ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hs).1)] using this
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa [pairPolynomial, ZMod.natCast_zmod_val] using hx

/-- CRT multiplicativity of the explicit root count. -/
theorem rootCount_mul (a m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    rootCount a (m * n) = rootCount a m * rootCount a n := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  rw [rootCount_eq_card_zmod, rootCount_eq_card_zmod, rootCount_eq_card_zmod]
  let e := ZMod.chineseRemainder h
  have he : ∀ x : ZMod (m * n), x * ((a : ZMod (m * n)) * x + 1) = 0 ↔
      (e x).1 * ((a : ZMod m) * (e x).1 + 1) = 0 ∧
      (e x).2 * ((a : ZMod n) * (e x).2 + 1) = 0 := by
    intro x
    rw [← e.map_eq_zero_iff]
    simp [map_mul, map_add, map_natCast, Prod.ext_iff]
  calc
    _ = Fintype.card {x : ZMod m × ZMod n //
        x.1 * ((a : ZMod m) * x.1 + 1) = 0 ∧
        x.2 * ((a : ZMod n) * x.2 + 1) = 0} :=
      Fintype.card_congr (e.toEquiv.subtypeEquiv he)
    _ = _ := by
      exact (Fintype.card_congr (Equiv.subtypeProdEquivProd
        (p := fun x : ZMod m => x * ((a : ZMod m) * x + 1) = 0)
        (q := fun x : ZMod n => x * ((a : ZMod n) * x + 1) = 0))).trans
        (Fintype.card_prod _ _)

/-- At a prime the polynomial has one root if the prime divides `a`, and two otherwise. -/
theorem rootCount_prime (a p : ℕ) (hp : p.Prime) :
    rootCount a p = if p ∣ a then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  rw [rootCount_eq_card_zmod, Fintype.card_subtype]
  by_cases h : p ∣ a
  · have ha : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have hset : (univ.filter fun x : ZMod p => x * ((a : ZMod p) * x + 1) = 0) =
        {0} := by
      ext x
      simp [ha]
    rw [hset, card_singleton, if_pos h]
  · have ha : (a : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using h
    have hroot : ∀ x : ZMod p,
        x * ((a : ZMod p) * x + 1) = 0 ↔ x = 0 ∨ x = -(a : ZMod p)⁻¹ := by
      intro x
      rw [mul_eq_zero]
      apply or_congr_right
      constructor
      · intro hx
        have hx' : (a : ZMod p) * x = -1 := by linear_combination hx
        calc
          x = (a : ZMod p)⁻¹ * ((a : ZMod p) * x) := by field_simp
          _ = -(a : ZMod p)⁻¹ := by rw [hx']; ring
      · rintro rfl
        simp [ha]
    have hset : (univ.filter fun x : ZMod p => x * ((a : ZMod p) * x + 1) = 0) =
        {0, -(a : ZMod p)⁻¹} := by
      ext x
      simp [hroot]
    rw [hset, if_neg h]
    apply card_pair
    simpa using ha

/-- The explicit root counts as an arithmetic function (zero at modulus zero). -/
def rootCounts (a : ℕ) : ArithmeticFunction ℕ :=
  ⟨rootCount a, by simp [rootCount]⟩

theorem rootCounts_multiplicative (a : ℕ) : (rootCounts a).IsMultiplicative := by
  constructor
  · change rootCount a 1 = 1
    simp [rootCount, pairPolynomial]
  · intro m n h
    change rootCount a (m * n) = rootCount a m * rootCount a n
    by_cases hm : m = 0
    · simp [hm, rootCount]
    by_cases hn : n = 0
    · simp [hn, rootCount]
    exact rootCount_mul a m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) h

/-- In particular, CRT gives the familiar product formula on squarefree moduli. -/
theorem rootCount_squarefree (a d : ℕ) (hd : Squarefree d) :
    rootCount a d = ∏ p ∈ d.primeFactors, if p ∣ a then 1 else 2 := by
  have h := (rootCounts_multiplicative a).prod_primeFactors hd
  change (∏ p ∈ d.primeFactors, rootCount a p) = rootCount a d at h
  rw [← h]
  apply prod_congr rfl
  intro p hp
  exact rootCount_prime a p (Nat.prime_of_mem_primeFactors hp)


/-- A finite divisor sum; weights outside `D` are irrelevant. -/
def divisorWeight (a : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ D, if d ∣ pairPolynomial a n then w d else 0

/-- The coefficient quadratic form, using exact local root densities. -/
noncomputable def quadraticForm (a : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e * ((rootCount a (Nat.lcm d e) : ℝ) / Nat.lcm d e)

/-- An explicit, finite error majorant. -/
noncomputable def errorForm (a : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, |w d * w e| * rootCount a (Nat.lcm d e)

/-- Divisibility of the polynomial is periodic modulo the divisor. -/
theorem polynomial_periodic (a d : ℕ) :
    Function.Periodic (fun n => d ∣ pairPolynomial a n) d := by
  intro n
  apply propext
  simp only [Nat.dvd_iff_mod_eq_zero, pairPolynomial]
  simp [Nat.mul_mod, Nat.add_mod]

/-- Exact block decomposition for any periodic predicate on the naturals. -/
theorem periodic_count_blocks (p : ℕ → Prop) [DecidablePred p] (d k r : ℕ)
    (hp : Function.Periodic p d) :
    Nat.count p (k * d + r) = k * Nat.count p d + Nat.count p r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : (fun n => p (n + d)) = p := funext hp
    rw [Nat.succ_mul, add_assoc, add_comm d r, ← add_assoc, Nat.count_add']
    simp only [heq, ih]
    ring

/-- A full period has the same count after shifting the initial point by one. -/
theorem periodic_count_shift (p : ℕ → Prop) [DecidablePred p] (d : ℕ)
    (hp : Function.Periodic p d) :
    Nat.count (fun n => p (n + 1)) d = Nat.count p d := by
  have h := Nat.count_succ' p d
  rw [Nat.count_succ] at h
  have heq : p d = p 0 := by simpa using hp 0
  simp only [heq] at h
  omega

/-- Changing from `[1,N]` to a shifted half-open range. -/
theorem card_filter_Icc_eq_count (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    ((Icc 1 N).filter p).card = Nat.count (fun n => p (n + 1)) N := by
  rw [Nat.count_eq_card_filter_range]
  apply card_bij (fun n _ => n - 1)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by simpa [Nat.sub_add_cancel hn.1.1] using hn.2⟩
  · intro n hn m hm h
    simp only [mem_filter, mem_Icc] at hn hm
    omega
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    refine ⟨n + 1, ?_, by omega⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hn.2⟩

/-- The exact multiple count consists of full periods plus a partial period. -/
theorem multipleCount_eq_blocks (a N d : ℕ) :
    multipleCount a N d =
      (N / d) * rootCount a d +
        Nat.count (fun n => d ∣ pairPolynomial a (n + 1)) (N % d) := by
  rw [multipleCount, card_filter_Icc_eq_count]
  have hp : Function.Periodic (fun n => d ∣ pairPolynomial a (n + 1)) d := by
    intro n
    simpa [add_assoc, add_comm, add_left_comm] using polynomial_periodic a d (n + 1)
  have h := periodic_count_blocks (fun n => d ∣ pairPolynomial a (n + 1))
    d (N / d) (N % d) hp
  rw [mul_comm (N / d) d, Nat.div_add_mod] at h
  rw [h, periodic_count_shift _ d (polynomial_periodic a d),
    Nat.count_eq_card_filter_range]
  rfl

/-- Uniform root-density error, valid for every positive modulus, not only squarefree ones. -/
theorem multipleCount_error (a N d : ℕ) (hd : 0 < d) :
    |(multipleCount a N d : ℝ) - (N : ℝ) * ((rootCount a d : ℝ) / d)|
      ≤ rootCount a d := by
  let r := Nat.count (fun n => d ∣ pairPolynomial a (n + 1)) (N % d)
  have hr : r ≤ rootCount a d := by
    calc
      r ≤ Nat.count (fun n => d ∣ pairPolynomial a (n + 1)) d :=
        Nat.count_monotone _ (Nat.mod_lt N hd).le
      _ = rootCount a d := by
        rw [periodic_count_shift _ d (polynomial_periodic a d),
          Nat.count_eq_card_filter_range]
        rfl
  have hN : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.div_add_mod N d).symm :
      N = N / d * d + N % d)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hr' : (r : ℝ) ≤ rootCount a d := by exact_mod_cast hr
  have hfrac : (0 : ℝ) ≤ ((N % d : ℕ) : ℝ) * ((rootCount a d : ℝ) / d) := by positivity
  have hfrac' : ((N % d : ℕ) : ℝ) * ((rootCount a d : ℝ) / d) ≤ rootCount a d := by
    calc
      _ ≤ (d : ℝ) * ((rootCount a d : ℝ) / d) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by field_simp
  rw [multipleCount_eq_blocks]
  push_cast
  change |(N / d : ℕ) * (rootCount a d : ℝ) + (r : ℝ) -
    (N : ℝ) * ((rootCount a d : ℝ) / d)| ≤ rootCount a d
  rw [hN]
  have heq : (N / d : ℕ) * (rootCount a d : ℝ) + (r : ℝ) -
      ((N / d : ℕ) * (d : ℝ) + (N % d : ℕ)) * ((rootCount a d : ℝ) / d) =
      (r : ℝ) - ((N % d : ℕ) : ℝ) * ((rootCount a d : ℝ) / d) := by
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ r by positivity]

/-- A prime pair above the level has no nontrivial divisor at most that level. -/
theorem primePair_small_divisor (a z q d : ℕ) (ha : 1 ≤ a)
    (hq : Nat.Prime q) (hp : Nat.Prime (a * q + 1)) (hzq : z < q)
    (hd : d ∈ Icc 1 z) :
    d ∣ pairPolynomial a q ↔ d = 1 := by
  obtain ⟨hd0, hdz⟩ := mem_Icc.mp hd
  have hdq : d < q := lt_of_le_of_lt hdz hzq
  have hdp : d < a * q + 1 := by nlinarith
  have hcop : Nat.Coprime (pairPolynomial a q) d :=
    (Nat.coprime_of_lt_prime (by omega) hdq hq).mul_left
      (Nat.coprime_of_lt_prime (by omega) hdp hp)
  constructor
  · intro h
    exact Nat.eq_one_of_dvd_coprimes hcop h (dvd_refl d)
  · rintro rfl
    exact one_dvd _

/-- Thus every such prime pair has normalized divisor sum exactly one. -/
theorem divisorWeight_eq_one (a z q : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (ha : 1 ≤ a) (hD : D ⊆ Icc 1 z) (h1 : 1 ∈ D) (hw : w 1 = 1)
    (hq : Nat.Prime q) (hp : Nat.Prime (a * q + 1)) (hzq : z < q) :
    divisorWeight a D w q = 1 := by
  unfold divisorWeight
  have heq : ∀ d ∈ D, (if d ∣ pairPolynomial a q then w d else 0) =
      (if d = 1 then w d else 0) := by
    intro d hd
    simp only [primePair_small_divisor a z q d ha hq hp hzq (hD hd)]
  rw [sum_congr rfl heq, sum_ite_eq' D 1 w]
  simp [h1, hw]

/-- Exact expansion of the finite lambda-square sum. -/
theorem sum_divisorWeight_sq (a N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, (divisorWeight a D w n) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * multipleCount a N (Nat.lcm d e) := by
  unfold divisorWeight
  simp_rw [pow_two, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hterm : ∀ n, (if d ∣ pairPolynomial a n then w d else 0) *
      (if e ∣ pairPolynomial a n then w e else 0) =
      if Nat.lcm d e ∣ pairPolynomial a n then w d * w e else 0 := by
    intro n
    simp only [Nat.lcm_dvd_iff]
    split_ifs <;> simp_all
  simp_rw [hterm]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- Prime-pair inclusion in the lambda-square majorant, with the small primes separated. -/
theorem primePairCount_le_square_sum (a N z : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (ha : 1 ≤ a) (hD : D ⊆ Icc 1 z) (h1 : 1 ∈ D) (hw : w 1 = 1) :
    (primePairCount a N : ℝ) ≤ (z : ℝ) +
      ∑ n ∈ Icc 1 N, (divisorWeight a D w n) ^ 2 := by
  have hsmall : (∑ n ∈ Icc 1 N, if n ≤ z then (1 : ℝ) else 0) ≤ z := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : ((Icc 1 N).filter fun n => n ≤ z) ⊆ Icc 1 z := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      exact ⟨hn.1.1, hn.2⟩
    have hcard := card_le_card hsub
    simpa using (show (((Icc 1 N).filter fun n => n ≤ z).card : ℝ) ≤
      ((Icc 1 z).card : ℝ) by exact_mod_cast hcard)
  calc
    (primePairCount a N : ℝ) =
        ∑ n ∈ Icc 1 N, if Nat.Prime n ∧ Nat.Prime (a * n + 1) then 1 else 0 := by
      simp [primePairCount, primePairs]
    _ ≤ ∑ n ∈ Icc 1 N, ((if n ≤ z then 1 else 0) +
        (divisorWeight a D w n) ^ 2) := by
      apply sum_le_sum
      intro n hn
      by_cases hpair : Nat.Prime n ∧ Nat.Prime (a * n + 1)
      · rw [if_pos hpair]
        by_cases hsmall : n ≤ z
        · simp only [if_pos hsmall]
          linarith [sq_nonneg (divisorWeight a D w n)]
        · rw [if_neg hsmall, divisorWeight_eq_one a z n D w ha hD h1 hw
            hpair.1 hpair.2 (by omega)]
          norm_num
      · rw [if_neg hpair]
        positivity
    _ ≤ (z : ℝ) + ∑ n ∈ Icc 1 N, (divisorWeight a D w n) ^ 2 := by
      rw [sum_add_distrib]
      exact add_le_add hsmall le_rfl

/-- The finite two-prime sieve certificate, with arbitrary normalized finite weights.
No parity or squarefreeness assumption is needed. -/
theorem primePairCount_le_certificate (a N z : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (ha : 1 ≤ a) (hD : D ⊆ Icc 1 z) (h1 : 1 ∈ D) (hw : w 1 = 1) :
    (primePairCount a N : ℝ) ≤
      (z : ℝ) + (N : ℝ) * quadraticForm a D w + errorForm a D w := by
  have hbound : ∀ d ∈ D, ∀ e ∈ D,
      w d * w e * (multipleCount a N (Nat.lcm d e) : ℝ) ≤
      (N : ℝ) * (w d * w e * ((rootCount a (Nat.lcm d e) : ℝ) / Nat.lcm d e)) +
        |w d * w e| * rootCount a (Nat.lcm d e) := by
    intro d hd e he
    have hd0 : d ≠ 0 := by have := (mem_Icc.mp (hD hd)).1; omega
    have he0 : e ≠ 0 := by have := (mem_Icc.mp (hD he)).1; omega
    have herr := multipleCount_error a N (Nat.lcm d e)
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0 he0))
    have h := mul_le_mul_of_nonneg_left herr (abs_nonneg (w d * w e))
    rw [← abs_mul] at h
    have h' := (le_abs_self (w d * w e *
        ((multipleCount a N (Nat.lcm d e) : ℝ) -
          (N : ℝ) * ((rootCount a (Nat.lcm d e) : ℝ) / Nat.lcm d e)))).trans h
    nlinarith only [h']
  calc
    (primePairCount a N : ℝ) ≤ (z : ℝ) +
        ∑ n ∈ Icc 1 N, (divisorWeight a D w n) ^ 2 :=
      primePairCount_le_square_sum a N z D w ha hD h1 hw
    _ = (z : ℝ) + ∑ d ∈ D, ∑ e ∈ D,
        w d * w e * multipleCount a N (Nat.lcm d e) := by rw [sum_divisorWeight_sq]
    _ ≤ (z : ℝ) + ∑ d ∈ D, ∑ e ∈ D,
        ((N : ℝ) * (w d * w e * ((rootCount a (Nat.lcm d e) : ℝ) / Nat.lcm d e)) +
          |w d * w e| * rootCount a (Nat.lcm d e)) := by
      exact add_le_add le_rfl (sum_le_sum fun d hd => sum_le_sum fun e he => hbound d hd e he)
    _ = _ := by simp [quadraticForm, errorForm, sum_add_distrib, mul_sum, add_assoc]

/-- Convenient interval-supported version, in particular applicable to every even `a ≥ 2`. -/
theorem primePairCount_le_interval_certificate (a N z : ℕ) (w : ℕ → ℝ)
    (ha : 1 ≤ a) (hz : 1 ≤ z) (hw : w 1 = 1) :
    (primePairCount a N : ℝ) ≤ (z : ℝ) +
      (N : ℝ) * quadraticForm a (Icc 1 z) w + errorForm a (Icc 1 z) w :=
  primePairCount_le_certificate a N z (Icc 1 z) w ha (Subset.refl _)
    (mem_Icc.mpr ⟨le_rfl, hz⟩) hw

/-- Version for genuinely finitely supported weights. Support at zero is excluded by `hD`. -/
theorem primePairCount_le_finsupp_certificate (a N z : ℕ) (w : ℕ →₀ ℝ)
    (ha : 1 ≤ a) (hD : w.support ⊆ Icc 1 z) (hw : w 1 = 1) :
    (primePairCount a N : ℝ) ≤ (z : ℝ) +
      (N : ℝ) * quadraticForm a w.support w + errorForm a w.support w := by
  have h1 : 1 ∈ w.support := Finsupp.mem_support_iff.mpr (by rw [hw]; exact one_ne_zero)
  exact primePairCount_le_certificate a N z w.support w ha hD h1 hw

end Erdos821.PrimePairCertificate
