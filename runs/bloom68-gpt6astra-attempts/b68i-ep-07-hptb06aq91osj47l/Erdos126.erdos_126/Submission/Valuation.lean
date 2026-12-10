import Submission.Basic

/-!
# Valuation arithmetic for the Erdős 126 configuration

The signed Cayley ratio has negative total weighted valuation when every prime
factor of the sum is allowed.  Its reduced denominator records exactly the
negative parts of its valuations.  The final local inequality is the
ultrametric inequality applied to the rational Cayley identity.

This module depends only on `Submission.Basic`.
-/

open scoped BigOperators

namespace Erdos126Proof

/-- The valuation difference is the valuation of the rational Cayley ratio,
including the diagonal, where both sides are zero. -/
lemma valuationDiff_eq_padicValRat (p a b : ℕ) (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) :
    valuationDiff p a b = padicValRat p (cayleyRatio a b) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hab : a = b
  · subst b
    simp [valuationDiff, cayleyRatio]
  · have hnum : (a : ℚ) - b ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hab)
    have hden : (a : ℚ) + b ≠ 0 := by positivity
    have hnumval : padicValRat p ((a : ℚ) - b) =
        (padicValInt p ((a : ℤ) - b) : ℤ) := by
      simpa only [Int.cast_sub, Int.cast_natCast] using
        (padicValRat.of_int (p := p) (z := (a : ℤ) - b))
    have hdenval : padicValRat p ((a : ℚ) + b) =
        (padicValNat p (a + b) : ℤ) := by
      rw [← Nat.cast_add, padicValRat.of_nat]
    rw [valuationDiff, if_neg hab, cayleyRatio, padicValRat.div hnum hden,
      hnumval, hdenval]

/-- Arithmetic input (A): the sum of the weighted valuations is strictly
negative off the diagonal.  Only the prime factors of `a + b` must be in `S`. -/
lemma weightedValuation_sum_neg (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (habS : (a + b).primeFactors ⊆ S) :
    (∑ p ∈ S, weightedValuation p a b) < 0 := by
  let n : ℕ := ((a : ℤ) - b).natAbs
  have hn : n ≠ 0 :=
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
  have hsum : a + b ≠ 0 := by omega
  have hlt : n < a + b := by
    have h : |(a : ℤ) - b| < (a : ℤ) + b := by
      rw [abs_lt]
      constructor <;> omega
    have h' : (n : ℤ) < (a + b : ℕ) := by
      simpa only [n, Int.natCast_natAbs, Nat.cast_add] using h
    exact_mod_cast h'
  have heq : (∑ p ∈ S, weightedValuation p a b) =
      ∑ p ∈ S, ((n.factorization p : ℝ) - ((a + b).factorization p : ℝ)) *
        Real.log p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [weightedValuation, valuationDiff, hab, n, padicValInt,
      Nat.factorization_def _ (hS p hp)]
  rw [heq]
  refine lt_of_le_of_lt (valuation_log_sum_le_log_div n (a + b) hn hsum S habS) ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsum' : (0 : ℝ) < a + b := by exact_mod_cast Nat.pos_of_ne_zero hsum
  apply Real.log_neg
  · exact div_pos hn' (by simpa only [Nat.cast_add] using hsum')
  · apply (div_lt_one (by simpa only [Nat.cast_add] using hsum')).mpr
    exact_mod_cast hlt

/-- Reducing the Cayley fraction can only remove factors from its denominator. -/
lemma cayleyRatio_den_dvd_add (a b : ℕ) : (cayleyRatio a b).den ∣ a + b := by
  have h := Rat.den_dvd ((a : ℤ) - b) ((a : ℤ) + b)
  have heq : Rat.divInt ((a : ℤ) - b) ((a : ℤ) + b) = cayleyRatio a b := by
    simp [Rat.divInt_eq_div, cayleyRatio]
  rw [heq] at h
  exact_mod_cast h

/-- The reduced Cayley denominator has no new prime factors. -/
lemma cayleyRatio_den_primeFactors_subset (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (cayleyRatio a b).den.primeFactors ⊆ (a + b).primeFactors :=
  Nat.primeFactors_mono (cayleyRatio_den_dvd_add a b) (by omega)

/-- Coprimality of the reduced numerator and denominator identifies the
negative part of a rational valuation with its denominator valuation. -/
lemma max_neg_padicValRat_eq_den (p : ℕ) (hp : p.Prime) (q : ℚ) :
    max (-padicValRat p q) 0 = (padicValNat p q.den : ℤ) := by
  by_cases hd : p ∣ q.den
  · have hn : ¬p ∣ q.num.natAbs := by
      intro hn
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes q.reduced hn hd)
    simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd hn]
  · simp [padicValRat, padicValNat.eq_zero_of_not_dvd hd]

/-- Natural-number version of the reduced-denominator valuation identity. -/
lemma neg_padicValRat_toNat_eq_den (p : ℕ) (hp : p.Prime) (q : ℚ) :
    (-padicValRat p q).toNat = padicValNat p q.den := by
  have h := max_neg_padicValRat_eq_den p hp q
  rw [← Int.toNat_eq_max] at h
  exact_mod_cast h

/-- A single summand in the denominator logarithm. -/
lemma max_neg_weightedValuation_eq_factorization (p a b : ℕ) (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) :
    max (-weightedValuation p a b) 0 =
      ((cayleyRatio a b).den.factorization p : ℝ) * Real.log p := by
  have h : max (-(padicValRat p (cayleyRatio a b) : ℝ)) 0 =
      (padicValNat p (cayleyRatio a b).den : ℝ) := by
    simpa only [Int.cast_max, Int.cast_neg, Int.cast_zero, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (max_neg_padicValRat_eq_den p hp (cayleyRatio a b))
  rw [weightedValuation, valuationDiff_eq_padicValRat p a b hp ha hb,
    Nat.factorization_def _ hp]
  calc
    max (-((padicValRat p (cayleyRatio a b) : ℝ) * Real.log p)) 0 =
        max (-(padicValRat p (cayleyRatio a b) : ℝ)) 0 * Real.log p := by
      rw [max_mul_of_nonneg _ _ (Real.log_natCast_nonneg p), zero_mul, neg_mul]
    _ = _ := by rw [h]

/-- Arithmetic input (B): the logarithm of the reduced denominator is exactly
the sum of the negative parts of the weighted valuations. -/
lemma denominatorDistance_eq_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (habS : (a + b).primeFactors ⊆ S) :
    denominatorDistance a b = ∑ p ∈ S, max (-weightedValuation p a b) 0 := by
  rw [denominatorDistance, log_nat_eq_sum_over _ S
    ((cayleyRatio_den_primeFactors_subset a b ha hb).trans habS)]
  apply Finset.sum_congr rfl
  intro p hp
  exact (max_neg_weightedValuation_eq_factorization p a b (hS p hp) ha hb).symm

/-- Configuration-compatible form: no prime-support assumption is needed on
the diagonal, since both sides vanish there. -/
lemma denominatorDistance_eq_sum_of_ne (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (habS : a ≠ b → (a + b).primeFactors ⊆ S) :
    denominatorDistance a b = ∑ p ∈ S, max (-weightedValuation p a b) 0 := by
  by_cases hab : a = b
  · subst b
    simp [denominatorDistance, cayleyRatio, weightedValuation, valuationDiff]
  · exact denominatorDistance_eq_sum S hS a b ha hb (habS hab)

/-- A Cayley ratio of distinct positive integers is nonzero. -/
lemma cayleyRatio_ne_zero (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    cayleyRatio a b ≠ 0 := by
  apply div_ne_zero
  · exact sub_ne_zero.mpr (by exact_mod_cast hab)
  · positivity

/-- The Cayley identity with a common first argument. -/
lemma cayleyRatio_between (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cayleyRatio b c = (cayleyRatio a c - cayleyRatio a b) /
      (1 - cayleyRatio a b * cayleyRatio a c) := by
  have hab : (a : ℚ) + b ≠ 0 := by positivity
  have hac : (a : ℚ) + c ≠ 0 := by positivity
  have hbc : (b : ℚ) + c ≠ 0 := by positivity
  have hd_eq : 1 - cayleyRatio a b * cayleyRatio a c =
      2 * (a : ℚ) * (b + c) / (((a : ℚ) + b) * ((a : ℚ) + c)) := by
    unfold cayleyRatio
    field_simp
    ring
  have hd : 1 - cayleyRatio a b * cayleyRatio a c ≠ 0 := by
    rw [hd_eq]
    positivity
  apply (eq_div_iff hd).mpr
  unfold cayleyRatio
  field_simp
  ring

/-- Ultrametric input for the common-first-argument Cayley identity.
The product has negative valuation, so subtracting it from `1` cannot cancel
its lowest-valuation term. -/
lemma padicValRat_cayley_local (p : ℕ) (hp : p.Prime) (q r : ℚ)
    (hq : q ≠ 0) (hr : r ≠ 0) (hqr : r - q ≠ 0)
    (hqneg : padicValRat p q < 0) (hrneg : padicValRat p r < 0) :
    min (-padicValRat p q) (-padicValRat p r) ≤
      padicValRat p ((r - q) / (1 - q * r)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hmul : padicValRat p (q * r) = padicValRat p q + padicValRat p r :=
    padicValRat.mul hq hr
  have hmulneg : padicValRat p (q * r) < 0 := by
    rw [hmul]
    omega
  have hd : 1 - q * r ≠ 0 := by
    intro h
    have heq : q * r = 1 := (sub_eq_zero.mp h).symm
    simp only [heq, padicValRat.one, lt_self_iff_false] at hmulneg
  have hdval : padicValRat p (1 - q * r) = padicValRat p q + padicValRat p r := by
    have h := padicValRat.add_eq_min (p := p) (q := 1) (r := -(q * r))
      (by simpa only [sub_eq_add_neg] using hd) one_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero hq hr))
      (by simpa only [padicValRat.one, padicValRat.neg] using ne_of_gt hmulneg)
    rw [padicValRat.one, padicValRat.neg, min_eq_right hmulneg.le, hmul] at h
    simpa only [sub_eq_add_neg] using h
  have hnval : min (padicValRat p r) (padicValRat p q) ≤ padicValRat p (r - q) := by
    simpa only [padicValRat.neg, sub_eq_add_neg] using
      (padicValRat.min_le_padicValRat_add (p := p) (q := r) (r := -q)
        (by simpa only [sub_eq_add_neg] using hqr))
  rw [padicValRat.div hqr hd, hdval]
  omega

/-- Unweighted local transitivity, valid for every prime, including `2`. -/
lemma valuationDiff_local_trans (p a b c : ℕ) (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habneg : valuationDiff p a b < 0) (hacneg : valuationDiff p a c < 0) :
    min (-valuationDiff p a b) (-valuationDiff p a c) ≤ valuationDiff p b c := by
  have hqr : cayleyRatio a c - cayleyRatio a b ≠ 0 := by
    intro h
    have hz : cayleyRatio b c = 0 := by
      rw [cayleyRatio_between a b c ha hb hc, h, zero_div]
    exact cayleyRatio_ne_zero b c hb hc hbc hz
  rw [valuationDiff_eq_padicValRat p a b hp ha hb] at habneg ⊢
  rw [valuationDiff_eq_padicValRat p a c hp ha hc] at hacneg ⊢
  rw [valuationDiff_eq_padicValRat p b c hp hb hc, cayleyRatio_between a b c ha hb hc]
  exact padicValRat_cayley_local p hp (cayleyRatio a b) (cayleyRatio a c)
    (cayleyRatio_ne_zero a b ha hb hab) (cayleyRatio_ne_zero a c ha hc hac)
    hqr habneg hacneg

/-- Arithmetic input (C): negative edges from a common vertex force a positive
edge between their other endpoints, with the stated quantitative lower bound. -/
lemma weightedValuation_local_trans (p a b c : ℕ) (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habneg : weightedValuation p a b < 0) (hacneg : weightedValuation p a c < 0) :
    min (-weightedValuation p a b) (-weightedValuation p a c) ≤
      weightedValuation p b c := by
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have habval : valuationDiff p a b < 0 := by
    have h : (valuationDiff p a b : ℝ) < 0 :=
      (mul_lt_mul_iff_of_pos_right hlog).mp (by simpa [weightedValuation] using habneg)
    exact_mod_cast h
  have hacval : valuationDiff p a c < 0 := by
    have h : (valuationDiff p a c : ℝ) < 0 :=
      (mul_lt_mul_iff_of_pos_right hlog).mp (by simpa [weightedValuation] using hacneg)
    exact_mod_cast h
  have hval := valuationDiff_local_trans p a b c hp ha hb hc hab hac hbc habval hacval
  have hreal : min (-(valuationDiff p a b : ℝ)) (-(valuationDiff p a c : ℝ)) ≤
      (valuationDiff p b c : ℝ) := by
    exact_mod_cast hval
  calc
    min (-weightedValuation p a b) (-weightedValuation p a c) =
        min (-(valuationDiff p a b : ℝ)) (-(valuationDiff p a c : ℝ)) * Real.log p := by
      rw [min_mul_of_nonneg _ _ hlog.le]
      simp only [weightedValuation, neg_mul]
    _ ≤ (valuationDiff p b c : ℝ) * Real.log p :=
      mul_le_mul_of_nonneg_right hreal hlog.le
    _ = weightedValuation p b c := rfl

end Erdos126Proof
