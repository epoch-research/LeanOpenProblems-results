import Submission.ValuationDefs

/-!
# Logarithmic arithmetic for the prime-adic kernel argument

The gcd-normalized pair sum has a positive logarithm and satisfies a triangle inequality.
Factorization identities compare this scale with the signed and absolute prime-wise
logarithmic valuations. All results here are purely arithmetic; no kernel hypotheses
are needed.
-/

namespace Erdos126

noncomputable section

namespace LogArithmeticAux

lemma gcd_dvd_add (a b : ℕ) : Nat.gcd a b ∣ a + b :=
  Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

lemma two_le_normalized_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 ≤ (a + b) / Nat.gcd a b := by
  apply (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left b ha)).mpr
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  omega

lemma normalized_sum_cast (a b : ℕ) :
    (((a + b) / Nat.gcd a b : ℕ) : ℝ) =
      ((a : ℝ) + b) / (Nat.gcd a b : ℝ) := by
  rw [Nat.cast_div_charZero (gcd_dvd_add a b), Nat.cast_add]

/-- The divisibility relation behind the triangle inequality. -/
lemma gcd_mul_gcd_dvd (a b c : ℕ) :
    Nat.gcd a c * Nat.gcd b c ∣ Nat.gcd a b * c := by
  rw [← Nat.gcd_mul_lcm (Nat.gcd a c) (Nat.gcd b c)]
  apply mul_dvd_mul
  · exact Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left a c))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left b c))
  · exact Nat.lcm_dvd (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_right b c)

end LogArithmeticAux

/-- The normalized sum is at least two, including when the two inputs coincide. -/
theorem pairLog_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < pairLog a b := by
  apply Real.log_pos
  exact_mod_cast (show 1 < (a + b) / Nat.gcd a b from
    lt_of_lt_of_le (by decide : 1 < 2) (LogArithmeticAux.two_le_normalized_sum ha hb))

/-- The gcd-normalized pair logarithms satisfy a triangle inequality, with no
smoothness or distinctness assumptions. -/
theorem pairLog_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    pairLog a b ≤ pairLog a c + pairLog b c := by
  have hgab : 0 < (Nat.gcd a b : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left b ha)
  have hgac : 0 < (Nat.gcd a c : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left c ha)
  have hgbc : 0 < (Nat.gcd b c : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left c hb)
  have hprod : (Nat.gcd a c : ℝ) * (Nat.gcd b c : ℝ) ≤
      (Nat.gcd a b : ℝ) * c := by
    exact_mod_cast Nat.le_of_dvd
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left b ha) hc)
      (LogArithmeticAux.gcd_mul_gcd_dvd a b c)
  have hcross : ((a : ℝ) + b) * c ≤ ((a : ℝ) + c) * ((b : ℝ) + c) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b),
      sq_nonneg (c : ℝ)]
  simp only [pairLog, LogArithmeticAux.normalized_sum_cast]
  rw [← Real.log_mul (div_pos (by positivity) hgac).ne'
    (div_pos (by positivity) hgbc).ne']
  apply Real.log_le_log (div_pos (by positivity) hgab)
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ hgab (mul_pos hgac hgbc)).mpr
  calc
    ((a : ℝ) + b) * ((Nat.gcd a c : ℝ) * Nat.gcd b c)
        ≤ ((a : ℝ) + b) * ((Nat.gcd a b : ℝ) * c) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (((a : ℝ) + b) * c) * (Nat.gcd a b : ℝ) := by ring
    _ ≤ (((a : ℝ) + c) * ((b : ℝ) + c)) * (Nat.gcd a b : ℝ) :=
      mul_le_mul_of_nonneg_right hcross hgab.le

namespace LogArithmeticAux

/-- Extending the factorization support by zero terms does not change its logarithmic sum. -/
lemma sum_factorization_log_eq_log {S : Finset ℕ} {n : ℕ}
    (hsupport : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (Finsupp.sum_of_support_subset n.factorization hsupport
    (fun p t => (t : ℝ) * Real.log p) (by simp)).symm

/-- Truncation can only decrease the factorization-log sum. This also holds at zero. -/
lemma sum_factorization_log_le_log (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  calc
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p
        ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ = Real.log n := sum_factorization_log_eq_log Finset.subset_union_right

lemma factorization_log_le_log (p n : ℕ) :
    (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  simpa using sum_factorization_log_le_log {p} n

lemma dist_lt_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.dist a b < a + b := by
  unfold Nat.dist
  omega

end LogArithmeticAux

/-- If the prime factors of the sum are included, the signed valuation-log sum is
strictly negative. The difference need not be supported on the given prime set. -/
theorem pairValuationLog_sum_neg {S : Finset ℕ} {a b : ℕ}
    (_hS : ∀ p ∈ S, p.Prime) (hsupport : (a + b).primeFactors ⊆ S)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∑ p ∈ S, pairValuationLog p a b < 0 := by
  have hdist : 0 < Nat.dist a b := Nat.dist_pos_of_ne hab
  have hlt : Real.log (Nat.dist a b : ℝ) < Real.log ((a + b : ℕ) : ℝ) :=
    Real.log_lt_log (Nat.cast_pos.mpr hdist)
      (Nat.cast_lt.mpr (LogArithmeticAux.dist_lt_add ha hb))
  have hle := LogArithmeticAux.sum_factorization_log_le_log S (Nat.dist a b)
  simp only [pairValuationLog, sub_mul, Finset.sum_sub_distrib]
  rw [LogArithmeticAux.sum_factorization_log_eq_log hsupport]
  linarith

/-- The non-strict version of `pairValuationLog_sum_neg`. -/
theorem pairValuationLog_sum_nonpos {S : Finset ℕ} {a b : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hsupport : (a + b).primeFactors ⊆ S)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∑ p ∈ S, pairValuationLog p a b ≤ 0 :=
  (pairValuationLog_sum_neg hS hsupport ha hb hab).le

namespace LogArithmeticAux

/-- Common nonzero scaling cancels from the difference of valuations. -/
lemma pairValuationLog_mul_right (p x y g : ℕ) (hg : g ≠ 0) (hxy : x ≠ y) :
    pairValuationLog p (x * g) (y * g) = pairValuationLog p x y := by
  have hd : Nat.dist x y ≠ 0 := (Nat.dist_pos_of_ne hxy).ne'
  have hs : x + y ≠ 0 := by omega
  simp only [pairValuationLog, Nat.dist_mul_right, ← add_mul,
    Nat.factorization_mul hd hg, Nat.factorization_mul hs hg,
    Finsupp.add_apply, Nat.cast_add]
  ring

lemma pairLog_coprime_mul (x y g : ℕ) (hxy : x.Coprime y) (hg : 0 < g) :
    pairLog (x * g) (y * g) = Real.log ((x + y : ℕ) : ℝ) := by
  rw [pairLog, Nat.gcd_mul_right, hxy.gcd_eq_one, one_mul, ← add_mul,
    Nat.mul_div_cancel _ hg]

/-- Normalize a positive distinct pair, recording precisely the invariants needed below. -/
lemma exists_coprime_normalization {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x ≠ y ∧
      pairLog a b = Real.log ((x + y : ℕ) : ℝ) ∧
      (∀ p : ℕ, pairValuationLog p a b = pairValuationLog p x y) ∧
      (x + y).primeFactors ⊆ (a + b).primeFactors := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨x, y, hcop, hax, hby⟩ := Nat.exists_coprime a b
  change a = x * g at hax
  change b = y * g at hby
  have hx : 0 < x := Nat.pos_of_mul_pos_right (hax ▸ ha)
  have hy : 0 < y := Nat.pos_of_mul_pos_right (hby ▸ hb)
  have hxy : x ≠ y := by
    intro h
    apply hab
    rw [hax, hby, h]
  refine ⟨x, y, hx, hy, hcop, hxy, ?_, ?_, ?_⟩
  · rw [hax, hby]
    exact pairLog_coprime_mul x y g hcop hg
  · intro p
    rw [hax, hby]
    exact pairValuationLog_mul_right p x y g hg.ne' hxy
  · apply Nat.primeFactors_mono _ (by omega : a + b ≠ 0)
    exact ⟨g, by rw [hax, hby, add_mul]⟩

/-- Before gcd normalization, every absolute local contribution is bounded by log of the sum. -/
lemma abs_pairValuationLog_le_log_sum (p : ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    |pairValuationLog p x y| ≤ Real.log ((x + y : ℕ) : ℝ) := by
  have hdiff := factorization_log_le_log p (Nat.dist x y)
  have hsum := factorization_log_le_log p (x + y)
  have hlog : Real.log (Nat.dist x y : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.dist_pos_of_ne hxy))
      (Nat.cast_le.mpr (dist_lt_add hx hy).le)
  have hdiff_nonneg : 0 ≤ ((Nat.dist x y).factorization p : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have hsum_nonneg : 0 ≤ ((x + y).factorization p : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [pairValuationLog, sub_mul]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end LogArithmeticAux

/-- An individual absolute valuation-log contribution is bounded by the normalized
pair logarithm. There is no requirement that `p` belong to a chosen prime set. -/
theorem abs_pairValuationLog_le_pairLog {p a b : ℕ} (_hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    |pairValuationLog p a b| ≤ pairLog a b := by
  obtain ⟨x, y, hx, hy, _hcop, hxy, hlog, hval, _hsupport⟩ :=
    LogArithmeticAux.exists_coprime_normalization ha hb hab
  rw [hlog, hval p]
  exact LogArithmeticAux.abs_pairValuationLog_le_log_sum p hx hy hxy

namespace LogArithmeticAux

/-- For coprime inputs, the common divisor of their sum and distance divides two. -/
lemma gcd_add_dist_dvd_two {x y : ℕ} (hxy : x.Coprime y) :
    Nat.gcd (x + y) (Nat.dist x y) ∣ 2 := by
  have hs := Nat.gcd_dvd_left (x + y) (Nat.dist x y)
  have hd := Nat.gcd_dvd_right (x + y) (Nat.dist x y)
  have htwice : Nat.gcd (x + y) (Nat.dist x y) ∣ 2 * x ∧
      Nat.gcd (x + y) (Nat.dist x y) ∣ 2 * y := by
    rcases le_total x y with h | h
    · constructor
      · convert Nat.dvd_sub hs hd using 1
        rw [Nat.dist_eq_sub_of_le h]
        omega
      · convert Nat.dvd_add hs hd using 1
        rw [Nat.dist_eq_sub_of_le h]
        omega
    · constructor
      · convert Nat.dvd_add hs hd using 1
        rw [Nat.dist_eq_sub_of_le_right h]
        omega
      · convert Nat.dvd_sub hs hd using 1
        rw [Nat.dist_eq_sub_of_le_right h]
        omega
  simpa only [Nat.gcd_mul_left, hxy.gcd_eq_one, mul_one] using
    Nat.dvd_gcd htwice.1 htwice.2

/-- If the gcd of the reduced sum and distance is two, the sum is even and at least
four: positivity and distinctness exclude the only smaller positive even sum. -/
lemma gcd_add_dist_sq_le_add {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hcop : x.Coprime y) :
    Nat.gcd (x + y) (Nat.dist x y) ^ 2 ≤ x + y := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (gcd_add_dist_dvd_two hcop) with h | h
  · rw [h]
    norm_num
    omega
  · have hd : 2 ∣ x + y := by
      simpa only [h] using Nat.gcd_dvd_left (x + y) (Nat.dist x y)
    have hmod := Nat.mod_eq_zero_of_dvd hd
    rw [h]
    norm_num
    omega

/-- The sum of absolute valuation differences is at least the log of the first
integer after removing the gcd. Only the first integer's prime factors must be included. -/
lemma log_sub_log_gcd_le_sum_abs {S : Finset ℕ} {C D : ℕ}
    (hC : C ≠ 0) (hD : D ≠ 0) (hsupport : C.primeFactors ⊆ S) :
    Real.log C - Real.log (Nat.gcd C D) ≤
      ∑ p ∈ S, |((D.factorization p : ℝ) - (C.factorization p : ℝ)) * Real.log p| := by
  have hgsupport : (Nat.gcd C D).primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.gcd_dvd_left C D) hC).trans hsupport
  calc
    Real.log C - Real.log (Nat.gcd C D) =
        ∑ p ∈ S, ((C.factorization p : ℝ) - ((Nat.gcd C D).factorization p : ℝ)) *
          Real.log p := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [sum_factorization_log_eq_log hsupport, sum_factorization_log_eq_log hgsupport]
    _ ≤ ∑ p ∈ S, |((D.factorization p : ℝ) - (C.factorization p : ℝ)) *
          Real.log p| := by
      apply Finset.sum_le_sum
      intro p _hp
      simp only [Nat.factorization_gcd hC hD, Finsupp.inf_apply, Nat.cast_min]
      rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      rw [← max_sub_min_eq_abs]
      exact sub_le_sub_right (le_max_left _ _) _

/-- A small gcd upgrades the preceding lower bound to the factor-two estimate. -/
lemma log_le_two_sum_abs_factorization {S : Finset ℕ} {C D : ℕ}
    (hC : C ≠ 0) (hD : D ≠ 0) (hsupport : C.primeFactors ⊆ S)
    (hgcd : Nat.gcd C D ^ 2 ≤ C) :
    Real.log C ≤
      2 * ∑ p ∈ S, |((D.factorization p : ℝ) - (C.factorization p : ℝ)) * Real.log p| := by
  have hg : 0 < (Nat.gcd C D : ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left D (Nat.pos_of_ne_zero hC))
  have hlog : 2 * Real.log (Nat.gcd C D) ≤ Real.log C := by
    have hpow : (Nat.gcd C D : ℝ) ^ 2 ≤ (C : ℝ) := by exact_mod_cast hgcd
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (pow_pos hg 2) hpow
  have hlower := log_sub_log_gcd_le_sum_abs hC hD hsupport
  linarith

end LogArithmeticAux

/-- The normalized pair logarithm is controlled by twice the total absolute
valuation-log contribution over any prime set containing the sum's prime factors. -/
theorem pairLog_le_two_sum_abs_pairValuationLog {S : Finset ℕ} {a b : ℕ}
    (_hS : ∀ p ∈ S, p.Prime) (hsupport : (a + b).primeFactors ⊆ S)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    pairLog a b ≤ 2 * ∑ p ∈ S, |pairValuationLog p a b| := by
  obtain ⟨x, y, hx, hy, hcop, hxy, hlog, hval, hsubset⟩ :=
    LogArithmeticAux.exists_coprime_normalization ha hb hab
  rw [hlog]
  simp_rw [hval]
  simpa only [pairValuationLog] using
    LogArithmeticAux.log_le_two_sum_abs_factorization (by omega : x + y ≠ 0)
      (Nat.dist_pos_of_ne hxy).ne' (hsubset.trans hsupport)
      (LogArithmeticAux.gcd_add_dist_sq_le_add hx hy hxy hcop)

end

end Erdos126
