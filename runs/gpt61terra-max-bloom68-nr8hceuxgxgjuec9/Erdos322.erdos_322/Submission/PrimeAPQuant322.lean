import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
# Quantitative primes in an arithmetic progression

An independent ingredient for possible work on Erdős 322.  This file does
not claim to prove Erdős 322.  The analytic input is the simple pole of the
von Mangoldt L-series in a reduced residue class, as developed in Mathlib.
-/

open scoped LSeries.notation
open Complex LSeries
open ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace PrimeAPQuant322

variable {q : ℕ} [NeZero q] {a : ZMod q}

noncomputable def term (a : ZMod q) (x : ℝ) (n : ℕ) : ℝ :=
  residueClass a n / (n : ℝ) ^ x

noncomputable def series (a : ZMod q) (x : ℝ) : ℝ := ∑' n, term a x n

lemma term_nonneg (a : ZMod q) (x : ℝ) (n : ℕ) : 0 ≤ term a x n := by
  unfold term
  positivity [residueClass_nonneg a n]

lemma summable_term (a : ZMod q) {x : ℝ} (hx : 1 < x) :
    Summable (term a x) := by
  exact summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| by exact_mod_cast hx

/-- The real L-series is the regular auxiliary function plus its principal part. -/
theorem series_eq_aux (ha : IsUnit a) {x : ℝ} (hx : 1 < x) :
    series a x = (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x - 1) := by
  unfold series term
  refine ofReal_injective ?_
  simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
    ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real ha hx,
    eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx), sub_add_cancel,
    LSeries, LSeries.term]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
  · rfl

/-- Uniform upper and lower bounds for the L-series near its simple pole. -/
theorem series_two_sided (ha : IsUnit a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x ∈ Set.Ioc 1 2 →
      (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ series a x ∧
      series a x ≤ (q.totient : ℝ)⁻¹ / (x - 1) + C := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun ⦃x⦄ _ ↦ trivial) |>.comp continuous_ofReal.continuousOn (fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1)
  obtain ⟨C₁, hC₁⟩ := bddAbove_def.mp <| IsCompact.bddAbove_image isCompact_Icc hcont
  obtain ⟨C₂, hC₂⟩ := LSeries_residueClass_lower_bound ha
  refine ⟨max 0 (max C₁ C₂), le_max_left _ _, ?_⟩
  intro x hx
  have hC₁' : (LFunctionResidueClassAux a x).re ≤ C₁ :=
    hC₁ _ (Set.mem_image_of_mem _ (Set.mem_Icc_of_Ioc hx))
  have hC₁le : C₁ ≤ max 0 (max C₁ C₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂le : C₂ ≤ max 0 (max C₁ C₂) := (le_max_right _ _).trans (le_max_right _ _)
  have hlo := hC₂ hx
  change (q.totient : ℝ)⁻¹ / (x - 1) - C₂ ≤ series a x at hlo
  constructor
  · linarith
  · rw [series_eq_aux ha hx.1]
    linarith

end PrimeAPQuant322

namespace PrimeAPQuant322

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- Increasing the exponent decreases every nonnegative Dirichlet-series term. -/
theorem term_antitone (a : ZMod q) {x y : ℝ} (hxy : x ≤ y) (n : ℕ) :
    term a y n ≤ term a x n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [term]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left (residueClass_nonneg a n)
    (Real.rpow_pos_of_pos hnpos _) (Real.rpow_le_rpow_of_exponent_le hnone hxy)

/-- For `n ≤ 2^m`, passing to the exponent `1 + 1/m` loses at most a factor of two. -/
theorem small_term_le (a : ZMod q) {m n : ℕ} (hm : 0 < m) (hn : n ≤ 2 ^ m)
    {x : ℝ} (hx : 1 ≤ x) :
    term a x n ≤ 2 * term a (1 + (m : ℝ)⁻¹) n := by
  rcases n.eq_zero_or_pos with rfl | hnposN
  · simp [term]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposN
  have hroot : (n : ℝ) ^ (m : ℝ)⁻¹ ≤ 2 := by
    apply (Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg n) (by norm_num) hmpos).2
    rw [Real.rpow_natCast]
    exact_mod_cast hn
  have hrootpos : 0 < (n : ℝ) ^ (m : ℝ)⁻¹ := Real.rpow_pos_of_pos hnpos _
  have hR : 0 ≤ residueClass a n := residueClass_nonneg a n
  have hRroot : residueClass a n * (n : ℝ) ^ (m : ℝ)⁻¹ ≤ 2 * residueClass a n := by
    nlinarith [mul_le_mul_of_nonneg_left hroot hR]
  calc
    term a x n ≤ term a 1 n := term_antitone a hx n
    _ = residueClass a n / (n : ℝ) := by simp [term]
    _ = (residueClass a n * (n : ℝ) ^ (m : ℝ)⁻¹) /
        ((n : ℝ) * (n : ℝ) ^ (m : ℝ)⁻¹) := by
          rw [mul_div_mul_right _ _ (ne_of_gt hrootpos)]
    _ ≤ (2 * residueClass a n) / ((n : ℝ) * (n : ℝ) ^ (m : ℝ)⁻¹) :=
        div_le_div_of_nonneg_right hRroot (by positivity)
    _ = 2 * term a (1 + (m : ℝ)⁻¹) n := by
        rw [term, Real.rpow_add hnpos, Real.rpow_one]
        ring

/-- For `n ≥ 2^(24m)`, passing from exponent `1 + 1/(4m)` to
`1 + 1/(8m)` gains a factor of at least eight. -/
theorem large_term_le (a : ZMod q) {m n : ℕ} (hm : 0 < m)
    (hn : 2 ^ (24 * m) ≤ n) :
    term a (1 + (4 * (m : ℝ))⁻¹) n ≤
      (1 / 8 : ℝ) * term a (1 + (8 * (m : ℝ))⁻¹) n := by
  have hnposN : 0 < n := (pow_pos (by norm_num : 0 < (2 : ℕ)) _).trans_le hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hnposN
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : (8 : ℕ) ^ (8 * m) = 2 ^ (24 * m) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    congr 1
    omega
  have hroot : (8 : ℝ) ≤ (n : ℝ) ^ (8 * (m : ℝ))⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) (Nat.cast_nonneg n) (by positivity)).2
    have hcast : (8 : ℝ) ^ (8 * (m : ℝ)) = (((8 : ℕ) ^ (8 * m)) : ℝ) := by
      rw [show 8 * (m : ℝ) = ((8 * m : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
      norm_cast
    rw [hcast]
    have hn8 : (8 : ℕ) ^ (8 * m) ≤ n := by simpa only [hpow] using hn
    exact_mod_cast hn8
  have hrootpos : 0 < (n : ℝ) ^ (8 * (m : ℝ))⁻¹ := Real.rpow_pos_of_pos hnpos _
  have hR : 0 ≤ residueClass a n := residueClass_nonneg a n
  have hRroot : residueClass a n / (n : ℝ) ^ (8 * (m : ℝ))⁻¹ ≤
      residueClass a n / 8 := by
    rw [div_le_div_iff₀ hrootpos (by norm_num : (0 : ℝ) < 8)]
    nlinarith [mul_le_mul_of_nonneg_left hroot hR]
  have he : (1 : ℝ) + (4 * (m : ℝ))⁻¹ =
      (1 + (8 * (m : ℝ))⁻¹) + (8 * (m : ℝ))⁻¹ := by
    field_simp
    <;> ring
  calc
    term a (1 + (4 * (m : ℝ))⁻¹) n =
        (residueClass a n / (n : ℝ) ^ (8 * (m : ℝ))⁻¹) /
          ((n : ℝ) ^ (1 + (8 * (m : ℝ))⁻¹)) := by
      rw [term, he, Real.rpow_add hnpos]
      ring
    _ ≤ (residueClass a n / 8) / ((n : ℝ) ^ (1 + (8 * (m : ℝ))⁻¹)) :=
      div_le_div_of_nonneg_right hRroot (by positivity)
    _ = (1 / 8 : ℝ) * term a (1 + (8 * (m : ℝ))⁻¹) n := by
      unfold term
      ring

end PrimeAPQuant322

namespace PrimeAPQuant322

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- The prime predicate in the specified residue class. -/
def primeClass (a : ZMod q) (n : ℕ) : Prop := n.Prime ∧ (n : ZMod q) = a

noncomputable instance (a : ZMod q) : DecidablePred (primeClass a) := Classical.decPred _

noncomputable def nonprimeTerm (a : ZMod q) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n) / n

lemma nonprimeTerm_nonneg (a : ZMod q) (n : ℕ) : 0 ≤ nonprimeTerm a n := by
  unfold nonprimeTerm
  split_ifs <;> positivity [residueClass_nonneg a n]

lemma summable_nonprimeTerm (a : ZMod q) : Summable (nonprimeTerm a) :=
  summable_residueClass_non_primes_div a

noncomputable def primeWeight (a : ZMod q) (X : ℕ) (K : ℝ) (n : ℕ) : ℝ :=
  if n < X + 1 ∧ primeClass a n then K else 0

lemma primeWeight_nonneg (a : ZMod q) {X : ℕ} {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    0 ≤ primeWeight a X K n := by
  unfold primeWeight
  split_ifs <;> positivity

lemma summable_primeWeight (a : ZMod q) (X : ℕ) (K : ℝ) :
    Summable (primeWeight a X K) := by
  classical
  apply summable_of_hasFiniteSupport
  apply (Finset.finite_toSet (Finset.range (X + 1))).subset
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra! h
  have hzero : primeWeight a X K n = 0 := by simp [primeWeight, Nat.not_lt.mpr h]
  exact hn hzero

/-- A finite constant weight sums to the number of primes in the class. -/
lemma tsum_primeWeight (a : ZMod q) (X : ℕ) (K : ℝ) :
    (∑' n, primeWeight a X K n) = K * (Nat.count (primeClass a) (X + 1) : ℝ) := by
  classical
  rw [tsum_eq_sum (s := Finset.range (X + 1))]
  · rw [Nat.count_eq_card_filter_range]
    calc
      _ = ∑ n ∈ Finset.range (X + 1), if primeClass a n then K else 0 := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn' : n < X + 1 := Finset.mem_range.mp hn
        simp [primeWeight, hn']
      _ = (↑{n ∈ Finset.range (X + 1) | primeClass a n}.card : ℝ) * K := by
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ = _ := mul_comm _ _
  · intro n hn
    have h : ¬ n < X + 1 := by simpa only [Finset.mem_range] using hn
    simp [primeWeight, h]

/-- In the middle range, every prime contributes at most `24m / 2^m`. -/
lemma middle_prime_term_le (a : ZMod q) {m n : ℕ} (hm : 0 < m)
    (hnlo : 2 ^ m ≤ n) (hnhi : n ≤ 2 ^ (24 * m)) (hp : n.Prime) :
    term a (1 + (4 * (m : ℝ))⁻¹) n ≤ 24 * (m : ℝ) / (2 : ℝ) ^ m := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hp.pos
  have hlo : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast hnlo
  have hhi : (n : ℝ) ≤ (2 : ℝ) ^ (24 * m) := by exact_mod_cast hnhi
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (n : ℝ) ≤ 24 * (m : ℝ) := by
    calc
      Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (24 * m)) := Real.log_le_log hnpos hhi
      _ = ((24 * m : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ = 24 * (m : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ 24 * (m : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ 24 * (m : ℝ) by positivity)
  have hR : residueClass a n ≤ Real.log n := by
    simpa [vonMangoldt_apply_prime hp] using residueClass_le a n
  calc
    term a (1 + (4 * (m : ℝ))⁻¹) n ≤ term a 1 n :=
      term_antitone a (le_add_of_nonneg_right (inv_nonneg.mpr (by positivity))) n
    _ = residueClass a n / (n : ℝ) := by simp [term]
    _ ≤ Real.log (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hR (by positivity)
    _ ≤ 24 * (m : ℝ) / (2 : ℝ) ^ m :=
      div_le_div₀ (by positivity) hlog (by positivity) hlo

/-- Pointwise decomposition into small terms, large terms, non-prime powers,
    and finitely many primes in the required class. -/
lemma term_three_ranges (a : ZMod q) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    term a (1 + (4 * (m : ℝ))⁻¹) n ≤
      2 * term a (1 + (m : ℝ)⁻¹) n +
      (1 / 8 : ℝ) * term a (1 + (8 * (m : ℝ))⁻¹) n +
      nonprimeTerm a n + primeWeight a (2 ^ (24 * m)) (24 * (m : ℝ) / (2 : ℝ) ^ m) n := by
  have hs := term_nonneg a (1 + (m : ℝ)⁻¹) n
  have ht := term_nonneg a (1 + (8 * (m : ℝ))⁻¹) n
  have hnp := nonprimeTerm_nonneg a n
  have hw := primeWeight_nonneg a (X := 2 ^ (24 * m)) (by positivity : 0 ≤ 24 * (m : ℝ) / (2 : ℝ) ^ m) n
  by_cases hsmall : n ≤ 2 ^ m
  · have h := small_term_le a hm hsmall (show (1 : ℝ) ≤ 1 + (4 * (m : ℝ))⁻¹ by
      have : 0 ≤ (4 * (m : ℝ))⁻¹ := by positivity
      linarith)
    linarith
  by_cases hlarge : 2 ^ (24 * m) ≤ n
  · have h := large_term_le a hm hlarge
    linarith
  have hnlo : 2 ^ m ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hsmall)
  have hnhi : n ≤ 2 ^ (24 * m) := Nat.le_of_lt (Nat.lt_of_not_ge hlarge)
  by_cases hp : n.Prime
  · by_cases ha : (n : ZMod q) = a
    · have h := middle_prime_term_le a hm hnlo hnhi hp
      have hw' : primeWeight a (2 ^ (24 * m)) (24 * (m : ℝ) / (2 : ℝ) ^ m) n =
          24 * (m : ℝ) / (2 : ℝ) ^ m := by
        simp [primeWeight, primeClass, hp, ha, Nat.lt_succ_of_le hnhi]
      linarith
    · have hz : term a (1 + (4 * (m : ℝ))⁻¹) n = 0 := by
        simp [term, residueClass, ha]
      linarith
  · have h := term_antitone a (show (1 : ℝ) ≤ 1 + (4 * (m : ℝ))⁻¹ by
      have : 0 ≤ (4 * (m : ℝ))⁻¹ := by positivity
      linarith) n
    have h' : term a (1 + (4 * (m : ℝ))⁻¹) n ≤ nonprimeTerm a n := by
      simpa [nonprimeTerm, hp, term] using h
    linarith

/-- The series is bounded by the two tails, a convergent prime-power error,
    and a weighted count of the primes in the class. -/
theorem series_three_ranges (a : ZMod q) {m : ℕ} (hm : 0 < m) :
    series a (1 + (4 * (m : ℝ))⁻¹) ≤
      2 * series a (1 + (m : ℝ)⁻¹) +
      (1 / 8 : ℝ) * series a (1 + (8 * (m : ℝ))⁻¹) +
      (∑' n, nonprimeTerm a n) +
      (24 * (m : ℝ) / (2 : ℝ) ^ m) *
        (Nat.count (primeClass a) (2 ^ (24 * m) + 1) : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hs := summable_term a (show (1 : ℝ) < 1 + (m : ℝ)⁻¹ by
    have : 0 < (m : ℝ)⁻¹ := by positivity
    linarith)
  have ht := summable_term a (show (1 : ℝ) < 1 + (8 * (m : ℝ))⁻¹ by
    have : 0 < (8 * (m : ℝ))⁻¹ := by positivity
    linarith)
  have hu := summable_term a (show (1 : ℝ) < 1 + (4 * (m : ℝ))⁻¹ by
    have : 0 < (4 * (m : ℝ))⁻¹ := by positivity
    linarith)
  have hn := summable_nonprimeTerm a
  have hw := summable_primeWeight a (2 ^ (24 * m)) (24 * (m : ℝ) / (2 : ℝ) ^ m)
  have hsum := Summable.tsum_le_tsum (term_three_ranges a hm) hu
    ((((hs.mul_left 2).add (ht.mul_left (1 / 8 : ℝ))).add hn).add hw)
  rw [Summable.tsum_add (((hs.mul_left 2).add (ht.mul_left (1 / 8 : ℝ))).add hn) hw,
      Summable.tsum_add ((hs.mul_left 2).add (ht.mul_left (1 / 8 : ℝ))) hn,
      Summable.tsum_add (hs.mul_left 2) (ht.mul_left (1 / 8 : ℝ)),
      tsum_mul_left, tsum_mul_left, tsum_primeWeight] at hsum
  exact hsum

end PrimeAPQuant322

namespace PrimeAPQuant322

variable {q : ℕ} [NeZero q] {a : ZMod q}

lemma series_at_nat_inverse_bounds (C : ℝ)
    (hC : ∀ x : ℝ, x ∈ Set.Ioc 1 2 →
      (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ series a x ∧
      series a x ≤ (q.totient : ℝ)⁻¹ / (x - 1) + C)
    {k : ℕ} (hk : 0 < k) :
    (q.totient : ℝ)⁻¹ * (k : ℝ) - C ≤ series a (1 + (k : ℝ)⁻¹) ∧
    series a (1 + (k : ℝ)⁻¹) ≤ (q.totient : ℝ)⁻¹ * (k : ℝ) + C := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hinvpos : 0 < (k : ℝ)⁻¹ := inv_pos.mpr hkpos
  have hinvle : (k : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hkpos).mpr hkone
  have hx : 1 + (k : ℝ)⁻¹ ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  simpa only [add_sub_cancel_left, div_inv_eq_mul] using hC _ hx

/-- Quantitative lower bound at dyadic cutoffs: eventually the number of
primes in the class up to `2^(24m)` is at least `2^m / (48 φ(q))`. -/
theorem eventually_count_dyadic (ha : IsUnit a) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      2 ^ m ≤ (48 * q.totient) * Nat.count (primeClass a) (2 ^ (24 * m) + 1) := by
  obtain ⟨C, hCnonneg, hC⟩ := series_two_sided ha
  let c : ℝ := (q.totient : ℝ)⁻¹
  let E : ℝ := ∑' n, nonprimeTerm a n
  let B : ℝ := (25 / 8 : ℝ) * C + E
  have hcpos : 0 < c := by
    dsimp [c]
    exact inv_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr q.pos_of_neZero))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * B / c)
  refine ⟨max N₀ 1, ?_⟩
  intro m hm
  have hmposN : 0 < m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hmposN
  have hmN : (N₀ : ℝ) ≤ m := by exact_mod_cast (le_trans (le_max_left N₀ 1) hm)
  have hBsmall : B ≤ c * (m : ℝ) / 2 := by
    have h := (div_lt_iff₀ hcpos).mp (hN₀.trans_le hmN)
    nlinarith
  have h1 := series_at_nat_inverse_bounds C hC hmposN
  have h4 := series_at_nat_inverse_bounds C hC (show 0 < 4 * m by omega)
  have h8 := series_at_nat_inverse_bounds C hC (show 0 < 8 * m by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h4 h8
  have hthree := series_three_ranges a hmposN
  have hdiff : c * (m : ℝ) ≤ B +
      (24 * (m : ℝ) / (2 : ℝ) ^ m) *
        (Nat.count (primeClass a) (2 ^ (24 * m) + 1) : ℝ) := by
    dsimp [c, B, E] at *
    nlinarith [h1.2, h4.1, h8.2, hthree]
  have hcount : c * (m : ℝ) / 2 ≤
      (24 * (m : ℝ) / (2 : ℝ) ^ m) *
        (Nat.count (primeClass a) (2 ^ (24 * m) + 1) : ℝ) := by
    linarith
  have hphipos : (0 : ℝ) < q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr q.pos_of_neZero)
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv : (m : ℝ) / (2 * (q.totient : ℝ)) ≤
      (24 * (m : ℝ) * (Nat.count (primeClass a) (2 ^ (24 * m) + 1) : ℝ)) /
        (2 : ℝ) ^ m := by
    convert hcount using 1 <;> simp only [c, div_eq_mul_inv, mul_inv] <;> ring
  have hcross := (div_le_div_iff₀ (show (0 : ℝ) < 2 * (q.totient : ℝ) by positivity) hpowpos).mp hdiv
  have hreal : (2 : ℝ) ^ m ≤
      48 * (q.totient : ℝ) * (Nat.count (primeClass a) (2 ^ (24 * m) + 1) : ℝ) := by
    apply (mul_le_mul_iff_of_pos_left hmpos).mp
    nlinarith [hcross]
  exact_mod_cast hreal

end PrimeAPQuant322

namespace PrimeAPQuant322

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- A dyadic count converts to an nth-element polynomial bound. -/
theorem nth_of_dyadic_count (P : ℕ → Prop) [DecidablePred P]
    (A N d : ℕ) (hApos : 0 < A)
    (hN : ∀ m : ℕ, N ≤ m → 2 ^ m ≤ A * Nat.count P (2 ^ (d * m) + 1)) :
    ∃ C : ℕ, 0 < C ∧ ∀ s : ℕ, Nat.nth P s ≤ C * (s + 1) ^ d := by
  let K : ℕ := A * 2 ^ (N + 1)
  have hKpos : 0 < K := Nat.mul_pos hApos (pow_pos (by norm_num) _)
  refine ⟨K ^ d, pow_pos hKpos _, ?_⟩
  intro s
  let T : ℕ := A * (s + 1)
  let m : ℕ := Nat.log 2 T + 1 + N
  have hLpos : 0 < T := Nat.mul_pos hApos (Nat.succ_pos s)
  have hmN : N ≤ m := by dsimp [m]; omega
  have hLlt : T < 2 ^ m := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) T
    have hpow : 2 ^ (Nat.log 2 T + 1) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (by dsimp [m]; omega)
    exact lt_of_lt_of_le (by simpa using h) hpow
  have hcount : A * (s + 1) < A * Nat.count P (2 ^ (d * m) + 1) :=
    lt_of_lt_of_le (by simpa [T] using hLlt) (hN m hmN)
  have hslt : s < Nat.count P (2 ^ (d * m) + 1) :=
    lt_trans (Nat.lt_succ_self s) ((Nat.mul_lt_mul_left hApos).mp hcount)
  have hnth : Nat.nth P s ≤ 2 ^ (d * m) :=
    Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hslt)
  have hpowlog : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 (Nat.ne_of_gt hLpos)
  have hpow : 2 ^ m ≤ K * (s + 1) := by
    calc
      2 ^ m = 2 ^ Nat.log 2 T * 2 ^ (N + 1) := by
        dsimp [m]
        rw [show Nat.log 2 T + 1 + N = Nat.log 2 T + (N + 1) by omega, pow_add]
      _ ≤ T * 2 ^ (N + 1) := Nat.mul_le_mul_right _ hpowlog
      _ = K * (s + 1) := by dsimp [K, T]; ring
  calc
    Nat.nth P s ≤ 2 ^ (d * m) := hnth
    _ = (2 ^ m) ^ d := by rw [← pow_mul, Nat.mul_comm d m]
    _ ≤ (K * (s + 1)) ^ d := Nat.pow_le_pow_left hpow _
    _ = K ^ d * (s + 1) ^ d := by rw [mul_pow]


/-- The `s`-th prime in an invertible residue class has a polynomial upper
bound.  The exponent 24 is uniform; the coefficient may depend on the class. -/
theorem nth_prime_in_class_le_pow24 (ha : IsUnit a) :
    ∃ C : ℕ, 0 < C ∧ ∀ s : ℕ,
      Nat.nth (primeClass a) s ≤ C * (s + 1) ^ 24 := by
  obtain ⟨N, hN⟩ := eventually_count_dyadic ha
  apply nth_of_dyadic_count (primeClass a) (48 * q.totient) N 24
  · exact Nat.mul_pos (by norm_num) (Nat.totient_pos.mpr q.pos_of_neZero)
  · exact hN

end PrimeAPQuant322

namespace PrimeAPQuant322

/-- For every positive modulus and invertible residue class, its `s`-th prime
is at most a fixed positive polynomial in `s + 1`.  This is only a prime
progression estimate, not a proof of Erdős 322. -/
theorem nth_prime_in_class_polynomial (q : ℕ) (hq : 0 < q) (a : ZMod q)
    (ha : IsUnit a) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ∀ s : ℕ,
      Nat.nth (fun p => p.Prime ∧ (p : ZMod q) = a) s ≤ C * (s + 1) ^ d := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨C, hC, hbound⟩ := nth_prime_in_class_le_pow24 ha
  exact ⟨C, 24, hC, by norm_num, hbound⟩

end PrimeAPQuant322
