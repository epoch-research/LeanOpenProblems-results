import Mathlib
import Submission.Weights
import Submission.UpperAP

/-!
# Divisor bounds in one residue class

For small divisors we sieve a single progression modulo `L * f`. For arbitrary
positive divisors we use the spacing of the integers congruent to `1` modulo `f`.
-/

namespace Erdos1057
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Each distinct prime factor costs at most a factor of two in the totient. -/
private lemma le_totient_mul_pow (f : ℕ) : f ≤ f.totient * 2 ^ Ω f := by
  have hcard : f.primeFactors.card ≤ Ω f := List.toFinset_card_le f.primeFactorsList
  have hpos : 0 < ∏ p ∈ f.primeFactors, (p - 1) :=
    prod_pos fun _ hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  apply le_of_mul_le_mul_right _ hpos
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ p ∈ f.primeFactors, 2 * (p - 1) := by
      apply prod_le_prod'
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = 2 ^ f.primeFactors.card * ∏ p ∈ f.primeFactors, (p - 1) := by
      rw [prod_mul_distrib, prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard)

/-- For a nontrivial divisor the weight also absorbs the sieve constant. -/
private lemma totient_weight_bound {r f : ℕ} (hr : 1 ≤ r) (hf : 1 < f) :
    48 * (r : ℝ) ≤ f.totient * divWeight (96 * r) f := by
  have hpow : 48 * r ≤ (48 * r) ^ Ω f :=
    le_self_pow₀ (by omega) (cardFactors_pos_iff_one_lt.mpr hf).ne'
  have h : 48 * r * f ≤ f.totient * (96 * r) ^ Ω f := by
    calc
      _ ≤ (48 * r) ^ Ω f * (f.totient * 2 ^ Ω f) :=
        Nat.mul_le_mul hpow (le_totient_mul_pow f)
      _ = _ := by rw [mul_left_comm, ← mul_pow, show 48 * r * 2 = 96 * r by ring]
  rw [divWeight, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr (zero_lt_one.trans hf))]
  exact_mod_cast h

/-- The quotient `(q - 1) / f` is positive and determines `q`. -/
private lemma count_sub_one {f Z : ℕ} (hf : 0 < f) (S : Finset ℕ)
    (hS : ∀ q ∈ S, 1 < q ∧ q ≤ Z ∧ f ∣ q - 1) : S.card * f ≤ Z := by
  rw [← Nat.le_div_iff_mul_le hf]
  have hc : S.card ≤ (Ioc 0 (Z / f)).card := by
    refine card_le_card_of_injOn (fun q => (q - 1) / f) ?_ ?_
    · intro q hq
      obtain ⟨hq1, hqZ, hd⟩ := hS q hq
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq1) hd) hf,
        Nat.div_le_div_right ((Nat.sub_le _ _).trans hqZ)⟩
    · intro x hx y hy hxy
      obtain ⟨hx1, _, hdx⟩ := hS x hx
      obtain ⟨hy1, _, hdy⟩ := hS y hy
      change (x - 1) / f = (y - 1) / f at hxy
      have he : x - 1 = y - 1 := by
        rw [← Nat.mul_div_cancel' hdx, ← Nat.mul_div_cancel' hdy, hxy]
      omega
  simpa using hc

/-- Nonempty incidence implies coprimality, so the two congruences specify
one progression. The residue `b` need not be reduced. -/
private lemma remainder_ap_bound {L Z b f : ℕ} (hL : 0 < L) (hf : 0 < f)
    (hm : (L * f) ^ 2 ≤ Z) (U : Finset ℕ)
    (hU : ∀ q ∈ U, q.Prime ∧ q ≤ Z ∧ q ≡ b [MOD L] ∧ L.Coprime (remainderPart L q)) :
    (#{q ∈ U | f ∣ remainderPart L q} : ℝ) * (L.totient * (f.totient : ℝ)) * Real.log Z ≤
      48 * (Z : ℝ) := by
  let P := {q ∈ U | f ∣ remainderPart L q}
  change (P.card : ℝ) * _ * _ ≤ _
  rcases P.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · rw [he, card_empty, Nat.cast_zero, zero_mul, zero_mul]
    positivity
  obtain ⟨hpU, hpf⟩ := mem_filter.mp hp
  have hcop : L.Coprime f := (hU p hpU).2.2.2.of_dvd_right hpf
  rw [← Nat.cast_mul, ← Nat.totient_mul hcop]
  apply upper_AP_explicit Z (L * f) (Nat.chineseRemainder hcop b 1) (Nat.mul_pos hL hf) hm P
  intro q hq
  obtain ⟨hqU, hqf⟩ := mem_filter.mp hq
  obtain ⟨hqP, hqZ, hqb, _⟩ := hU q hqU
  have hq1 : 1 ≡ q [MOD f] := Nat.modEq_of_dvd' hqP.pos (hqf.trans (remainderPart_dvd L q))
  exact ⟨hqP, hqZ, Nat.chineseRemainder_modEq_unique hcop hqb hq1.symm⟩

/-- Uniform divisor incidence bounds for primes in a single class modulo `L`.
The stronger weight applies up to `W`, and the second bound has no cutoff. -/
theorem class_bound {L Z W r B b : ℕ} (hL : 0 < L) (hZ : 1 < Z) (hr : 1 ≤ r)
    (hW : (L * W) ^ 2 ≤ Z) (hB : (r : ℝ) * L * Real.log Z ≤ B) (U : Finset ℕ)
    (hsize : (Z : ℝ) ≤ (r : ℝ) * U.card * L.totient * Real.log Z)
    (hU : ∀ q ∈ U, q.Prime ∧ q ≤ Z ∧ q ≡ b [MOD L] ∧ L.Coprime (remainderPart L q)) :
    (∀ f : ℕ, 0 < f → f ≤ W →
      (#{q ∈ U | f ∣ remainderPart L q} : ℝ) ≤ (U.card : ℝ) * divWeight (96 * r) f) ∧
    (∀ f : ℕ, 0 < f →
      (#{q ∈ U | f ∣ remainderPart L q} : ℝ) ≤ (U.card : ℝ) * B * divWeight 1 f) := by
  have hlog : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hZ)
  constructor
  · intro f hf hfW
    by_cases hf1 : f = 1
    · simp [hf1]
    have hm : (L * f) ^ 2 ≤ Z := le_trans (by gcongr) hW
    have htL : (0 : ℝ) < L.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hL)
    have htf : (0 : ℝ) < f.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hf)
    apply le_of_mul_le_mul_right _ htf
    calc
      _ ≤ (U.card : ℝ) * (48 * r) := by
        apply le_of_mul_le_mul_right _ (mul_pos htL hlog)
        calc
          _ = (#{q ∈ U | f ∣ remainderPart L q} : ℝ) *
              (L.totient * (f.totient : ℝ)) * Real.log Z := by ring
          _ ≤ 48 * (Z : ℝ) := remainder_ap_bound hL hf hm U hU
          _ ≤ 48 * ((r : ℝ) * U.card * L.totient * Real.log Z) := by gcongr
          _ = _ := by ring
      _ ≤ (U.card : ℝ) * (f.totient * divWeight (96 * r) f) :=
        mul_le_mul_of_nonneg_left (totient_weight_bound hr (by omega)) (by positivity)
      _ = _ := by ring
  · intro f hf
    have hc : #{q ∈ U | f ∣ remainderPart L q} * f ≤ Z := by
      apply count_sub_one hf
      intro q hq
      obtain ⟨hqU, hqf⟩ := mem_filter.mp hq
      obtain ⟨hqP, hqZ, _⟩ := hU q hqU
      exact ⟨hqP.one_lt, hqZ, hqf.trans (remainderPart_dvd L q)⟩
    rw [divWeight, Nat.cast_one, one_pow, ← mul_div_assoc, mul_one,
      le_div_iff₀ (Nat.cast_pos.mpr hf)]
    calc
      _ ≤ (Z : ℝ) := by exact_mod_cast hc
      _ ≤ _ := hsize
      _ = (U.card : ℝ) * ((r : ℝ) * L.totient * Real.log Z) := by ring
      _ ≤ (U.card : ℝ) * ((r : ℝ) * L * Real.log Z) := by
        gcongr
        exact Nat.totient_le L
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

end Erdos1057
