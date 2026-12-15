import Submission.Unconditional371

/-!
# A periodic prime-factor proxy for Erdős 371

For a fixed cutoff `B`, `truncatedPrimeFactor B n` is the largest prime at most
`B` dividing `n`, with default value one. Unlike `Nat.maxPrimeFac`, this
quantity uses the divisibility of zero and is periodic modulo the primorial.
Reflection reverses every comparison in a full period. For `B ≥ 2` adjacent
values do not tie.

These results concern a different arithmetic function, not a disproof or a
proof of the specified conjecture. The proxy agrees with `Nat.maxPrimeFac`
on a set of density zero for fixed `B`; agreement of comparison signs is a
separate question.
-/

open Filter Finset
open scoped BigOperators Topology

noncomputable section

namespace Erdos371Truncated

/-- The small prime divisors, with `1` included to provide a default value. -/
def truncatedPrimeSet (B n : ℕ) : Finset ℕ :=
  insert 1 ((Finset.range (B + 1)).filter fun p => p.Prime ∧ p ∣ n)

/-- The greatest prime at most `B` dividing `n`, or `1` if there is none. -/
def truncatedPrimeFactor (B n : ℕ) : ℕ := (truncatedPrimeSet B n).sup id

lemma truncated_mem (B n : ℕ) : truncatedPrimeFactor B n ∈ truncatedPrimeSet B n := by
  have hnonempty : (truncatedPrimeSet B n).Nonempty := ⟨1, by simp [truncatedPrimeSet]⟩
  obtain ⟨p, hp, heq⟩ := Finset.exists_mem_eq_sup (truncatedPrimeSet B n) hnonempty id
  change truncatedPrimeFactor B n = p at heq
  rw [heq]
  exact hp

lemma truncated_le (B n : ℕ) (hB : 1 ≤ B) : truncatedPrimeFactor B n ≤ B := by
  unfold truncatedPrimeFactor truncatedPrimeSet
  apply Finset.sup_le
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with hp | ⟨hp, _⟩
  · simpa [hp] using hB
  · simpa using (show p ≤ B by omega)

lemma two_le_truncated_of_even {B n : ℕ} (hB : 2 ≤ B) (hn : 2 ∣ n) :
    2 ≤ truncatedPrimeFactor B n := by
  apply Finset.le_sup (f := id)
  simp [truncatedPrimeSet, Nat.prime_two, hn, hB]

lemma truncated_prime_dvd {B n : ℕ} (h : 2 ≤ truncatedPrimeFactor B n) :
    (truncatedPrimeFactor B n).Prime ∧ truncatedPrimeFactor B n ∣ n := by
  have hm := truncated_mem B n
  simp only [truncatedPrimeSet, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_range] at hm
  rcases hm with h1 | ⟨_, hp, hd⟩
  · omega
  · exact ⟨hp, hd⟩

/-- Two consecutive values of the proxy are unequal for every cutoff ≥ 2. -/
theorem truncated_succ_ne (B n : ℕ) (hB : 2 ≤ B) :
    truncatedPrimeFactor B n ≠ truncatedPrimeFactor B (n + 1) := by
  intro heq
  have heven : 2 ∣ n ∨ 2 ∣ n + 1 := by omega
  have hlarge : 2 ≤ truncatedPrimeFactor B n := by
    rcases heven with hn | hn
    · exact two_le_truncated_of_even hB hn
    · rw [heq]
      exact two_le_truncated_of_even hB hn
  obtain ⟨hp, hd⟩ := truncated_prime_dvd hlarge
  have hds : truncatedPrimeFactor B n ∣ n + 1 := by
    rw [heq]
    exact (truncated_prime_dvd (by rw [← heq]; exact hlarge)).2
  have hd1 : truncatedPrimeFactor B n ∣ 1 := by
    have ht := Nat.dvd_sub hds hd
    simpa using ht
  exact hp.not_dvd_one hd1

/-- Agreement of all cutoff-prime divisibilities gives agreement of proxy values. -/
lemma truncated_eq_of_prime_dvd_iff {B n m : ℕ}
    (h : ∀ p, p.Prime → p ≤ B → (p ∣ n ↔ p ∣ m)) :
    truncatedPrimeFactor B n = truncatedPrimeFactor B m := by
  have hs : (Finset.range (B + 1)).filter (fun p => p.Prime ∧ p ∣ n) =
      (Finset.range (B + 1)).filter (fun p => p.Prime ∧ p ∣ m) := by
    apply Finset.filter_congr
    intro p hp
    have hpB : p ≤ B := by have := Finset.mem_range.mp hp; omega
    constructor
    · rintro ⟨hpp, hpn⟩
      exact ⟨hpp, (h p hpp hpB).mp hpn⟩
    · rintro ⟨hpp, hpm⟩
      exact ⟨hpp, (h p hpp hpB).mpr hpm⟩
  simp only [truncatedPrimeFactor, truncatedPrimeSet, hs]

/-- The proxy is periodic modulo the cutoff primorial. -/
theorem truncated_periodic (B n : ℕ) :
    truncatedPrimeFactor B (n + primorial B) = truncatedPrimeFactor B n := by
  apply truncated_eq_of_prime_dvd_iff
  intro p hp hpB
  have hd : p ∣ primorial B := hp.dvd_primorial_iff.mpr hpB
  exact (Nat.dvd_add_iff_left hd).symm

/-- Reflection about the primorial preserves the proxy. -/
theorem truncated_reflect (B t : ℕ) (ht : t ≤ primorial B) :
    truncatedPrimeFactor B (primorial B - t) = truncatedPrimeFactor B t := by
  apply truncated_eq_of_prime_dvd_iff
  intro p hp hpB
  exact Nat.dvd_sub_iff_right ht (hp.dvd_primorial_iff.mpr hpB)

/-- The sign of the proxy comparison. -/
def sign (B n : ℕ) : ℤ :=
  if truncatedPrimeFactor B n < truncatedPrimeFactor B (n + 1) then 1 else -1

lemma sign_abs (B n : ℕ) : |sign B n| = 1 := by
  unfold sign
  split_ifs <;> norm_num

lemma sign_periodic (B n : ℕ) : sign B (n + primorial B) = sign B n := by
  unfold sign
  rw [truncated_periodic, show n + primorial B + 1 = (n + 1) + primorial B by omega,
    truncated_periodic]

/-- Reflection reverses the strict comparison sign in a complete primorial period. -/
theorem sign_reflect (B n : ℕ) (hB : 2 ≤ B) (hn : n < primorial B) :
    sign B (primorial B - 1 - n) = -sign B n := by
  have hidx1 : primorial B - 1 - n = primorial B - (n + 1) := by omega
  have hidx2 : primorial B - 1 - n + 1 = primorial B - n := by omega
  have ht1 := truncated_reflect B (n + 1) (by omega)
  have ht2 := truncated_reflect B n (by omega)
  unfold sign
  rw [hidx2, hidx1, ht1, ht2]
  have hne := truncated_succ_ne B n hB
  by_cases hlt : truncatedPrimeFactor B n < truncatedPrimeFactor B (n + 1)
  · have hnlt := not_lt_of_gt hlt
    simp [hlt, hnlt]
  · have hgt : truncatedPrimeFactor B (n + 1) < truncatedPrimeFactor B n := by omega
    simp [hlt, hgt]

/-- Every complete primorial period has exactly zero signed bias. -/
theorem sign_sum_full_period (B : ℕ) (hB : 2 ≤ B) :
    ∑ n ∈ Finset.range (primorial B), sign B n = 0 := by
  apply Finset.sum_involution (fun n _ => primorial B - 1 - n)
  · intro n hn
    have ht := sign_reflect B n hB (Finset.mem_range.mp hn)
    omega
  · intro n hn hnonzero heq
    have ht := sign_reflect B n hB (Finset.mem_range.mp hn)
    rw [heq] at ht
    omega
  · intro n hn
    simp only [Finset.mem_range] at hn ⊢
    have hp := primorial_pos B
    omega
  · intro n hn
    simp only [Finset.mem_range] at hn
    omega

/-- The signed proxy bias on the first `N` natural indices. -/
def signSum (B N : ℕ) : ℤ := ∑ n ∈ Finset.range N, sign B n

lemma signSum_succ (B N : ℕ) : signSum B (N + 1) = signSum B N + sign B N := by
  exact Finset.sum_range_succ (sign B) N

/-- The signed cumulative bias repeats after a full primorial period. -/
theorem signSum_periodic (B N : ℕ) (hB : 2 ≤ B) :
    signSum B (N + primorial B) = signSum B N := by
  induction N with
  | zero =>
    simpa [signSum] using sign_sum_full_period B hB
  | succ N ih =>
    calc
      signSum B (N + 1 + primorial B) = signSum B ((N + primorial B) + 1) := by congr 1; omega
      _ = signSum B (N + primorial B) + sign B (N + primorial B) := signSum_succ B _
      _ = signSum B N + sign B N := by rw [ih, sign_periodic]
      _ = signSum B (N + 1) := (signSum_succ B N).symm

lemma signSum_eq_mod (B N : ℕ) (hB : 2 ≤ B) :
    signSum B N = signSum B (N % primorial B) := by
  have hs (k : ℕ) : signSum B (N % primorial B + k * primorial B) =
      signSum B (N % primorial B) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, signSum_periodic B _ hB, ih]
  calc
    signSum B N = signSum B (N % primorial B + primorial B * (N / primorial B)) := by
      rw [Nat.mod_add_div]
    _ = signSum B (N % primorial B) := by simpa [Nat.mul_comm] using hs (N / primorial B)

lemma signSum_abs_le_index (B N : ℕ) : |signSum B N| ≤ (N : ℤ) := by
  unfold signSum
  calc
    _ ≤ ∑ n ∈ Finset.range N, |sign B n| := Finset.abs_sum_le_sum_abs _ _
    _ = (N : ℤ) := by simp [sign_abs]

/-- Exact finite inequality: the signed bias is at most one primorial. -/
theorem signSum_abs_le_primorial (B N : ℕ) (hB : 2 ≤ B) :
    |signSum B N| ≤ (primorial B : ℤ) := by
  rw [signSum_eq_mod B N hB]
  have hs := signSum_abs_le_index B (N % primorial B)
  have hm : N % primorial B ≤ primorial B := (Nat.mod_lt _ (primorial_pos B)).le
  exact hs.trans (by exact_mod_cast hm)

/-- The normalized ordinary signed bias of a fixed proxy tends to zero. -/
theorem signSum_mean_zero (B : ℕ) (hB : 2 ≤ B) :
    Tendsto (fun N : ℕ => (signSum B N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero_norm _ (tendsto_const_div_atTop_nhds_zero_nat (primorial B : ℝ))
  intro N
  have hbound : |(signSum B N : ℝ)| ≤ (primorial B : ℝ) := by
    exact_mod_cast signSum_abs_le_primorial B N hB
  have hnabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [Real.norm_eq_abs, abs_div, hnabs]
  exact div_le_div_of_nonneg_right hbound (Nat.cast_nonneg N)

/-- Real count of strict proxy rises among indices below `N`. -/
def riseCount (B N : ℕ) : ℝ :=
  ((Finset.range N).filter fun n => truncatedPrimeFactor B n < truncatedPrimeFactor B (n + 1)).card

lemma sign_as_indicator (B n : ℕ) : (sign B n : ℝ) =
    2 * (if truncatedPrimeFactor B n < truncatedPrimeFactor B (n + 1) then (1 : ℝ) else 0) - 1 := by
  unfold sign
  split_ifs <;> norm_num

lemma signSum_eq_count (B N : ℕ) : (signSum B N : ℝ) = 2 * riseCount B N - N := by
  calc
    (signSum B N : ℝ) = ∑ n ∈ Finset.range N, (sign B n : ℝ) := by simp [signSum]
    _ = ∑ n ∈ Finset.range N,
        (2 * (if truncatedPrimeFactor B n < truncatedPrimeFactor B (n + 1) then (1 : ℝ) else 0) - 1) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact sign_as_indicator B n
    _ = 2 * riseCount B N - N := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hi : (∑ n ∈ Finset.range N,
          if truncatedPrimeFactor B n < truncatedPrimeFactor B (n + 1) then (1 : ℝ) else 0) =
          riseCount B N := Finset.sum_boole _ _
      rw [hi]
      simp

/-- For every fixed cutoff `B ≥ 2`, strict proxy rises have natural density one half. -/
theorem truncated_rise_hasDensity (B : ℕ) (hB : 2 ≤ B) :
    {n : ℕ | truncatedPrimeFactor B n < truncatedPrimeFactor B (n + 1)}.HasDensity (1 / 2) := by
  have hsign := signSum_mean_zero B hB
  have ht : Tendsto (fun N : ℕ => (1 + (signSum B N : ℝ) / (N : ℝ)) / 2)
      atTop (𝓝 ((1 : ℝ) / 2)) := by
    simpa using (hsign.const_add 1).div_const 2
  have heq : (fun N : ℕ => (1 + (signSum B N : ℝ) / N) / 2) =ᶠ[atTop]
      (fun N : ℕ => riseCount B N / N) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [signSum_eq_count]
    field_simp; ring
  have hcount : Tendsto (fun N : ℕ => riseCount B N / N) atTop (𝓝 ((1 : ℝ) / 2)) :=
    ht.congr' heq
  have hcard (N : ℕ) :
      (({n : ℕ | truncatedPrimeFactor B n < truncatedPrimeFactor B (n + 1)} ∩
          Set.Iio N).ncard : ℝ) = riseCount B N := by
    unfold riseCount
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [and_comm]
  unfold Set.HasDensity Set.partialDensity
  simpa only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, hcard] using hcount
/-- The corresponding sign for the actual greatest-prime-factor comparison. -/
def actualSign (n : ℕ) : ℤ :=
  if Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) then 1 else -1

/-- The signed bias for the actual comparison, over `[0,N)`. -/
def actualSignSum (N : ℕ) : ℤ := ∑ n ∈ Finset.range N, actualSign n

/-- The number of indices where proxy and actual comparison signs disagree. -/
def signMismatchCount (B N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => actualSign n ≠ sign B n).card

lemma actual_proxy_point_error (B n : ℕ) :
    |actualSign n - sign B n| = if actualSign n ≠ sign B n then 2 else 0 := by
  unfold actualSign sign
  split_ifs <;> norm_num at *

/-- A quantitative comparison of the actual and proxy signed sums. -/
theorem actual_proxy_sum_error (B N : ℕ) :
    |actualSignSum N - signSum B N| ≤ 2 * (signMismatchCount B N : ℤ) := by
  unfold actualSignSum signSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.range N, |actualSign n - sign B n| := Finset.abs_sum_le_sum_abs _ _
    _ = 2 * (signMismatchCount B N : ℤ) := by
      simp_rw [actual_proxy_point_error]
      have hs : (∑ n ∈ Finset.range N, if actualSign n ≠ sign B n then (2 : ℤ) else 0) =
          ∑ n ∈ Finset.range N, 2 * (if actualSign n ≠ sign B n then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        split_ifs <;> norm_num
      rw [hs, ← Finset.mul_sum, Finset.sum_boole]
      rfl

/-- A rigorous finite transfer inequality.  It does not assert that the
sign-mismatch count is small. -/
theorem actual_bias_le_primorial_plus_mismatches (B N : ℕ) (hB : 2 ≤ B) :
    |actualSignSum N| ≤ (primorial B : ℤ) + 2 * (signMismatchCount B N : ℤ) := by
  have hs := signSum_abs_le_primorial B N hB
  have he := actual_proxy_sum_error B N
  calc
    |actualSignSum N| = |(actualSignSum N - signSum B N) + signSum B N| := by congr 1; ring
    _ ≤ |actualSignSum N - signSum B N| + |signSum B N| := abs_add_le _ _
    _ ≤ _ := by omega

/-- Any subset of a zero-density set also has natural density zero. -/
lemma subset_hasDensity_zero {S T : Set ℕ} (hST : S ⊆ T) (hT : T.HasDensity 0) :
    S.HasDensity 0 := by
  unfold Set.HasDensity Set.partialDensity at hT ⊢
  simp only [Set.inter_univ, Set.univ_inter, Nat.ncard_Iio] at hT ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT ?_ ?_
  · intro N
    positivity
  · intro N
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have hs : S ∩ Set.Iio N ⊆ T ∩ Set.Iio N := by
      intro x hx
      exact ⟨hST hx.1, hx.2⟩
    have hf : (T ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    exact Nat.cast_le.mpr (Set.ncard_le_ncard hs hf)

/-- For a fixed cutoff, actual largest prime factors agree with the proxy
on a set of natural density zero. This says nothing by itself about the
density of *comparison-sign* agreement. -/
theorem factor_agreement_density_zero (B : ℕ) (hB : 1 ≤ B) :
    {n : ℕ | truncatedPrimeFactor B n = Nat.maxPrimeFac n}.HasDensity 0 := by
  apply subset_hasDensity_zero _ (Erdos371Partial.bounded_maxPrimeFac_density_zero B)
  intro n hn
  change Nat.maxPrimeFac n ≤ B
  rw [← hn]
  exact truncated_le B n hB
/-- An elementary estimate for agreement even when the cutoff grows.
At cutoff `k` and scale `2^(4k)`, there are at most `1 + 2^(3k+1)`
agreeing arguments. -/
theorem growing_cutoff_agreement_bound (k : ℕ) (hk : 1 ≤ k) :
    ({n : ℕ | truncatedPrimeFactor k n = Nat.maxPrimeFac n} ∩
      Set.Iio (2 ^ (4 * k))).ncard ≤ 1 + 2 ^ (3 * k + 1) := by
  have hsub : {n : ℕ | truncatedPrimeFactor k n = Nat.maxPrimeFac n} ∩
      Set.Iio (2 ^ (4 * k)) ⊆
      {n : ℕ | Nat.maxPrimeFac n ≤ k} ∩ Set.Iio (2 ^ (4 * k)) := by
    intro n hn
    refine ⟨?_, hn.2⟩
    change Nat.maxPrimeFac n ≤ k
    rw [← hn.1]
    exact truncated_le k n hk
  have hfinite : ({n : ℕ | Nat.maxPrimeFac n ≤ k} ∩ Set.Iio (2 ^ (4 * k))).Finite :=
    (Set.finite_Iio _).subset Set.inter_subset_right
  have hprimes : (k + 1).primesBelow.card ≤ k + 1 := by
    simpa [Nat.primesBelow] using Finset.card_filter_le (Finset.range (k + 1)) Nat.Prime
  have hsqrt : (2 ^ (4 * k) : ℕ).sqrt = 2 ^ (2 * k) := by
    have he : 4 * k = (2 * k) * 2 := by omega
    rw [he, pow_mul, Nat.sqrt_eq']
  calc
    _ ≤ ({n : ℕ | Nat.maxPrimeFac n ≤ k} ∩ Set.Iio (2 ^ (4 * k))).ncard :=
      Set.ncard_le_ncard hsub hfinite
    _ ≤ 1 + 2 ^ (k + 1).primesBelow.card * (2 ^ (4 * k) : ℕ).sqrt :=
      Erdos371Partial.bounded_maxPrimeFac_count _ _
    _ ≤ 1 + 2 ^ (k + 1) * 2 ^ (2 * k) := by
      rw [hsqrt]
      gcongr
      · norm_num
    _ = 1 + 2 ^ (3 * k + 1) := by
      rw [← pow_add]
      congr 2
      omega

/-- At the same growing cutoff and scale, reflection keeps the proxy's
signed bias bounded by `2^(2k)`. -/
theorem growing_cutoff_bias_bound (k : ℕ) (hk : 2 ≤ k) :
    |signSum k (2 ^ (4 * k))| ≤ ((2 ^ (2 * k) : ℕ) : ℤ) := by
  have hq : primorial k ≤ 2 ^ (2 * k) := by
    calc
      primorial k ≤ 4 ^ k := primorial_le_four_pow k
      _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  exact (signSum_abs_le_primorial k _ hk).trans (by exact_mod_cast hq)

end Erdos371Truncated

#print axioms Erdos371Truncated.truncated_succ_ne
#print axioms Erdos371Truncated.sign_sum_full_period
#print axioms Erdos371Truncated.signSum_abs_le_primorial
#print axioms Erdos371Truncated.truncated_rise_hasDensity

#print axioms Erdos371Truncated.factor_agreement_density_zero

#print axioms Erdos371Truncated.growing_cutoff_agreement_bound
#print axioms Erdos371Truncated.growing_cutoff_bias_bound

#print axioms Erdos371Truncated.actual_bias_le_primorial_plus_mismatches
