import Submission.Constructive1057
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A large-Carmichael-exponent counting bound

The proofs in this file use the independently proved Korselt and prime-factor
lemmas from `Constructive1057`, not either admitted assertion in `Spec`.
We first isolate a general divisor-window lemma and a CRT fiber estimate; these
are also useful independently of Carmichael numbers.
-/

open Nat Set Finset
open scoped BigOperators

namespace Erdos1057LambdaLarge

/-- Any integer whose prime factors are at most k² has a divisor in [k,k²],
provided the integer is at least k. No squarefreeness is needed. -/
theorem divisor_window {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ k^2) :
    ∃ d : ℕ, d ∣ n ∧ k ≤ d ∧ d ≤ k^2 := by
  classical
  have hex : ∃ d : ℕ, k ≤ d ∧ d ∣ n := ⟨n, hn, dvd_refl n⟩
  let d := Nat.find hex
  have hd : k ≤ d ∧ d ∣ n := Nat.find_spec hex
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hpn : p ∣ n := hpd.trans hd.2
  by_cases hpk : k ≤ p
  · exact ⟨p, hpn, hpk, hprime p hp hpn⟩
  · obtain ⟨q, hq⟩ := hpd
    have hqd : q ∣ d := by rw [hq]; exact dvd_mul_left q p
    have hqpos : 0 < q := by rw [hq] at hd; have := hp.pos; nlinarith
    have hq_lt_d : q < d := by rw [hq]; have := hp.two_le; nlinarith
    have hq_lt_k : q < k := by
      by_contra h
      have hmin : d ≤ q := Nat.find_min' hex ⟨Nat.le_of_not_gt h, hqd.trans hd.2⟩
      omega
    refine ⟨d, hd.2, hd.1, ?_⟩
    rw [hq, pow_two]
    have hp_lt_k : p < k := Nat.lt_of_not_ge hpk
    nlinarith

/-- Every prime divisor of a Carmichael number has square strictly below it. -/
theorem carmichael_prime_square_lt {n p : ℕ} (hc : IsCarmichael n) (hp : p.Prime) (hpn : p ∣ n) :
    p^2 < n := by
  obtain ⟨e, he⟩ := hpn
  have hn1 := (Erdos1057Audit.carmichael_composite hc).1
  have hnp := (Erdos1057Audit.carmichael_composite hc).2
  have he1 : 1 < e := by
    by_cases he0 : e = 0
    · simp [he, he0] at hn1
    by_cases heq1 : e = 1
    · have hnp' : n = p := by simpa [heq1] using he
      exact False.elim (hnp (hnp' ▸ hp))
    omega
  have hce : IsCarmichael (e * p) := by simpa [he, mul_comm] using hc
  have h := Erdos1057Constructive.prime_square_lt he1 hp hce
  simpa [pow_two, he, mul_comm] using h

/-- Carmichael prime factors at most k² below k³. -/
theorem carmichael_prime_factor_le_sq {k n p : ℕ} (hk : 2 ≤ k) (hc : IsCarmichael n)
    (hn : n ≤ k^3) (hp : p.Prime) (hpn : p ∣ n) : p ≤ k^2 := by
  have hsq := carmichael_prime_square_lt hc hp hpn
  by_contra h
  have hk4 : k^3 ≤ (k^2)^2 := by
    simpa only [← pow_mul] using (Nat.pow_le_pow_right (by omega : 0 < k) (by omega : 3 ≤ 4))
  have hpsq : (k^2)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega : k^2 ≤ p) 2
  omega

/-- Existence of balanced factorisation for n larger than k². -/
theorem carmichael_balanced_factors {k n : ℕ} (hk : 2 ≤ k) (hc : IsCarmichael n)
    (hlarge : k^2 < n) (hn : n ≤ k^3) :
    ∃ d e : ℕ, n = d * e ∧ k ≤ d ∧ d ≤ k^2 ∧ e ≤ k^2 := by
  have hkn : k ≤ n := by nlinarith [sq_nonneg (k : ℤ)]
  obtain ⟨d, hdn, hkd, hdk⟩ := divisor_window hk hkn (fun p hp hpn ↦ carmichael_prime_factor_le_sq hk hc hn hp hpn)
  obtain ⟨e, he⟩ := hdn
  refine ⟨d, e, he, hkd, hdk, ?_⟩
  by_contra h
  have hlt : k^2 < e := Nat.lt_of_not_ge h
  have hmul : k * (k^2) < d * e := by
    calc
      k * (k^2) < k * e := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ ≤ d * e := Nat.mul_le_mul_right e hkd
  have hid : k * (k^2) = k^3 := by ring
  omega

/-- The two divisibilities force the moduli to be coprime. -/
theorem divisors_coprime_of_pred {n d a : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n) (ha : a ∣ n - 1) : d.Coprime a := by
  have hna : n.Coprime (n - 1) := (Nat.coprime_self_sub_right hn).mpr (Nat.coprime_one_right n)
  exact (hna.coprime_dvd_left hd).coprime_dvd_right ha

/-- Positive integers `n ≤ N` satisfying `d ∣ n` and `a ∣ n - 1`. -/
noncomputable def crtFiber (N d a : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n ↦ d ∣ n ∧ a ∣ n - 1)

/-- If the fiber is nonempty, CRT fixes one residue mod d*a. Quotients then inject. -/
theorem crtFiber_card_le (N d a : ℕ) :
    (crtFiber N d a).card ≤ N / (d*a) + 1 := by
  classical
  by_cases hc : d.Coprime a
  · have hcard : (crtFiber N d a).card ≤ (Finset.Icc 0 (N / (d*a))).card := by
      apply Finset.card_le_card_of_injOn (fun n : ℕ ↦ n / (d*a))
      · intro n hn
        have hn' : 1 ≤ n ∧ n ≤ N ∧ d ∣ n ∧ a ∣ n - 1 := by
          simpa [crtFiber, and_assoc] using hn
        change n / (d*a) ∈ Finset.Icc 0 (N / (d*a))
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hn'.2.1⟩
      · intro x hx y hy hdiv
        have hx' : 1 ≤ x ∧ x ≤ N ∧ d ∣ x ∧ a ∣ x - 1 := by simpa [crtFiber, and_assoc] using hx
        have hy' : 1 ≤ y ∧ y ≤ N ∧ d ∣ y ∧ a ∣ y - 1 := by simpa [crtFiber, and_assoc] using hy
        have hxd : x ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hx'.2.2.1
        have hyd : y ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hy'.2.2.1
        have hxa : 1 ≡ x [MOD a] := (Nat.modEq_iff_dvd' hx'.1).mpr hx'.2.2.2
        have hya : 1 ≡ y [MOD a] := (Nat.modEq_iff_dvd' hy'.1).mpr hy'.2.2.2
        have hcrt : x ≡ y [MOD d*a] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
          ⟨hxd.trans hyd.symm, hxa.symm.trans hya⟩
        exact (Nat.modEq_iff_eq_of_div_eq hdiv).mp hcrt
    simpa [Nat.card_Icc] using hcard
  · have hempty : crtFiber N d a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hn' : 1 ≤ n ∧ n ≤ N ∧ d ∣ n ∧ a ∣ n - 1 := by simpa [crtFiber, and_assoc] using hn
      exact hc (divisors_coprime_of_pred hn'.1 hn'.2.2.1 hn'.2.2.2)
    simp [hempty]

/-- The Carmichael exponent of any divisor of a Carmichael number divides its predecessor. -/
theorem carmichael_lambda_divisor_dvd_pred {n d : ℕ} (hc : IsCarmichael n) (hd : d ∣ n) :
    ArithmeticFunction.carmichael d ∣ n - 1 := by
  exact (ArithmeticFunction.carmichael_dvd hd).trans
    ((Erdos1057Audit.carmichael_iff_lambda n).mp hc).2.2

/-- Divisors and their lambda are coprime at every Carmichael number. -/
theorem carmichael_divisor_coprime {n d : ℕ} (hc : IsCarmichael n) (hd : d ∣ n) :
    d.Coprime (ArithmeticFunction.carmichael d) := by
  have hn := (Erdos1057Audit.carmichael_composite hc).1
  exact divisors_coprime_of_pred (by omega) hd (carmichael_lambda_divisor_dvd_pred hc hd)

/-- The congruence fiber controls all Carmichael multiples of d. -/
theorem carmichael_subset_crtFiber {N d n : ℕ} (hc : IsCarmichael n) (hn : n ≤ N) (hd : d ∣ n) :
    n ∈ crtFiber N d (ArithmeticFunction.carmichael d) := by
  have hcrit := (Erdos1057Audit.carmichael_composite hc).1
  have hlam := carmichael_lambda_divisor_dvd_pred hc hd
  simp only [crtFiber, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, hn⟩, hd, hlam⟩

/-- The lcm of two natural numbers never exceeds their product, including the zero cases. -/
theorem lcm_le_product (a b : ℕ) : Nat.lcm a b ≤ a * b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  exact Nat.lcm_le_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)

/-- For a squarefree product, a large Carmichael exponent forces a large exponent
on at least one of the two factors. -/
theorem large_lambda_factor {d e m : ℕ} (hs : Squarefree (d * e))
    (hlarge : m^2 ≤ ArithmeticFunction.carmichael (d * e)) :
    m ≤ ArithmeticFunction.carmichael d ∨ m ≤ ArithmeticFunction.carmichael e := by
  have hcop : d.Coprime e := Nat.coprime_of_squarefree_mul hs
  have hlam : ArithmeticFunction.carmichael (d * e) ≤
      ArithmeticFunction.carmichael d * ArithmeticFunction.carmichael e := by
    rw [ArithmeticFunction.carmichael_mul hcop]
    exact lcm_le_product _ _
  have hmul : m^2 ≤ ArithmeticFunction.carmichael d * ArithmeticFunction.carmichael e :=
    hlarge.trans hlam
  by_contra h
  push Not at h
  nlinarith

/-- Every large-λ Carmichael number in the indicated range has a divisor at most
`k²` whose Carmichael exponent is at least `m`. -/
theorem exists_small_large_lambda_divisor {k m n : ℕ} (hk : 2 ≤ k)
    (hc : IsCarmichael n) (hlarge : k^2 < n) (hn : n ≤ k^3)
    (hlambda : m^2 ≤ ArithmeticFunction.carmichael n) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ k^2 ∧ d ∣ n ∧ m ≤ ArithmeticFunction.carmichael d := by
  obtain ⟨d, e, hde, hkd, hdk, hek⟩ := carmichael_balanced_factors hk hc hlarge hn
  have hs : Squarefree (d * e) := by
    rw [← hde]
    exact ((Erdos1057Audit.carmichael_iff_korselt n).mp hc).2.2.1
  have hsplit := large_lambda_factor hs (by simpa [← hde] using hlambda)
  have hnpos : 0 < n := by have := (Erdos1057Audit.carmichael_composite hc).1; omega
  have hepos : 0 < e := by rw [hde] at hnpos; nlinarith
  rcases hsplit with hdlam | helam
  · refine ⟨d, by omega, hdk, ?_, hdlam⟩
    rw [hde]
    exact dvd_mul_right d e
  · refine ⟨e, hepos, hek, ?_, helam⟩
    rw [hde]
    exact dvd_mul_left e d

/-- The potential small divisors whose Carmichael exponent is large. -/
noncomputable def eligibleDivisors (B m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun d ↦ m ≤ ArithmeticFunction.carmichael d)

/-- A finite cover by the CRT fibers associated to the eligible divisors. -/
noncomputable def lambdaCandidates (N B m : ℕ) : Finset ℕ :=
  (eligibleDivisors B m).biUnion fun d ↦
    crtFiber N d (ArithmeticFunction.carmichael d)

/-- Exact integer union bound before any analytic estimate. -/
theorem lambdaCandidates_card_le_sum (N B m : ℕ) :
    (lambdaCandidates N B m).card ≤
      ∑ d ∈ eligibleDivisors B m, (N / (d * ArithmeticFunction.carmichael d) + 1) := by
  unfold lambdaCandidates
  calc
    _ ≤ ∑ d ∈ eligibleDivisors B m,
        (crtFiber N d (ArithmeticFunction.carmichael d)).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ eligibleDivisors B m,
        (N / (d * ArithmeticFunction.carmichael d) + 1) := by
      apply Finset.sum_le_sum
      intro d hd
      exact crtFiber_card_le N d (ArithmeticFunction.carmichael d)

/-- Summing the CRT fibers via the harmonic-number bound. -/
theorem lambdaCandidates_card_le (N B m : ℕ) (hm : 0 < m) :
    ((lambdaCandidates N B m).card : ℝ) ≤
      (B : ℝ) + (N : ℝ) / (m : ℝ) * (1 + Real.log (B : ℝ)) := by
  classical
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : ((lambdaCandidates N B m).card : ℝ) ≤
      ∑ d ∈ eligibleDivisors B m,
        (((N / (d * ArithmeticFunction.carmichael d) : ℕ) : ℝ) + 1) := by
    have h := lambdaCandidates_card_le_sum N B m
    have hr : ((lambdaCandidates N B m).card : ℝ) ≤
        ((∑ d ∈ eligibleDivisors B m,
          (N / (d * ArithmeticFunction.carmichael d) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_one] using hr
  have hpoint : ∀ d ∈ eligibleDivisors B m,
      (((N / (d * ArithmeticFunction.carmichael d) : ℕ) : ℝ) + 1) ≤
        (N : ℝ) / (m : ℝ) * (d : ℝ)⁻¹ + 1 := by
    intro d hd
    have hd' : 1 ≤ d ∧ d ≤ B ∧ m ≤ ArithmeticFunction.carmichael d := by
      simpa [eligibleDivisors, and_assoc] using hd
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hlamR : (m : ℝ) ≤ ArithmeticFunction.carmichael d := by exact_mod_cast hd'.2.2
    have hden : (d : ℝ) * (m : ℝ) ≤ (d : ℝ) * (ArithmeticFunction.carmichael d : ℝ) :=
      mul_le_mul_of_nonneg_left hlamR hdR.le
    calc
      (((N / (d * ArithmeticFunction.carmichael d) : ℕ) : ℝ) + 1) ≤
          (N : ℝ) / ((d : ℝ) * (ArithmeticFunction.carmichael d : ℝ)) + 1 := by
        apply add_le_add _ (le_refl (1 : ℝ))
        simpa only [Nat.cast_mul] using
          (Nat.cast_div_le (α := ℝ) (m := N) (n := d * ArithmeticFunction.carmichael d))
      _ ≤ (N : ℝ) / ((d : ℝ) * (m : ℝ)) + 1 := by
        apply add_le_add _ (le_refl (1 : ℝ))
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hdR hmR) hden
      _ = (N : ℝ) / (m : ℝ) * (d : ℝ)⁻¹ + 1 := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  have hsub : eligibleDivisors B m ⊆ Finset.Icc 1 B := Finset.filter_subset _ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun d : ℕ ↦ (N : ℝ) / (m : ℝ) * (d : ℝ)⁻¹ + 1) (by
      intro d hd hnot
      positivity)
  have hharm : (∑ d ∈ Finset.Icc 1 B, (d : ℝ)⁻¹) = (harmonic B : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hsum_eq : (∑ d ∈ Finset.Icc 1 B, ((N : ℝ) / (m : ℝ) * (d : ℝ)⁻¹ + 1)) =
      (B : ℝ) + (N : ℝ) / (m : ℝ) * (harmonic B : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hharm]
    simp [Nat.card_Icc, add_comm]
  calc
    ((lambdaCandidates N B m).card : ℝ) ≤
        ∑ d ∈ eligibleDivisors B m,
          (((N / (d * ArithmeticFunction.carmichael d) : ℕ) : ℝ) + 1) := hcast
    _ ≤ ∑ d ∈ eligibleDivisors B m, ((N : ℝ) / (m : ℝ) * (d : ℝ)⁻¹ + 1) :=
      Finset.sum_le_sum hpoint
    _ ≤ ∑ d ∈ Finset.Icc 1 B, ((N : ℝ) / (m : ℝ) * (d : ℝ)⁻¹ + 1) := hsum
    _ = (B : ℝ) + (N : ℝ) / (m : ℝ) * (harmonic B : ℝ) := hsum_eq
    _ ≤ (B : ℝ) + (N : ℝ) / (m : ℝ) * (1 + Real.log (B : ℝ)) := by
      gcongr
      exact harmonic_le_one_add_log B

/-- The large-λ set is covered by the short initial interval and the CRT fibers. -/
theorem large_lambda_subset_cover (X k m : ℕ) (hk : 2 ≤ k) (hX : X ≤ k^3) :
    {n : ℕ | IsCarmichael n ∧ n ≤ X ∧ m^2 ≤ ArithmeticFunction.carmichael n} ⊆
      ((Finset.Icc 1 (k^2) ∪ lambdaCandidates X (k^2) m : Finset ℕ) : Set ℕ) := by
  classical
  intro n hn
  rcases hn with ⟨hc, hnX, hlam⟩
  change n ∈ Finset.Icc 1 (k^2) ∪ lambdaCandidates X (k^2) m
  by_cases hsmall : n ≤ k^2
  · apply Finset.mem_union_left
    exact Finset.mem_Icc.mpr ⟨by have := (Erdos1057Audit.carmichael_composite hc).1; omega, hsmall⟩
  · have hlarge : k^2 < n := Nat.lt_of_not_ge hsmall
    obtain ⟨d, hdpos, hdB, hdn, hdlam⟩ :=
      exists_small_large_lambda_divisor hk hc hlarge (hnX.trans hX) hlam
    have hd : d ∈ eligibleDivisors (k^2) m := by
      simp only [eligibleDivisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hdpos, hdB⟩, hdlam⟩
    have hnF : n ∈ crtFiber X d (ArithmeticFunction.carmichael d) :=
      carmichael_subset_crtFiber hc hnX hdn
    apply Finset.mem_union_right
    change n ∈ (eligibleDivisors (k^2) m).biUnion _
    exact Finset.mem_biUnion.mpr ⟨d, hd, hnF⟩

/-- Uniform unconditional upper bound for the number of Carmichael `n ≤ X`
with `m² ≤ λ(n)`, for any natural `X ≤ k³`, `k ≥ 2`, and `m > 0`.
In particular it applies to the requested range `m ≥ 2`. -/
theorem large_lambda_ncard_le (X k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hX : X ≤ k^3) :
    (({n : ℕ | IsCarmichael n ∧ n ≤ X ∧
        m^2 ≤ ArithmeticFunction.carmichael n}.ncard : ℕ) : ℝ) ≤
      2 * (k : ℝ)^2 + (X : ℝ) / (m : ℝ) * (1 + Real.log ((k : ℝ)^2)) := by
  classical
  let S : Set ℕ := {n : ℕ | IsCarmichael n ∧ n ≤ X ∧
    m^2 ≤ ArithmeticFunction.carmichael n}
  let C : Finset ℕ := lambdaCandidates X (k^2) m
  let T : Finset ℕ := Finset.Icc 1 (k^2) ∪ C
  have hsub : S ⊆ (T : Set ℕ) := large_lambda_subset_cover X k m hk hX
  have hnat : S.ncard ≤ k^2 + C.card := by
    calc
      S.ncard ≤ (T : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ (Finset.Icc 1 (k^2)).card + C.card := by
        dsimp only [T]
        exact Finset.card_union_le _ _
      _ = k^2 + C.card := by simp [Nat.card_Icc]
  have hr : (S.ncard : ℝ) ≤ ((k^2 : ℕ) : ℝ) + (C.card : ℝ) := by exact_mod_cast hnat
  have hcand := lambdaCandidates_card_le X (k^2) m hm
  change (C.card : ℝ) ≤ _ at hcand
  simp only [Nat.cast_pow] at hr hcand
  change (S.ncard : ℝ) ≤ _
  linarith

/-- The exact `X = k³` instance, with the constants requested in the problem. -/
theorem large_lambda_ncard_le_cube (k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) :
    (({n : ℕ | IsCarmichael n ∧ n ≤ k^3 ∧
        m^2 ≤ ArithmeticFunction.carmichael n}.ncard : ℕ) : ℝ) ≤
      2 * (k : ℝ)^2 + (k : ℝ)^3 / (m : ℝ) * (1 + Real.log ((k : ℝ)^2)) := by
  simpa only [Nat.cast_pow] using large_lambda_ncard_le (k^3) k m hk hm le_rfl

-- Audit the dependency closure of the structural, CRT, and counting results.
#print axioms divisor_window
#print axioms carmichael_prime_square_lt
#print axioms carmichael_prime_factor_le_sq
#print axioms carmichael_balanced_factors
#print axioms divisors_coprime_of_pred
#print axioms crtFiber_card_le
#print axioms carmichael_lambda_divisor_dvd_pred
#print axioms carmichael_divisor_coprime
#print axioms carmichael_subset_crtFiber
#print axioms large_lambda_factor
#print axioms exists_small_large_lambda_divisor
#print axioms lambdaCandidates_card_le_sum
#print axioms lambdaCandidates_card_le
#print axioms large_lambda_subset_cover
#print axioms large_lambda_ncard_le
#print axioms large_lambda_ncard_le_cube

end Erdos1057LambdaLarge
