import Submission.PrimeAlphabet

/-!
# An elementary bound for rough prime predecessors

A prime factor of `p - 1` is a prime factor of `M` whenever `p - 1 ∣ M`.
The product of the distinct large prime factors divides `M`, bounding their
number by a logarithmic budget. For each such factor `q`, the positive indices
`(p - 1) / q` give the exact counting bound `w / q`, without an additive error.
These finite arguments require no prime-distribution or density hypothesis.
-/

namespace CarmichaelRoughPredecessor

open scoped BigOperators

/-- Distinct prime factors of the label above the real roughness threshold. -/
noncomputable def roughFactors (M : ℕ) (w θ : ℝ) : Finset ℕ := by
  classical
  exact M.primeFactors.filter (fun q => w ^ θ < (q : ℝ))

@[simp] theorem mem_roughFactors {M q : ℕ} {w θ : ℝ} :
    q ∈ roughFactors M w θ ↔ q ∈ M.primeFactors ∧ w ^ θ < (q : ℝ) := by
  classical
  simp [roughFactors]

/-- Eligible primes at height at most `w` with a prime divisor of their
predecessor strictly greater than `w ^ θ`. -/
noncomputable def roughPrimes (M : ℕ) (w θ : ℝ) : Finset ℕ := by
  classical
  exact (CarmichaelPrimeAlphabet.E M).filter (fun p =>
    (p : ℝ) ≤ w ∧ ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ w ^ θ < (q : ℝ))

@[simp] theorem mem_roughPrimes {M p : ℕ} {w θ : ℝ} :
    p ∈ roughPrimes M w θ ↔ p ∈ CarmichaelPrimeAlphabet.E M ∧
      (p : ℝ) ≤ w ∧ ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ w ^ θ < (q : ℝ) := by
  classical
  simp [roughPrimes]

/-- The positive quotient indices inject into `Icc 1 ⌊w / q⌋₊`.
In particular there is no `+1` error from a zero index. -/
theorem card_le_div_of_predecessor_dvd {A : Finset ℕ} {q : ℕ} {w : ℝ}
    (hq : 0 < q) (hw : 0 ≤ w)
    (hA : ∀ p ∈ A, 1 < p ∧ (p : ℝ) ≤ w ∧ q ∣ p - 1) :
    (A.card : ℝ) ≤ w / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcard : A.card ≤ (Finset.Icc 1 ⌊w / (q : ℝ)⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => (p - 1) / q)
    · intro p hp
      obtain ⟨hp1, hpw, hqp⟩ := hA p hp
      apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hqp) hq
      · apply Nat.le_floor
        apply (le_div_iff₀ hqR).mpr
        have heq : (((p - 1) / q : ℕ) : ℝ) * q = ((p - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hqp
        rw [heq]
        exact (Nat.cast_le.mpr (Nat.sub_le p 1)).trans hpw
    · intro p hp r hr heq
      have hp' := hA p hp
      have hr' := hA r hr
      have hpq := Nat.div_mul_cancel hp'.2.2
      have hrq := Nat.div_mul_cancel hr'.2.2
      dsimp only at heq
      rw [heq] at hpq
      omega
  calc
    (A.card : ℝ) ≤ ((Finset.Icc 1 ⌊w / (q : ℝ)⌋₊).card : ℝ) := by
      exact_mod_cast hcard
    _ = (⌊w / (q : ℝ)⌋₊ : ℝ) := by simp
    _ ≤ w / (q : ℝ) := Nat.floor_le (div_nonneg hw hqR.le)

/-- The product of the distinct rough factors divides the positive label.
Taking logarithms gives their total logarithmic budget. -/
theorem card_roughFactors_mul_log_le {M : ℕ} {w θ : ℝ}
    (hM : 0 < M) (hw : 0 < w) :
    ((roughFactors M w θ).card : ℝ) * (θ * Real.log w) ≤ Real.log (M : ℝ) := by
  have hsub : roughFactors M w θ ⊆ M.primeFactors := by
    intro q hq
    exact (mem_roughFactors.mp hq).1
  have hpos : ∀ q ∈ roughFactors M w θ, 0 < q :=
    fun q hq => Nat.pos_of_mem_primeFactors (hsub hq)
  have hprodpos : 0 < ∏ q ∈ roughFactors M w θ, q := Finset.prod_pos hpos
  have hproddvd : (∏ q ∈ roughFactors M w θ, q) ∣ M :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) hsub).trans
      (Nat.prod_primeFactors_dvd M)
  calc
    ((roughFactors M w θ).card : ℝ) * (θ * Real.log w) =
        ∑ _q ∈ roughFactors M w θ, θ * Real.log w := by simp
    _ ≤ ∑ q ∈ roughFactors M w θ, Real.log (q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [← Real.log_rpow hw]
      exact Real.log_le_log (Real.rpow_pos_of_pos hw _) (mem_roughFactors.mp hq).2.le
    _ = Real.log ((∏ q ∈ roughFactors M w θ, q : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro q hq
      exact_mod_cast (hpos q hq).ne'
    _ ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by exact_mod_cast hprodpos)
        (by exact_mod_cast Nat.le_of_dvd hM hproddvd)

/-- The number of rough prime factors of a positive label. -/
theorem card_roughFactors_le {M : ℕ} {w θ : ℝ}
    (hM : 0 < M) (hw : 1 < w) (hθ : 0 < θ) :
    ((roughFactors M w θ).card : ℝ) ≤ Real.log (M : ℝ) / (θ * Real.log w) := by
  apply (le_div_iff₀ (mul_pos hθ (Real.log_pos hw))).mpr
  exact card_roughFactors_mul_log_le hM (zero_lt_one.trans hw)

/-- General finite rough-predecessor bound. Primality of `p` and coprimality
with `M` are unnecessary; only `p > 1` and predecessor divisibility are used.
The exponent may be any positive real, including exponents greater than one. -/
theorem card_le_of_rough_predecessors {A : Finset ℕ} {M : ℕ} {w θ : ℝ}
    (hM : 0 < M) (hw : 1 < w) (hθ : 0 < θ)
    (hA : ∀ p ∈ A, 1 < p ∧ p - 1 ∣ M ∧ (p : ℝ) ≤ w ∧
      ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ w ^ θ < (q : ℝ)) :
    (A.card : ℝ) ≤ w ^ (1 - θ) * Real.log (M : ℝ) / (θ * Real.log w) := by
  classical
  have hw0 : 0 < w := zero_lt_one.trans hw
  let B : ℕ → Finset ℕ := fun q => A.filter (fun p => q ∣ p - 1)
  have hcover : A ⊆ (roughFactors M w θ).biUnion B := by
    intro p hp
    obtain ⟨_, hpM, _, q, hq, hqp, hqw⟩ := hA p hp
    apply Finset.mem_biUnion.mpr
    exact ⟨q, mem_roughFactors.mpr
      ⟨hq.mem_primeFactors (hqp.trans hpM) hM.ne', hqw⟩,
      Finset.mem_filter.mpr ⟨hp, hqp⟩⟩
  have hB : ∀ q ∈ roughFactors M w θ, ((B q).card : ℝ) ≤ w ^ (1 - θ) := by
    intro q hq
    have hqprime := Nat.prime_of_mem_primeFactors (mem_roughFactors.mp hq).1
    calc
      ((B q).card : ℝ) ≤ w / (q : ℝ) := by
        apply card_le_div_of_predecessor_dvd hqprime.pos hw0.le
        intro p hp
        obtain ⟨hpA, hqp⟩ := Finset.mem_filter.mp hp
        exact ⟨(hA p hpA).1, (hA p hpA).2.2.1, hqp⟩
      _ ≤ w / w ^ θ :=
        div_le_div_of_nonneg_left hw0.le (Real.rpow_pos_of_pos hw0 _)
          (mem_roughFactors.mp hq).2.le
      _ = w ^ (1 - θ) := by rw [Real.rpow_sub hw0, Real.rpow_one]
  calc
    (A.card : ℝ) ≤ (((roughFactors M w θ).biUnion B).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ q ∈ roughFactors M w θ, ((B q).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := roughFactors M w θ) (t := B))
    _ ≤ ∑ _q ∈ roughFactors M w θ, w ^ (1 - θ) := Finset.sum_le_sum hB
    _ = ((roughFactors M w θ).card : ℝ) * w ^ (1 - θ) := by simp
    _ ≤ (Real.log (M : ℝ) / (θ * Real.log w)) * w ^ (1 - θ) :=
      mul_le_mul_of_nonneg_right (card_roughFactors_le hM hw hθ)
        (Real.rpow_nonneg hw0.le _)
    _ = w ^ (1 - θ) * Real.log (M : ℝ) / (θ * Real.log w) := by ring

/-- The elementary finite bound for the verified eligible prime alphabet. -/
theorem card_roughPrimes_le {M : ℕ} {w θ : ℝ}
    (hM : 0 < M) (hw : 1 < w) (hθ : 0 < θ) :
    ((roughPrimes M w θ).card : ℝ) ≤
      w ^ (1 - θ) * Real.log (M : ℝ) / (θ * Real.log w) := by
  apply card_le_of_rough_predecessors hM hw hθ
  intro p hp
  obtain ⟨hpE, hpw, hpq⟩ := mem_roughPrimes.mp hp
  exact ⟨(CarmichaelPrimeAlphabet.prime_of_mem_E hpE).one_lt,
    (CarmichaelPrimeAlphabet.mem_E.mp hpE).2.2.1, hpw, hpq⟩

/-- A convenient finite form of the uniform estimate: the logarithmic
numerator is absorbed by `w ^ (θ / 2)`, and the denominator is at least one. -/
theorem card_roughPrimes_le_rpow_of_log_bounds {M : ℕ} {w θ : ℝ}
    (hM : 0 < M) (hw : 1 < w) (hθ : 0 < θ)
    (hlogM : Real.log (M : ℝ) ≤ w ^ (θ / 2))
    (hden : 1 ≤ θ * Real.log w) :
    ((roughPrimes M w θ).card : ℝ) ≤ w ^ (1 - θ / 2) := by
  have hw0 : 0 < w := zero_lt_one.trans hw
  have hlogM0 : 0 ≤ Real.log (M : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hM)
  calc
    ((roughPrimes M w θ).card : ℝ) ≤
        w ^ (1 - θ) * Real.log (M : ℝ) / (θ * Real.log w) :=
      card_roughPrimes_le hM hw hθ
    _ ≤ w ^ (1 - θ) * Real.log (M : ℝ) :=
      div_le_self (mul_nonneg (Real.rpow_nonneg hw0.le _) hlogM0) hden
    _ ≤ w ^ (1 - θ) * w ^ (θ / 2) :=
      mul_le_mul_of_nonneg_left hlogM (Real.rpow_nonneg hw0.le _)
    _ = w ^ (1 - θ / 2) := by
      rw [← Real.rpow_add hw0]
      congr 1
      ring

/-- An explicit uniform estimate. The sufficient threshold
`exp 1 ≤ log x` does not depend on `θ`, and no upper bound on `θ` is needed. -/
theorem card_roughPrimes_le_rpow_of_log_cutoff {M : ℕ} {x w θ : ℝ}
    (hθ : 0 < θ) (hx : Real.exp 1 ≤ Real.log x)
    (hM : 0 < M) (hMx : (M : ℝ) ≤ x)
    (hw : (Real.log x) ^ (2 / θ) ≤ w) :
    ((roughPrimes M w θ).card : ℝ) ≤ w ^ (1 - θ / 2) := by
  have hlogx1 : 1 < Real.log x :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le hx
  have hlogx0 : 0 < Real.log x := zero_lt_one.trans hlogx1
  have hw1 : 1 < w :=
    (Real.one_lt_rpow hlogx1 (div_pos (by norm_num) hθ)).trans_le hw
  have hexp : (2 / θ) * (θ / 2) = 1 := by field_simp
  have hlogxw : Real.log x ≤ w ^ (θ / 2) := by
    calc
      Real.log x = ((Real.log x) ^ (2 / θ)) ^ (θ / 2) := by
        rw [← Real.rpow_mul hlogx0.le, hexp, Real.rpow_one]
      _ ≤ w ^ (θ / 2) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hlogx0.le _) hw (by positivity)
  have hloglog : 1 ≤ Real.log (Real.log x) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlogw := Real.log_le_log (Real.rpow_pos_of_pos hlogx0 (2 / θ)) hw
  rw [Real.log_rpow hlogx0] at hlogw
  have hden' := mul_le_mul_of_nonneg_left hlogw hθ.le
  have hcancel : θ * ((2 / θ) * Real.log (Real.log x)) =
      2 * Real.log (Real.log x) := by field_simp
  rw [hcancel] at hden'
  apply card_roughPrimes_le_rpow_of_log_bounds hM hw1 hθ
  · exact (Real.log_le_log (by exact_mod_cast hM) hMx).trans hlogxw
  · linarith

/-- Eventually, uniformly over all positive labels `M ≤ x` and all
`w ≥ (log x) ^ (2 / θ)`, the rough count is at most `w ^ (1 - θ / 2)`.
In particular this applies throughout the requested range `0 < θ < 1`. -/
theorem eventually_card_roughPrimes_le_rpow {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ M : ℕ, 0 < M → (M : ℝ) ≤ x →
      ∀ w : ℝ, (Real.log x) ^ (2 / θ) ≤ w →
        ((roughPrimes M w θ).card : ℝ) ≤ w ^ (1 - θ / 2) := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (Filter.eventually_ge_atTop (Real.exp 1))] with x hx
  intro M hM hMx w hw
  exact card_roughPrimes_le_rpow_of_log_cutoff hθ hx hM hMx hw

/-- The eligible alphabet with an inclusive real height cutoff. -/
noncomputable def boundedPrimes (M : ℕ) (w : ℝ) : Finset ℕ := by
  classical
  exact (CarmichaelPrimeAlphabet.E M).filter (fun p => (p : ℝ) ≤ w)

@[simp] theorem mem_boundedPrimes {M p : ℕ} {w : ℝ} :
    p ∈ boundedPrimes M w ↔ p ∈ CarmichaelPrimeAlphabet.E M ∧ (p : ℝ) ≤ w := by
  classical
  simp [boundedPrimes]

/-- Even the trivial small-prime deletion costs at most its real cutoff,
with no floor or endpoint error. -/
theorem card_boundedPrimes_le (M : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ((boundedPrimes M w).card : ℝ) ≤ w := by
  have h := card_le_div_of_predecessor_dvd (q := 1) (by omega) hw
    (A := boundedPrimes M w) (fun p hp =>
      ⟨(CarmichaelPrimeAlphabet.prime_of_mem_E (mem_boundedPrimes.mp hp).1).one_lt,
        (mem_boundedPrimes.mp hp).2, one_dvd _⟩)
  simpa using h

/-- Eligible primes in `(w ^ a, w]` all of whose predecessor prime factors
are at most `p ^ ε`. The parameter `a` is a lower-cutoff exponent. -/
noncomputable def smoothPrimesAbove (M : ℕ) (w a ε : ℝ) : Finset ℕ := by
  classical
  exact (CarmichaelPrimeAlphabet.E M).filter (fun p =>
    w ^ a < (p : ℝ) ∧ (p : ℝ) ≤ w ∧
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (p : ℝ) ^ ε)

@[simp] theorem mem_smoothPrimesAbove {M p : ℕ} {w a ε : ℝ} :
    p ∈ smoothPrimesAbove M w a ε ↔ p ∈ CarmichaelPrimeAlphabet.E M ∧
      w ^ a < (p : ℝ) ∧ (p : ℝ) ≤ w ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (p : ℝ) ^ ε := by
  classical
  simp [smoothPrimesAbove]

/-- Every bounded eligible prime is either small, rough, or smooth relative
to its own size. Only the exponent comparison `θ ≤ a * ε` is used here. -/
theorem card_boundedPrimes_le_smooth_add {M : ℕ} {w a θ ε : ℝ}
    (hw : 1 < w) (hε : 0 ≤ ε) (hscale : θ ≤ a * ε) :
    (boundedPrimes M w).card ≤ (smoothPrimesAbove M w a ε).card +
      (boundedPrimes M (w ^ a)).card + (roughPrimes M w θ).card := by
  classical
  have hw0 : 0 < w := zero_lt_one.trans hw
  have hcover : boundedPrimes M w ⊆ smoothPrimesAbove M w a ε ∪
      (boundedPrimes M (w ^ a) ∪ roughPrimes M w θ) := by
    intro p hp
    obtain ⟨hpE, hpw⟩ := mem_boundedPrimes.mp hp
    by_cases hsmall : (p : ℝ) ≤ w ^ a
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (mem_boundedPrimes.mpr ⟨hpE, hsmall⟩))
    by_cases hrough : ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ w ^ θ < (q : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (mem_roughPrimes.mpr ⟨hpE, hpw, hrough⟩))
    apply Finset.mem_union_left _
    apply mem_smoothPrimesAbove.mpr
    refine ⟨hpE, lt_of_not_ge hsmall, hpw, ?_⟩
    intro q hq hqp
    have hqle : (q : ℝ) ≤ w ^ θ :=
      le_of_not_gt (fun hlt => hrough ⟨q, hq, hqp, hlt⟩)
    calc
      (q : ℝ) ≤ w ^ θ := hqle
      _ ≤ w ^ (a * ε) := Real.rpow_le_rpow_of_exponent_le hw.le hscale
      _ = (w ^ a) ^ ε := Real.rpow_mul hw0.le a ε
      _ ≤ (p : ℝ) ^ ε :=
        Real.rpow_le_rpow (Real.rpow_nonneg hw0.le _) (le_of_not_ge hsmall) hε
  have hcard := Finset.card_le_card hcover
  have houter := Finset.card_union_le (smoothPrimesAbove M w a ε)
    (boundedPrimes M (w ^ a) ∪ roughPrimes M w θ)
  have hinner := Finset.card_union_le (boundedPrimes M (w ^ a)) (roughPrimes M w θ)
  omega

/-- Finite extraction with any available rough-count bound `R`. -/
theorem sub_errors_le_card_smoothPrimesAbove {M : ℕ} {w a θ ε R : ℝ}
    (hw : 1 < w) (hε : 0 ≤ ε) (hscale : θ ≤ a * ε)
    (hR : ((roughPrimes M w θ).card : ℝ) ≤ R) :
    ((boundedPrimes M w).card : ℝ) - w ^ a - R ≤
      ((smoothPrimesAbove M w a ε).card : ℝ) := by
  have hcover : ((boundedPrimes M w).card : ℝ) ≤
      ((smoothPrimesAbove M w a ε).card : ℝ) +
        ((boundedPrimes M (w ^ a)).card : ℝ) + ((roughPrimes M w θ).card : ℝ) := by
    exact_mod_cast card_boundedPrimes_le_smooth_add hw hε hscale
  have hsmall := card_boundedPrimes_le M (Real.rpow_nonneg (zero_lt_one.trans hw).le a)
  linarith

/-- Unconditional finite extraction with the elementary logarithmic error. -/
theorem sub_log_error_le_card_smoothPrimesAbove {M : ℕ} {w a θ ε : ℝ}
    (hM : 0 < M) (hw : 1 < w) (hθ : 0 < θ)
    (hε : 0 ≤ ε) (hscale : θ ≤ a * ε) :
    ((boundedPrimes M w).card : ℝ) - w ^ a -
        w ^ (1 - θ) * Real.log (M : ℝ) / (θ * Real.log w) ≤
      ((smoothPrimesAbove M w a ε).card : ℝ) :=
  sub_errors_le_card_smoothPrimesAbove hw hε hscale (card_roughPrimes_le hM hw hθ)

/-- Finite dense-alphabet extraction. The explicit margin hypothesis ensures
that deleting the small and rough primes still leaves more than `w ^ (1 - 2η)`
primes with smooth predecessors. -/
theorem dense_extraction {M : ℕ} {w θ η ε : ℝ}
    (hw : 1 < w) (hε : 0 ≤ ε) (hscale : θ ≤ (1 - 2 * η) * ε)
    (hrough : ((roughPrimes M w θ).card : ℝ) ≤ w ^ (1 - θ / 2))
    (hdense : w ^ (1 - η) < ((boundedPrimes M w).card : ℝ))
    (hmargin : 2 * w ^ (1 - 2 * η) + w ^ (1 - θ / 2) ≤ w ^ (1 - η)) :
    w ^ (1 - 2 * η) < ((smoothPrimesAbove M w (1 - 2 * η) ε).card : ℝ) := by
  have hextract := sub_errors_le_card_smoothPrimesAbove hw hε hscale hrough
  linarith

/-- The deletion errors are eventually smaller than the dense-alphabet
budget when `η > 0` and `2η < θ`. This is only a comparison of real powers. -/
theorem eventually_dense_extraction_margin {η θ : ℝ}
    (hη : 0 < η) (hsep : 2 * η < θ) :
    ∀ᶠ w : ℝ in Filter.atTop,
      2 * w ^ (1 - 2 * η) + w ^ (1 - θ / 2) ≤ w ^ (1 - η) := by
  have hgap : 0 < θ / 2 - η := by linarith
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_neg_atTop hη).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    (tendsto_rpow_neg_atTop hgap).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with w hw hsmall hrough
  have hw0 : 0 < w := zero_lt_one.trans hw
  have hsmall_eq : w ^ (1 - 2 * η) = w ^ (1 - η) * w ^ (-η) := by
    rw [← Real.rpow_add hw0]
    congr 1
    ring
  have hrough_eq : w ^ (1 - θ / 2) =
      w ^ (1 - η) * w ^ (-(θ / 2 - η)) := by
    rw [← Real.rpow_add hw0]
    congr 1
    ring
  have hsum : 2 * w ^ (-η) + w ^ (-(θ / 2 - η)) ≤ 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hw0.le (1 - η))
  rw [hsmall_eq, hrough_eq]
  nlinarith

/-- Eventual smooth-predecessor necessity from a dense bounded alphabet.
Uniformly for positive `M ≤ x` and `w ≥ (log x) ^ (2 / θ)`, if the alphabet
has more than `w ^ (1 - η)` primes below `w`, then more than `w ^ (1 - 2η)`
of them lie above `w ^ (1 - 2η)` and have every predecessor prime factor at
most `p ^ ε`. Density is a hypothesis, not an asserted distribution result. -/
theorem eventually_dense_smooth_extraction {η θ ε : ℝ}
    (hη : 0 < η) (hηhalf : η < 1 / 2) (hsep : 2 * η < θ)
    (hscale : θ / (1 - 2 * η) ≤ ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ M : ℕ, 0 < M → (M : ℝ) ≤ x →
      ∀ w : ℝ, (Real.log x) ^ (2 / θ) ≤ w →
        w ^ (1 - η) < ((boundedPrimes M w).card : ℝ) →
          w ^ (1 - 2 * η) <
            ((smoothPrimesAbove M w (1 - 2 * η) ε).card : ℝ) := by
  have hθ : 0 < θ := by linarith
  have ha : 0 < 1 - 2 * η := by linarith
  have hε : 0 ≤ ε := (div_pos hθ ha).le.trans hscale
  have hscale' : θ ≤ (1 - 2 * η) * ε := by
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hscale
  obtain ⟨W, hW⟩ := Filter.eventually_atTop.mp (eventually_dense_extraction_margin hη hsep)
  have ht : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ (2 / θ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (div_pos (by norm_num) hθ)).comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually
    (Filter.eventually_ge_atTop (Real.exp 1)),
    ht.eventually (Filter.eventually_ge_atTop (max W 2))] with x hx hxW
  intro M hM hMx w hw hdense
  have hWw : W ≤ w := (le_max_left W 2).trans (hxW.trans hw)
  have hw1 : 1 < w := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    ((le_max_right W 2).trans (hxW.trans hw))
  exact dense_extraction hw1 hε hscale'
    (card_roughPrimes_le_rpow_of_log_cutoff hθ hx hM hMx hw) hdense (hW w hWw)

end CarmichaelRoughPredecessor
