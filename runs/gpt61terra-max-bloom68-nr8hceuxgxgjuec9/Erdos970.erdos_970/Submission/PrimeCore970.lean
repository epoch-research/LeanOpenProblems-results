import Submission.ChebyshevSieve970

/-!
# A prime-counting refinement of the subexponential Jacobsthal bound

The partial sieve only pays `2 ^ card Q`, where `Q` is the set of core primes.
Counting that set by `π(t)` instead of the mod-6 wheel gives
`C * (k+1) * (π(ceil(k^α))+1) * 2 ^ π(ceil(k^α))`.  An explicit
Chebyshev estimate for `π` and an elementary logarithm-versus-power bound
yield the stronger form
`h(k) ≤ exp(A * k^α / log(k+1))`, for all exponents
`exp(-1 / log 4) < α ≤ 1`, with `A` depending on `α`.

These are partial unconditional bounds and do not use the conjectural targets.
-/
open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Kanold Erdos970Subexp Erdos970GeneralSieve Erdos970ChebyshevSieve
namespace Erdos970PrimeCore

/-- The partial-sieve length with a reciprocal-gap multiplier `B`. -/
def primeSieveLength (B k t : ℕ) : ℕ :=
  B * (k + 1) * (Nat.primeCounting t + 1) * 2 ^ (Nat.primeCounting t)

/-- A fixed reciprocal-mass gap turns the partial sieve into a uniform
interval bound.  Both the polynomial factor and the exponent use `π(t)`,
which bounds the number of core primes. -/
theorem isBound_of_tail_prime (B k t : ℕ)
    (htail : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → R.card ≤ k →
      (∀ p ∈ R, t < p) →
      (1 : ℚ) ≤ (B : ℚ) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹)) :
    IsJacobsthalBound k (primeSieveLength B k t) := by
  classical
  apply (int_iff_nat_starts k (primeSieveLength B k t)).mpr
  intro n hn hcard a
  by_contra hno
  let P := n.primeFactors
  let Q := P.filter (fun p ↦ p ≤ t)
  let R := P.filter (fun p ↦ t < p)
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp ↦ hP p (Finset.mem_filter.mp hp).1
  have hR : ∀ p ∈ R, p.Prime := fun p hp ↦ hP p (Finset.mem_filter.mp hp).1
  have hRcard : R.card ≤ k := (Finset.card_filter_le P _).trans hcard
  have hQprime : Q.card ≤ Nat.primeCounting t := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2, hQ p hp⟩
  have hdisj : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro p hp hpr
    have hpq := (Finset.mem_filter.mp hp).2
    have hpr := (Finset.mem_filter.mp hpr).2
    omega
  have cover : ∀ x ∈ Ico a (a + primeSieveLength B k t),
      (∃ q ∈ Q, q ∣ x) ∨ (∃ p ∈ R, p ∣ x) := by
    intro x hx
    obtain ⟨p, hpP, hpx⟩ := interval_prime_cover n a (primeSieveLength B k t) hn hno x hx
    by_cases hp : p ≤ t
    · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨hpP, hp⟩, hpx⟩
    · exact Or.inr ⟨p, Finset.mem_filter.mpr ⟨hpP, by omega⟩, hpx⟩
  have hsieve := partial_sieve_cover Q R hQ hR hdisj a (primeSieveLength B k t) cover
  have hgap := htail R hR hRcard (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hden := density_lower Q (fun q hq ↦ (hQ q hq).two_le)
  have hden0 : 0 ≤ density Q := density_nonneg (fun q hq ↦ (hQ q hq).two_le)
  have hden1 : (1 : ℚ) ≤ ((Nat.primeCounting t : ℚ) + 1) * density Q := by
    have hQtQ : (Q.card : ℚ) ≤ Nat.primeCounting t := by exact_mod_cast hQprime
    nlinarith [mul_nonneg (sub_nonneg.mpr hQtQ) hden0]
  have hpair : (1 : ℚ) ≤ (((Nat.primeCounting t : ℚ) + 1) * density Q) *
      ((B : ℚ) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹)) :=
    one_le_mul_of_one_le_of_one_le hden1 hgap
  have hpow : (2 : ℚ) ^ Q.card ≤ (2 : ℚ) ^ (Nat.primeCounting t) :=
    pow_le_pow_right₀ (by norm_num) hQprime
  have hRcardQ : (R.card : ℚ) ≤ k := by exact_mod_cast hRcard
  have hpairMul := mul_le_mul_of_nonneg_right hpair
    (show (0 : ℚ) ≤ ((k : ℚ) + 1) * (2 : ℚ) ^ (Nat.primeCounting t) by positivity)
  have hpowMul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℚ) ≤ (k : ℚ) + 1)
  have hcardMul := mul_le_mul_of_nonneg_right (by linarith :
    (R.card : ℚ) + 1 ≤ (k : ℚ) + 1) (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ Q.card)
  have hLcast : (primeSieveLength B k t : ℚ) =
      (B : ℚ) * ((k : ℚ) + 1) * ((Nat.primeCounting t : ℚ) + 1) * (2 : ℚ) ^ (Nat.primeCounting t) := by
    simp only [primeSieveLength, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one]
  have hLfact : (primeSieveLength B k t : ℚ) * density Q *
      (1 - ∑ p ∈ R, (p : ℚ)⁻¹) =
      (((Nat.primeCounting t : ℚ) + 1) * density Q) * ((B : ℚ) *
        (1 - ∑ p ∈ R, (p : ℚ)⁻¹)) *
        (((k : ℚ) + 1) * (2 : ℚ) ^ (Nat.primeCounting t)) := by
    rw [hLcast]
    ring
  rw [hLfact] at hsieve
  nlinarith

/-- Extend a large-`k` prime-core estimate to all `k` with the explicit
multiplier `2^K + D + 1`.  The proof keeps `K` symbolic. -/
lemma uniformize_prime_sieve_bound_explicit (D K : ℕ) (s : ℕ → ℕ)
    (hlarge : ∀ k : ℕ, K ≤ k →
      jacobsthalFunction k ≤ D * (k + 1) * (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k))) :
    ∀ k : ℕ, jacobsthalFunction k ≤ (2 ^ K + (D + 1)) * (k + 1) *
      (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k)) := by
  let B : ℕ := 2 ^ K
  let C : ℕ := B + (D + 1)
  have hCB : B ≤ C := Nat.le_add_right B (D + 1)
  have hCsucc : D + 1 ≤ C := Nat.le_add_left (D + 1) B
  have hCD : D ≤ C := (Nat.le_succ D).trans hCsucc
  change ∀ k : ℕ, jacobsthalFunction k ≤ C * (k + 1) *
    (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k))
  intro k
  by_cases hklarge : K ≤ k
  · have h := hlarge k hklarge
    calc
      jacobsthalFunction k ≤ D * (k + 1) * (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k)) := h
      _ ≤ C * (k + 1) * (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k)) := by gcongr
  · have hk : k ≤ K := (Nat.lt_of_not_ge hklarge).le
    have hkpow : 2 ^ k ≤ B := Nat.pow_le_pow_right (by decide) hk
    calc
      jacobsthalFunction k ≤ 2 ^ k := jacobsthalFunction_le_two_pow k
      _ ≤ B := hkpow
      _ ≤ C := hCB
      _ ≤ C * (k + 1) := Nat.le_mul_of_pos_right C (by omega)
      _ ≤ C * (k + 1) * (Nat.primeCounting (s k) + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ C * (k + 1) * (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k)) :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

/-- The existential version of the same uniformization. -/
lemma uniformize_prime_sieve_bound (D K : ℕ) (s : ℕ → ℕ)
    (hlarge : ∀ k : ℕ, K ≤ k →
      jacobsthalFunction k ≤ D * (k + 1) *
        (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k))) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) *
        (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k)) := by
  refine ⟨2 ^ K + (D + 1), by positivity, ?_⟩
  exact uniformize_prime_sieve_bound_explicit D K s hlarge

/-- Both the core factor and the exponent can be bounded by the actual
number of primes up to the cutoff. -/
theorem uniform_prime_core (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log 4 * Real.log (1 / α) < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) * (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
          2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
  obtain ⟨B, M, hBpos, hM, htail⟩ := cheb_eventual_gap α hα hα1 hcrit
  apply uniformize_prime_sieve_bound B (2 ^ M) (fun k ↦ ⌈(k : ℝ) ^ α⌉₊)
  intro k hk
  have hklog : M ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have hkpos : 0 < k := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hk
  have hsieve := isBound_of_tail_prime B k (cutoffReal α k) (htail k hklog)
  have hfun : jacobsthalFunction k ≤ primeSieveLength B k (cutoffReal α k) :=
    Nat.sInf_le hsieve
  have ht : cutoffReal α k ≤ ⌈(k : ℝ) ^ α⌉₊ :=
    Nat.cast_le.mp ((cutoffReal_le_rpow α hα.le k hkpos).trans (Nat.le_ceil _))
  have hpi : Nat.primeCounting (cutoffReal α k) ≤
      Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ := Nat.monotone_primeCounting ht
  calc
    jacobsthalFunction k ≤ primeSieveLength B k (cutoffReal α k) := hfun
    _ ≤ B * (k + 1) * (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
      unfold primeSieveLength
      gcongr
      norm_num


/-- For all `t ≥ 2`, the number of primes up to `t` is at most `6t/log t`. -/
lemma pi_le_six (t : ℕ) (ht : 2 ≤ t) :
    (Nat.primeCounting t : ℝ) ≤ 6 * t / Real.log t := by
  have htR : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hlog : 0 < Real.log t := Real.log_pos htR
  have hcheb := Chebyshev.pi_le_log4_mul_div htR
  simp only [Nat.floor_natCast] at hcheb
  have hlog4 : Real.log 4 ≤ 2 := by linarith [log_four_bound]
  have hsqrt : Real.sqrt t * Real.log t ≤ 2 * (t : ℝ) := by
    have hl := Real.log_le_rpow_div ht0 (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at hl
    have hm := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg t)
    have hs := Real.sq_sqrt ht0
    nlinarith
  have hfirst : Real.log 4 * (t : ℝ) / Real.log (Real.sqrt t) ≤
      4 * (t : ℝ) / Real.log t := by
    rw [Real.log_sqrt ht0]
    have heq : Real.log 4 * (t : ℝ) / (Real.log t / 2) =
        (2 * Real.log 4 * t) / Real.log t := by ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ hlog.le
    nlinarith
  have hsecond : Real.sqrt t ≤ 2 * (t : ℝ) / Real.log t :=
    (le_div_iff₀ hlog).mpr hsqrt
  have heq : 4 * (t : ℝ) / Real.log t + 2 * (t : ℝ) / Real.log t =
      6 * (t : ℝ) / Real.log t := by ring
  linarith

/-- Prime-counting bound at a real-power cutoff, with the denominator
expressed as `log(k+1)`. -/
lemma pi_at_power_cutoff (α : ℝ) (hα : 0 < α) (k : ℕ) (hk : 0 < k) :
    (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ : ℝ) ≤
      (24 / α) * (k : ℝ) ^ α / Real.log ((k : ℝ) + 1) := by
  by_cases hkone : k = 1
  · subst k
    simp only [Nat.cast_one, Real.one_rpow, Nat.ceil_one, Nat.primeCounting_one, Nat.cast_zero]
    positivity
  have hk2 : 2 ≤ k := by omega
  have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk0 : (0 : ℝ) < k := by linarith
  have hlogplus : 0 < Real.log ((k : ℝ) + 1) := Real.log_pos (by linarith)
  let X : ℝ := (k : ℝ) ^ α
  let t : ℕ := ⌈X⌉₊
  have hX1 : 1 < X := Real.one_lt_rpow hkR hα
  have ht : 2 ≤ t := by
    have ht1 : 1 < t := (Nat.lt_ceil).mpr (by simpa using hX1)
    omega
  have htR : (t : ℝ) ≤ 2 * X := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ X by linarith)).le
    change (t : ℝ) ≤ X + 1 at hceil
    linarith
  have hlogk : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log k := by
    calc
      Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log k := by rw [Real.log_pow]; norm_num
  have hlogt : (α / 2) * Real.log ((k : ℝ) + 1) ≤ Real.log t := by
    have hXt : X ≤ (t : ℝ) := Nat.le_ceil X
    have hlogXt := Real.log_le_log (Real.rpow_pos_of_pos hk0 α) hXt
    change Real.log ((k : ℝ) ^ α) ≤ Real.log t at hlogXt
    rw [Real.log_rpow hk0] at hlogXt
    have hh := mul_le_mul_of_nonneg_left hlogk hα.le
    nlinarith
  have hdenpos : 0 < (α / 2) * Real.log ((k : ℝ) + 1) := by positivity
  have hnumer : 6 * (t : ℝ) ≤ 12 * X := by linarith
  have hpi := pi_le_six t ht
  calc
    (Nat.primeCounting t : ℝ) ≤ 6 * t / Real.log t := hpi
    _ ≤ (12 * X) / ((α / 2) * Real.log ((k : ℝ) + 1)) :=
      div_le_div₀ (by positivity) hnumer hdenpos hlogt
    _ = (24 / α) * X / Real.log ((k : ℝ) + 1) := by ring


/-- For fixed positive `α ≤ 1`, a squared logarithm is bounded by `k^α`. -/
lemma log_sq_le_rpow (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) (hk : 0 < k) :
    (Real.log ((k : ℝ) + 1)) ^ 2 ≤ (8 / α ^ 2) * (k : ℝ) ^ α := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hplus : 0 < (k : ℝ) + 1 := by positivity
  have hlog : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpow2 : (2 : ℝ) ^ α ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hα1
    simpa using h
  have hpow : ((k : ℝ) + 1) ^ α ≤ 2 * (k : ℝ) ^ α := by
    calc
      ((k : ℝ) + 1) ^ α ≤ (2 * (k : ℝ)) ^ α :=
        Real.rpow_le_rpow (by positivity) (by linarith) hα.le
      _ = (2 : ℝ) ^ α * (k : ℝ) ^ α := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (k : ℝ) ^ α := mul_le_mul_of_nonneg_right hpow2 (by positivity)
  have hl := Real.log_le_rpow_div hplus.le (show 0 < α / 2 by positivity)
  have hsq := pow_le_pow_left₀ hlog hl 2
  have hy : (((k : ℝ) + 1) ^ (α / 2)) ^ 2 = ((k : ℝ) + 1) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hplus.le]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have heq : (((k : ℝ) + 1) ^ (α / 2) / (α / 2)) ^ 2 =
      (4 / α ^ 2) * (((k : ℝ) + 1) ^ α) := by rw [div_pow, hy]; ring
  rw [heq] at hsq
  have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4 / α ^ 2 by positivity)
  have hring : (4 / α ^ 2) * (2 * (k : ℝ) ^ α) =
      (8 / α ^ 2) * (k : ℝ) ^ α := by ring
  linarith

/-- There are at most `t` primes at most `t`. -/
lemma primeCounting_le_self (t : ℕ) : Nat.primeCounting t ≤ t := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE t ⊆ Icc 1 t := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  have h := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at h
  omega

/-- A simpler polynomial factor for the prime-counting core bound. -/
theorem uniform_prime_bound (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log 4 * Real.log (1 / α) < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) ^ 2 *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
  obtain ⟨C, hC, hbound⟩ := uniform_prime_core α hα hα1 hcrit
  refine ⟨C, hC, ?_⟩
  intro k
  calc
    jacobsthalFunction k ≤ C * (k + 1) * (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := hbound k
    _ ≤ C * (k + 1) * (k + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
      gcongr
      exact (primeCounting_le_self _).trans (ceil_rpow_le_self α hα hα1 k)
    _ = C * (k + 1) ^ 2 * 2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by ring

/-- Absorb the polynomial factor, and use the explicit Chebyshev bound on
`π`, obtaining a logarithmic saving in the exponent. -/
theorem exp_log_of_uniform_prime (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hbound : ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) ^ 2 *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊)) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * ((k : ℝ) ^ α / Real.log ((k : ℝ) + 1))) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  refine ⟨2 * (C : ℝ) / α + 16 / α ^ 2 + 24 / α, by positivity, ?_⟩
  intro k hk
  let X : ℝ := (k : ℝ) ^ α
  let L : ℝ := Real.log ((k : ℝ) + 1)
  let Z : ℝ := X / L
  let q : ℕ := ⌈X⌉₊
  let e : ℕ := Nat.primeCounting q
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hX : (1 : ℝ) ≤ X := Real.one_le_rpow hk1 hα.le
  have hX0 : 0 ≤ X := by linarith
  have hZ : 0 ≤ Z := div_nonneg hX0 hL.le
  have hlog := log_add_one_le_rpow α hα hα1 k hk
  change L ≤ (2 / α) * X at hlog
  have hZlow : α / 2 ≤ Z := by
    apply (le_div_iff₀ hL).mpr
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ α / 2 by positivity)
    have heq : (α / 2) * ((2 / α) * X) = X := by field_simp
    linarith
  have hconst : (C : ℝ) ≤ Real.exp ((2 * (C : ℝ) / α) * Z) := by
    have hcoeff : 0 ≤ 2 * (C : ℝ) / α := by positivity
    have hh := mul_le_mul_of_nonneg_left hZlow hcoeff
    have heq : (2 * (C : ℝ) / α) * (α / 2) = (C : ℝ) := by field_simp
    have hCZ : (C : ℝ) ≤ (2 * (C : ℝ) / α) * Z := by linarith
    calc
      (C : ℝ) ≤ Real.exp (C : ℝ) := by linarith [Real.add_one_le_exp (C : ℝ)]
      _ ≤ Real.exp ((2 * (C : ℝ) / α) * Z) := Real.exp_le_exp.mpr hCZ
  have hpoly : ((k : ℝ) + 1) ^ 2 ≤ Real.exp ((16 / α ^ 2) * Z) := by
    have hsq := log_sq_le_rpow α hα hα1 k hk
    change L ^ 2 ≤ (8 / α ^ 2) * X at hsq
    have hm : 2 * L ≤ (16 / α ^ 2) * Z := by
      dsimp [Z]
      rw [show (16 / α ^ 2) * (X / L) = ((16 / α ^ 2) * X) / L by ring]
      apply (le_div_iff₀ hL).mpr
      have heq : (16 / α ^ 2) * X = 2 * ((8 / α ^ 2) * X) := by ring
      nlinarith
    calc
      ((k : ℝ) + 1) ^ 2 = Real.exp (2 * L) := by
        have hh := Real.exp_nat_mul L 2
        dsimp [L] at hh
        rw [Real.exp_log (show (0 : ℝ) < (k : ℝ) + 1 by positivity)] at hh
        exact hh.symm
      _ ≤ Real.exp ((16 / α ^ 2) * Z) := Real.exp_le_exp.mpr hm
  have hpi := pi_at_power_cutoff α hα k hk
  change (e : ℝ) ≤ (24 / α) * X / L at hpi
  have hpiZ : (e : ℝ) ≤ (24 / α) * Z := by
    dsimp [Z]
    convert hpi using 1; ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hpow : (2 : ℝ) ^ e ≤ Real.exp ((24 / α) * Z) := by
    calc
      (2 : ℝ) ^ e = Real.exp ((e : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp ((24 / α) * Z) := Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
        linarith)
  have hreal : (jacobsthalFunction k : ℝ) ≤
      (C : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ e := by
    have hh := hbound k
    change jacobsthalFunction k ≤ C * (k + 1) ^ 2 * 2 ^ e at hh
    exact_mod_cast hh
  calc
    (jacobsthalFunction k : ℝ) ≤
        (C : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ e := hreal
    _ ≤ Real.exp ((2 * (C : ℝ) / α) * Z) * Real.exp ((16 / α ^ 2) * Z) *
        Real.exp ((24 / α) * Z) := by gcongr
    _ = Real.exp ((2 * (C : ℝ) / α + 16 / α ^ 2 + 24 / α) * Z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- General Chebyshev-range bound with the number of core primes in the
exponent.  The threshold is approximately `0.4860967891`. -/
theorem uniform_prime_core_above_threshold (α : ℝ)
    (hα : Real.exp (-(1 / Real.log 4)) < α) (hα1 : α ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) * (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊) := by
  have hc := log_condition_of_exp_lt α hα
  exact uniform_prime_core α hc.1 hα1 hc.2

/-- The corresponding interval statement, not just a bound on the infimum. -/
theorem uniform_prime_interval_above_threshold (α : ℝ)
    (hα : Real.exp (-(1 / Real.log 4)) < α) (hα1 : α ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      IsJacobsthalBound k (C * (k + 1) *
        (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ α⌉₊)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_prime_core_above_threshold α hα hα1
  exact ⟨C, hC, fun k ↦ (bound_iff_function_le _ _).mpr (hbound k)⟩

/-- For every exponent satisfying the logarithmic criterion, the stronger
`exp(O(k^α / log(k+1)))` estimate holds. -/
theorem uniform_exp_log_bound (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log 4 * Real.log (1 / α) < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * ((k : ℝ) ^ α / Real.log ((k : ℝ) + 1))) :=
  exp_log_of_uniform_prime α hα hα1 (uniform_prime_bound α hα hα1 hcrit)

/-- Equivalent convenient parameterization of the Chebyshev exponent range. -/
theorem uniform_exp_log_above_threshold (α : ℝ)
    (hα : Real.exp (-(1 / Real.log 4)) < α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * ((k : ℝ) ^ α / Real.log ((k : ℝ) + 1))) := by
  have hc := log_condition_of_exp_lt α hα
  exact uniform_exp_log_bound α hc.1 hα1 hc.2

/-- A fixed numerical bound with `α = 0.4861 < 1/2`. -/
theorem uniform_prime_4861 :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) *
        (Nat.primeCounting ⌈(k : ℝ) ^ ((4861 : ℝ) / 10000)⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ ((4861 : ℝ) / 10000)⌉₊) :=
  uniform_prime_core _ (by norm_num) (by norm_num) crit_4861

/-- The concrete `0.4861` estimate is an actual interval bound. -/
theorem uniform_interval_4861 :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      IsJacobsthalBound k (C * (k + 1) *
        (Nat.primeCounting ⌈(k : ℝ) ^ ((4861 : ℝ) / 10000)⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ ((4861 : ℝ) / 10000)⌉₊)) := by
  obtain ⟨C, hC, hbound⟩ := uniform_prime_4861
  exact ⟨C, hC, fun k ↦ (bound_iff_function_le _ _).mpr (hbound k)⟩

/-- A fixed-power subexponential bound with a logarithmic saving. -/
theorem exp_log_4861 :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * ((k : ℝ) ^ ((4861 : ℝ) / 10000) /
          Real.log ((k : ℝ) + 1))) :=
  uniform_exp_log_bound _ (by norm_num) (by norm_num) crit_4861

/-- The elementary dyadic tail estimate also gives an explicit prime-core
interval bound, at the exceptionally large stated threshold. -/
theorem near_limit_prime_interval_explicit (k : ℕ) (hk : 100000000 ≤ Nat.log 2 k) :
    IsJacobsthalBound k (primeSieveLength 4194304 k (cutoffNearLimit k)) := by
  apply isBound_of_tail_prime
  intro R hR hcard hlo
  have h := tail_reciprocal_near_limit k hk R hR hcard hlo
  norm_num
  linarith

/-- Fully explicit large-`k` prime-core bound at exponent `0.606531`. -/
theorem near_limit_prime_function_explicit (k : ℕ) (hk : 100000000 ≤ Nat.log 2 k) :
    jacobsthalFunction k ≤ 4194304 * (k + 1) *
      (Nat.primeCounting ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ + 1) *
      2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊) := by
  have hkpos : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    subst k
    simp at hk
  have ht := cutoffNearLimit_le_ceil k hkpos
  have hpi := Nat.monotone_primeCounting ht
  have hbound : jacobsthalFunction k ≤ primeSieveLength 4194304 k (cutoffNearLimit k) :=
    Nat.sInf_le (near_limit_prime_interval_explicit k hk)
  calc
    jacobsthalFunction k ≤ primeSieveLength 4194304 k (cutoffNearLimit k) := hbound
    _ ≤ 4194304 * (k + 1) *
        (Nat.primeCounting ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ + 1) *
        2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊) := by
      unfold primeSieveLength
      gcongr
      norm_num

/-- A fully explicit uniform constant, represented parametrically so Lean
never attempts to evaluate the gigantic double exponential. -/
theorem near_limit_uniform_explicit (m : ℕ) (hm : 100000000 ≤ m) (k : ℕ) :
    jacobsthalFunction k ≤ (2 ^ (2 ^ m) + (4194304 + 1)) * (k + 1) *
      (Nat.primeCounting ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ + 1) *
      2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊) := by
  let K : ℕ := 2 ^ m
  let s : ℕ → ℕ := fun k ↦ ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊
  have hlarge : ∀ k : ℕ, K ≤ k → jacobsthalFunction k ≤
      4194304 * (k + 1) * (Nat.primeCounting (s k) + 1) * 2 ^ (Nat.primeCounting (s k)) := by
    intro k hk
    have hklog : 100000000 ≤ Nat.log 2 k :=
      hm.trans (Nat.le_log_of_pow_le (by decide : 1 < 2) hk)
    exact near_limit_prime_function_explicit k hklog
  exact uniformize_prime_sieve_bound_explicit 4194304 K s hlarge k

/-- The explicit uniform family also gives interval bounds for every `k`. -/
theorem near_limit_uniform_interval_explicit (m : ℕ) (hm : 100000000 ≤ m) (k : ℕ) :
    IsJacobsthalBound k ((2 ^ (2 ^ m) + (4194304 + 1)) * (k + 1) *
      (Nat.primeCounting ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊ + 1) *
      2 ^ (Nat.primeCounting ⌈(k : ℝ) ^ ((606531 : ℝ) / 1000000)⌉₊)) :=
  (bound_iff_function_le _ _).mpr (near_limit_uniform_explicit m hm k)

#print axioms isBound_of_tail_prime
#print axioms uniformize_prime_sieve_bound_explicit
#print axioms uniform_prime_core
#print axioms pi_le_six
#print axioms pi_at_power_cutoff
#print axioms log_sq_le_rpow
#print axioms primeCounting_le_self
#print axioms uniform_prime_bound
#print axioms exp_log_of_uniform_prime
#print axioms uniform_prime_core_above_threshold
#print axioms uniform_prime_interval_above_threshold
#print axioms uniform_exp_log_bound
#print axioms uniform_exp_log_above_threshold
#print axioms uniform_prime_4861
#print axioms uniform_interval_4861
#print axioms exp_log_4861
#print axioms near_limit_prime_interval_explicit
#print axioms near_limit_prime_function_explicit
#print axioms near_limit_uniform_explicit
#print axioms near_limit_uniform_interval_explicit
end Erdos970PrimeCore
