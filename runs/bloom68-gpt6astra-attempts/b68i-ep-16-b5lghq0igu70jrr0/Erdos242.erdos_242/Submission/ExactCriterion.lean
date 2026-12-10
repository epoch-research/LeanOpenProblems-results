import Mathlib

/-!
# Exact, finite criteria for strict three-unit-fraction solutions

Independent of `Submission.Spec`.  `D` is the strict-order predicate from
`Erdos242Investigation.lean`, copied here so this file imports only Mathlib.
The equivalences below are criteria, not proofs that their certificates exist
for every prime (and in particular not a proof of Erdős–Straus).

Main results in namespace `Erdos242Exact`:
* `D_iff_divisor_pair`: the full positive-divisor criterion for primes `1 mod 4`;
* `fixed_least_denominator_iff`: necessity and sufficiency at a specified `s`;
* `D_iff_divisorSearch`, `divisorTest_eq_true`: a complete bounded search;
* `D_iff_factorSearch`, `factorTest_eq_true`: a second exact finite criterion,
  valid for every positive integer, using `(k*y-n*s)*(k*z-n*s)=(n*s)^2`.

The prime necessity proof uses an elementary least-denominator bound and gcd
reduction of the remaining two fractions, not assumed Rosati parametrizations.
Constructor quotients are always named by divisibility witnesses.
-/

namespace Erdos242Exact

/-- Strictly ordered positive denominators. -/
def D (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- The polynomial form of the equation, without natural-number division. -/
lemma equation_iff {n s y z : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hy : 0 < y) (hz : 0 < z) :
    (4 / n : ℚ) = 1 / s + 1 / y + 1 / z ↔
      4 * s * y * z = n * (y * z + s * z + s * y) := by
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hs0 : (s : ℚ) ≠ 0 := by positivity
  have hy0 : (y : ℚ) ≠ 0 := by positivity
  have hz0 : (z : ℚ) ≠ 0 := by positivity
  constructor
  · intro h
    field_simp at h
    rw [add_mul] at h
    exact_mod_cast h
  · intro h
    field_simp
    rw [add_mul]
    exact_mod_cast h

/-- Elementary bounds for the least denominator in any strict solution. -/
lemma least_denominator_bounds {n s y z : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hsy : s < y) (hyz : y < z)
    (he : (4 / n : ℚ) = 1 / s + 1 / y + 1 / z) :
    n < 4 * s ∧ 4 * s < 3 * n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  have hyq : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
  have hzq : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
  have hys : (1 / y : ℚ) < 1 / s :=
    one_div_lt_one_div_of_lt hsq (by exact_mod_cast hsy)
  have hzs : (1 / z : ℚ) < 1 / s :=
    one_div_lt_one_div_of_lt hsq (by exact_mod_cast (show s < z by omega))
  have hlo : (1 / s : ℚ) < 4 / n := by
    rw [he]
    have := one_div_pos.mpr hyq
    have := one_div_pos.mpr hzq
    linarith
  have hsum : (3 / s : ℚ) = 1 / s + 1 / s + 1 / s := by ring
  have hhi : (4 / n : ℚ) < 3 / s := by linarith [he]
  have hlo' := (div_lt_div_iff₀ hsq hnq).mp hlo
  have hhi' := (div_lt_div_iff₀ hnq hsq).mp hhi
  constructor
  · have hlo'' : (n : ℚ) < 4 * s := by simpa only [one_mul] using hlo'
    exact_mod_cast hlo''
  · exact_mod_cast hhi'

/-- A bounded pair of positive factors of `(n*s)^2`.

The congruences name the future denominator quotients. `k*s < A+n*s`
is exactly the condition that the recovered second denominator exceeds `s`;
`A < B` is exactly the strict ordering of the last two denominators.
All searched quantities are explicitly bounded.
-/
def FactorPair (n s A B : ℕ) : Prop :=
  0 < s ∧ s < n ∧ n < 4 * s ∧ 4 * s < 3 * n ∧
  0 < A ∧ A < B ∧ B ≤ (n * s) ^ 2 ∧
  A * B = (n * s) ^ 2 ∧
  (4 * s - n) ∣ A + n * s ∧
  (4 * s - n) ∣ B + n * s ∧
  (4 * s - n) * s < A + n * s

/-- A finite divisor-pair search, with no quotient expressions. -/
def FactorSearch (n : ℕ) : Prop :=
  ∃ s ∈ Finset.range n,
    ∃ A ∈ ((n * s) ^ 2).divisors,
      ∃ B ∈ ((n * s) ^ 2).divisors, FactorPair n s A B

/-- Extract the factor pair from a solution, preserving its least denominator. -/
theorem factorPair_of_solution {n s y z : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hsy : s < y) (hyz : y < z)
    (he : (4 / n : ℚ) = 1 / s + 1 / y + 1 / z) :
    FactorPair n s ((4 * s - n) * y - n * s)
      ((4 * s - n) * z - n * s) := by
  obtain ⟨hlo, hhi⟩ := least_denominator_bounds hn hs hsy hyz he
  have hy0 : 0 < y := by omega
  have hz0 : 0 < z := by omega
  have hpoly := (equation_iff hn hs hy0 hz0).mp he
  let k := 4 * s - n
  let N := n * s
  let A := k * y - N
  let B := k * z - N
  have hk : 0 < k := by dsimp [k]; omega
  have hkadd : k + n = 4 * s := Nat.sub_add_cancel (by omega)
  have htwo : k * y * z = N * (y + z) := by
    dsimp [N]
    nlinarith [congrArg (fun t : ℕ => t * y * z) hkadd]
  have hNy : N < k * y := by
    by_contra h
    have hm := Nat.mul_le_mul_right z (show k * y ≤ N by omega)
    have hp : 0 < N * y := by dsimp [N]; positivity
    nlinarith [htwo]
  have hNz : N < k * z := by
    by_contra h
    have hm := Nat.mul_le_mul_right y (show k * z ≤ N by omega)
    have hp : 0 < N * z := by dsimp [N]; positivity
    nlinarith [htwo]
  have hA : A + N = k * y := Nat.sub_add_cancel (by omega)
  have hB : B + N = k * z := Nat.sub_add_cancel (by omega)
  have hprod : (A + N) * (B + N) = k * k * y * z := by
    rw [hA, hB]
    ring
  have hAB : A * B = N ^ 2 := by
    nlinarith [congrArg (fun t : ℕ => k * t) htwo,
      congrArg (fun t : ℕ => N * t) hA,
      congrArg (fun t : ℕ => N * t) hB]
  have hApos : 0 < A := by dsimp [A]; omega
  have hAltB : A < B := by
    have := Nat.mul_lt_mul_of_pos_left hyz hk
    omega
  have hBbound : B ≤ N ^ 2 := by
    have : B ≤ A * B := by nlinarith
    simpa only [hAB] using this
  change FactorPair n s A B
  exact ⟨hs, by omega, hlo, hhi, hApos, hAltB, hBbound, hAB,
    ⟨y, hA⟩, ⟨z, hB⟩, by
      change k * s < A + N
      rw [hA]
      exact Nat.mul_lt_mul_of_pos_left hsy hk⟩

/-- Recover *strictly ordered* denominators by naming the divisibility quotients. -/
theorem solution_of_factorPair {n s A B : ℕ} (hn : 0 < n)
    (h : FactorPair n s A B) :
    ∃ y z : ℕ, s < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / s + 1 / y + 1 / z := by
  obtain ⟨hs, _, hlo, _, _, hABlt, _, hAB, hAy, hBz, hsy⟩ := h
  let k := 4 * s - n
  let N := n * s
  have hk : 0 < k := by dsimp [k]; omega
  have hkadd : k + n = 4 * s := Nat.sub_add_cancel (by omega)
  obtain ⟨y, hy⟩ := hAy
  obtain ⟨z, hz⟩ := hBz
  have hy' : A + N = k * y := hy
  have hz' : B + N = k * z := hz
  have hsy' : s < y := by
    change k * s < A + N at hsy
    rw [hy'] at hsy
    exact (Nat.mul_lt_mul_left hk).mp hsy
  have hyz : y < z := by
    apply (Nat.mul_lt_mul_left hk).mp
    omega
  have hprod : (A + N) * (B + N) = k * k * y * z := by
    rw [hy', hz']
    ring
  have htwo : k * y * z = N * (y + z) := by
    apply Nat.eq_of_mul_eq_mul_left hk
    change A * B = N ^ 2 at hAB
    nlinarith [congrArg (fun t : ℕ => N * t) hy',
      congrArg (fun t : ℕ => N * t) hz']
  refine ⟨y, z, hsy', hyz, (equation_iff hn hs (by omega) (by omega)).mpr ?_⟩
  dsimp [N] at htwo
  nlinarith [congrArg (fun t : ℕ => t * y * z) hkadd]

/-- Exact universal finite criterion; primality is not needed. -/
theorem D_iff_factorSearch {n : ℕ} (hn : 0 < n) : D n ↔ FactorSearch n := by
  constructor
  · rintro ⟨s, y, z, hs, hsy, hyz, he⟩
    have h := factorPair_of_solution hn (by omega) hsy hyz he
    let A := (4 * s - n) * y - n * s
    let B := (4 * s - n) * z - n * s
    have h' : FactorPair n s A B := h
    obtain ⟨_, hsn, _, _, _, _, _, hAB, _⟩ := h'
    have hN : (n * s) ^ 2 ≠ 0 := by positivity
    refine ⟨s, Finset.mem_range.mpr hsn, A, ?_, B, ?_, h⟩
    · exact Nat.mem_divisors.mpr ⟨⟨B, hAB.symm⟩, hN⟩
    · exact Nat.mem_divisors.mpr ⟨⟨A, by nlinarith [hAB]⟩, hN⟩
  · rintro ⟨s, _, A, _, B, _, h⟩
    obtain ⟨y, z, hsy, hyz, he⟩ := solution_of_factorPair hn h
    exact ⟨s, y, z, h.1, hsy, hyz, he⟩

instance (n s A B : ℕ) : Decidable (FactorPair n s A B) := by
  unfold FactorPair
  infer_instance

instance (n : ℕ) : Decidable (FactorSearch n) := by
  unfold FactorSearch
  infer_instance

/-- Executable finite test. -/
def factorTest (n : ℕ) : Bool := decide (FactorSearch n)

@[simp] theorem factorTest_eq_true {n : ℕ} (hn : 0 < n) :
    factorTest n = true ↔ D n := by
  simp only [factorTest, decide_eq_true_eq]
  exact (D_iff_factorSearch hn).symm

/-- The unordered positive version, used only for explicit constructors. -/
def Weak (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/- If a prime is 1 modulo 4, repeated denominators are impossible. -/
theorem no_repeat_prime_one_mod_four (p a b : ℕ) (hp : p.Prime)
    (hpm : p % 4 = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (4 / p : ℚ) ≠ 1 / a + 1 / a + 1 / b := by
  intro he
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hid : 4 * a * b = p * (a + 2 * b) := by
    have he' := he
    field_simp at he'
    norm_cast at he'
    nlinarith [he']
  have h2a : p < 2 * a := by
    by_contra h
    have hpa : p * a > 0 := Nat.mul_pos hp.pos (by omega)
    have hmul := Nat.mul_le_mul_right (2 * b) (show 2 * a ≤ p by omega)
    nlinarith
  have h4b : p < 4 * b := by
    by_contra h
    have hpb : p * b > 0 := Nat.mul_pos hp.pos (by omega)
    have hmul := Nat.mul_le_mul_right a (show 4 * b ≤ p by omega)
    nlinarith
  have hs1 : (2 * a - p) + p = 2 * a := Nat.sub_add_cancel (by omega)
  have hs2 : (4 * b - p) + p = 4 * b := Nat.sub_add_cancel (by omega)
  have hfac : (2 * a - p) * (4 * b - p) = p ^ 2 := by nlinarith [hid]
  have hdvd : (4 * b - p) ∣ p ^ 2 := ⟨2 * a - p, by nlinarith [hfac]⟩
  obtain ⟨j, hj, heq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hpow : p ^ j % 4 = 1 := by simp [Nat.pow_mod, hpm]
  rw [← heq] at hpow
  omega

theorem distinct_of_pairwise_ne {n x y z : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) : D n := by
  by_cases hxy' : x < y
  · by_cases hyz' : y < z
    · exact ⟨x, y, z, hx, hxy', hyz', he⟩
    · by_cases hxz' : x < z
      · refine ⟨x, z, y, hx, hxz', by omega, ?_⟩
        simpa only [add_comm, add_left_comm, add_assoc] using he
      · refine ⟨z, x, y, hz, by omega, hxy', ?_⟩
        simpa only [add_comm, add_left_comm, add_assoc] using he
  · by_cases hxz' : x < z
    · refine ⟨y, x, z, hy, by omega, hxz', ?_⟩
      simpa only [add_comm, add_left_comm, add_assoc] using he
    · by_cases hyz' : y < z
      · refine ⟨y, z, x, hy, hyz', by omega, ?_⟩
        simpa only [add_comm, add_left_comm, add_assoc] using he
      · refine ⟨z, y, x, hz, by omega, by omega, ?_⟩
        simpa only [add_comm, add_left_comm, add_assoc] using he

theorem weak_implies_D {p : ℕ}
    (hp : p.Prime) (hpm : p % 4 = 1) (hw : Weak p) : D p := by
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := hw
  have hxy : x ≠ y := by
    rintro rfl
    exact no_repeat_prime_one_mod_four p x z hp hpm hx hz he
  have hxz : x ≠ z := by
    rintro rfl
    apply no_repeat_prime_one_mod_four p x y hp hpm hx hy
    linarith [he]
  have hyz : y ≠ z := by
    rintro rfl
    apply no_repeat_prime_one_mod_four p y x hp hpm hy hx
    linarith [he]
  exact distinct_of_pairwise_ne hx hy hz hxy hxz hyz he

/-- The elementary prime obstruction needed to sharpen the least-denominator bound.
If one denominator is a multiple of `p`, the other two cannot both exceed `p/2`.
This avoids assuming the necessity of the Rosati parametrizations. -/
private lemma not_both_large {p x y z : ℕ} (hp : p.Prime) (hpm : p % 4 = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hpx : p < 2 * x) (hpy : p < 2 * y) (hpz : p ∣ z)
    (he : (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) : False := by
  obtain ⟨r, rfl⟩ := hpz
  have hr : 0 < r := by
    by_contra h
    have : r = 0 := by omega
    simp [this] at hz
  have hpoly := (equation_iff hp.pos hx hy hz).mp he
  have he1 : 4 * r * x * y = x * y + p * r * (x + y) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    nlinarith [hpoly]
  have hxp : x < p := by
    by_contra h
    have h1 := Nat.mul_lt_mul_of_pos_right hpy (show 0 < r * x by positivity)
    have h2 := Nat.mul_le_mul_right (r * y) (show p ≤ x by omega)
    have h3 := Nat.mul_le_mul_right (x * y) (show 1 ≤ r by omega)
    nlinarith [he1]
  have hyp : y < p := by
    by_contra h
    have h1 := Nat.mul_lt_mul_of_pos_right hpx (show 0 < r * y by positivity)
    have h2 := Nat.mul_le_mul_right (r * x) (show p ≤ y by omega)
    have h3 := Nat.mul_le_mul_right (x * y) (show 1 ≤ r by omega)
    nlinarith [he1]
  have hsub : (4 * r - 1) + 1 = 4 * r := Nat.sub_add_cancel (by omega)
  have he2 : (4 * r - 1) * x * y = p * r * (x + y) := by
    nlinarith [congrArg (fun t : ℕ => t * x * y) hsub]
  have hsum : (p + 1) * (x + y) ≤ 4 * x * y := by
    nlinarith [Nat.mul_le_mul_right y (show p + 1 ≤ 2 * x by omega),
      Nat.mul_le_mul_right x (show p + 1 ≤ 2 * y by omega)]
  have hb : (4 * r - 1) * (p + 1) ≤ 4 * p * r := by
    apply Nat.le_of_mul_le_mul_right (c := x * y) _ (by positivity)
    nlinarith [Nat.mul_le_mul_left (p * r) hsum,
      congrArg (fun t : ℕ => t * (p + 1)) he2]
  have hrbound : 4 * r ≤ p + 1 := by
    nlinarith [congrArg (fun t : ℕ => t * p) hsub]
  have hcopx : p.Coprime x := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd hx h
    omega)
  have hcopy : p.Coprime y := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd hy h
    omega)
  have hdvd : p ∣ 4 * r - 1 :=
    (hcopx.mul_right hcopy).dvd_of_dvd_mul_right
      ⟨r * (x + y), by nlinarith [he2]⟩
  have hlow := Nat.le_of_dvd (show 0 < 4 * r - 1 by omega) hdvd
  omega

/-- For primes `1 mod 4`, the least denominator is strictly below `p/2`.
Together with `least_denominator_bounds`, this is `p/4 < s < p/2`,
expressed without natural division. -/
theorem least_denominator_lt_half {p s y z : ℕ} (hp : p.Prime)
    (hpm : p % 4 = 1) (hs : 0 < s) (hsy : s < y) (hyz : y < z)
    (he : (4 / p : ℚ) = 1 / s + 1 / y + 1 / z) : 2 * s < p := by
  by_contra h
  have hps : p < 2 * s := by omega
  have hpy : p < 2 * y := by omega
  have hpz : p < 2 * z := by omega
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  have hpoly := (equation_iff hp.pos hs hy hz).mp he
  have hp4 : ¬p ∣ 4 := by
    intro hd
    have := Nat.le_of_dvd (by norm_num : 0 < 4) hd
    have := hp.two_le
    omega
  have hdiv : p ∣ s ∨ p ∣ y ∨ p ∣ z := by
    have : p ∣ 4 * s * y * z := ⟨y * z + s * z + s * y, hpoly⟩
    rcases hp.dvd_mul.mp this with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact (hp4 h).elim
        · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hdiv with hdiv | hdiv | hdiv
  · apply not_both_large hp hpm hy hz hs hpy hpz hdiv
    simpa only [add_comm, add_left_comm, add_assoc] using he
  · apply not_both_large hp hpm hs hz hy hps hpz hdiv
    simpa only [add_comm, add_left_comm, add_assoc] using he
  · exact not_both_large hp hpm hs hy hz hps hpy hdiv he

/-- Gcd reduction of a reduced two-unit-fraction equation gives a product-divisor pair.
The quotients by the gcd are introduced by divisibility witnesses. -/
lemma two_fraction_divisors {k N y z : ℕ} (hy : 0 < y)
    (hcop : k.Coprime N) (he : k * y * z = N * (y + z)) :
    ∃ a b : ℕ, a * b ∣ N ∧ k ∣ a + b := by
  let g := Nat.gcd y z
  have hg : 0 < g := Nat.gcd_pos_of_pos_left z hy
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left y z
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right y z
  change y = g * a at ha
  change z = g * b at hb
  have hab : a.Coprime b := by
    change Nat.gcd a b = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_one, ← Nat.gcd_mul_left]
    rw [← ha, ← hb]
  have he' : k * g * a * b = N * (a + b) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [ha, hb] at he
    nlinarith [he]
  have hsum : (a * b).Coprime (a + b) :=
    (Nat.coprime_self_add_right.mpr hab).mul_left
      (Nat.coprime_add_self_right.mpr hab.symm)
  refine ⟨a, b, hsum.dvd_of_dvd_mul_right ?_, hcop.dvd_of_dvd_mul_left ?_⟩
  · exact ⟨k * g, by nlinarith [he']⟩
  · exact ⟨g * a * b, by nlinarith [he']⟩

/-- Remove a factor of `p` from one side of a divisor pair of `p*s`, if present.
No valuation, square-divisor parametrization, or unproved necessity is used. -/
lemma prime_mul_divisor_pair {p s k a b : ℕ} (hp : p.Prime)
    (hprod : a * b ∣ p * s) (hsum : k ∣ a + b) :
    ∃ u v : ℕ, u ∣ s ∧ v ∣ s ∧ (k ∣ u + v ∨ k ∣ u + p * v) := by
  by_cases hpa : p ∣ a
  · obtain ⟨v, rfl⟩ := hpa
    obtain ⟨d, hd⟩ := hprod
    have hvb : v * b ∣ s := ⟨d, by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      nlinarith [hd]⟩
    refine ⟨b, v, dvd_trans ⟨v, by ring⟩ hvb, dvd_trans ⟨b, rfl⟩ hvb, Or.inr ?_⟩
    simpa only [add_comm] using hsum
  · by_cases hpb : p ∣ b
    · obtain ⟨v, rfl⟩ := hpb
      obtain ⟨d, hd⟩ := hprod
      have hav : a * v ∣ s := ⟨d, by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        nlinarith [hd]⟩
      exact ⟨a, v, dvd_trans ⟨v, rfl⟩ hav, dvd_trans ⟨a, by ring⟩ hav, Or.inr hsum⟩
    · have hacop : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hpa).symm
      have hbcop : b.Coprime p := (hp.coprime_iff_not_dvd.mpr hpb).symm
      exact ⟨a, b,
        hacop.dvd_of_dvd_mul_left (dvd_trans ⟨b, rfl⟩ hprod),
        hbcop.dvd_of_dvd_mul_left (dvd_trans ⟨a, by ring⟩ hprod), Or.inl hsum⟩

/-- The residual fraction is reduced throughout the interval `p/4 < s < p/2`. -/
lemma residual_coprime {p s k : ℕ} (hp : p.Prime) (hs : 0 < s) (hk : 0 < k)
    (hhalf : 2 * s < p) (hps : k + p = 4 * s) : k.Coprime (p * s) := by
  have hsp : s < p := by omega
  have hkp : k < p := by omega
  have hcps : p.Coprime s := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd hs h
    omega)
  have hckp : k.Coprime p := (hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd hk h
    omega)).symm
  have hcks : k.Coprime s := by
    change Nat.gcd k s = 1
    have hgk := Nat.gcd_dvd_left k s
    have hgs := Nat.gcd_dvd_right k s
    have hgp : Nat.gcd k s ∣ p := by
      have hd := Nat.dvd_sub (dvd_mul_of_dvd_right hgs 4) hgk
      have hsub : 4 * s - k = p := by omega
      simpa only [hsub] using hd
    exact Nat.eq_one_of_dvd_coprimes hcps hgp hgs
  exact hckp.mul_right hcks

/-- The finite pair of positive divisors in the two alternatives of descent.md. -/
def DivisorPair (p s k : ℕ) : Prop :=
  ∃ u ∈ s.divisors, ∃ v ∈ s.divisors, k ∣ u + v ∨ k ∣ u + p * v

/-- Necessity at a fixed first denominator in the sharp interval. -/
theorem divisorPair_of_solution {p s k y z : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hy : 0 < y) (hz : 0 < z) (hk : 0 < k)
    (hhalf : 2 * s < p) (hps : k + p = 4 * s)
    (he : (4 / p : ℚ) = 1 / s + 1 / y + 1 / z) : DivisorPair p s k := by
  have hpoly := (equation_iff hp.pos hs hy hz).mp he
  have htwo : k * y * z = (p * s) * (y + z) := by
    nlinarith [congrArg (fun t : ℕ => t * y * z) hps]
  obtain ⟨a, b, hab, hsum⟩ := two_fraction_divisors hy
    (residual_coprime hp hs hk hhalf hps) htwo
  obtain ⟨u, v, hu, hv, hdiv⟩ := prime_mul_divisor_pair hp hab hsum
  exact ⟨u, Nat.mem_divisors.mpr ⟨hu, by omega⟩,
    v, Nat.mem_divisors.mpr ⟨hv, by omega⟩, hdiv⟩

lemma split_identity (p s h u v : ℚ)
    (hp : p ≠ 0) (hs : s ≠ 0) (hh : h ≠ 0)
    (he : 4 * s * h = p * h + u + v) :
    4 / p = 1 / s + u / (p * s * h) + v / (p * s * h) := by
  field_simp
  nlinarith [he]

private lemma positive_right_factor {a b c : ℕ} (hc : 0 < c) (he : c = a * b) :
    0 < b := by
  by_contra hb
  have hb0 : b = 0 := by omega
  have hc0 : c = 0 := by simpa [hb0] using he
  omega

/-- Sufficient Type I divisor criterion. No universal certificate existence is assumed. -/
theorem divisor_I_solution (p s k u v : ℕ)
    (hp : 0 < p) (hs : 0 < s) (_hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (hps : 4 * s = p + k) (hus : u ∣ s) (hvs : v ∣ s)
    (hdiv : k ∣ u + p * v) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      (4 / p : ℚ) = 1 / s + 1 / y + 1 / z := by
  obtain ⟨ru, hru⟩ := hus
  obtain ⟨rv, hrv⟩ := hvs
  obtain ⟨h, hh⟩ := hdiv
  have hru0 : 0 < ru := positive_right_factor hs hru
  have hrv0 : 0 < rv := positive_right_factor hs hrv
  have hh0 : 0 < h := positive_right_factor (by positivity : 0 < u + p * v) hh
  refine ⟨rv * h, p * ru * h, by positivity, by positivity, ?_⟩
  have hpsQ : 4 * (s : ℚ) = (p : ℚ) + k := by exact_mod_cast hps
  have hhQ : (u : ℚ) + (p : ℚ) * v = (k : ℚ) * h := by exact_mod_cast hh
  have hruQ : (s : ℚ) = (u : ℚ) * ru := by exact_mod_cast hru
  have hrvQ : (s : ℚ) = (v : ℚ) * rv := by exact_mod_cast hrv
  have he : 4 * (s : ℚ) * h = (p : ℚ) * h + u + (p : ℚ) * v := by
    linear_combination (h : ℚ) * hpsQ - hhQ
  have hsplit := split_identity (p : ℚ) s h u ((p : ℚ) * v)
    (by positivity) (by positivity) (by positivity) he
  have hy : ((p : ℚ) * v) / ((p : ℚ) * s * h) = 1 / ((rv : ℚ) * h) := by
    rw [hrvQ]
    field_simp
  have hz : (u : ℚ) / ((p : ℚ) * s * h) = 1 / ((p : ℚ) * ru * h) := by
    rw [hruQ]
    field_simp
  push_cast
  rw [hy, hz] at hsplit
  simpa only [add_comm, add_left_comm, add_assoc] using hsplit

/-- Sufficient Type II divisor criterion, including positivity and integrality. -/
theorem divisor_II_solution (p s k u v : ℕ)
    (hp : 0 < p) (hs : 0 < s) (_hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (hps : 4 * s = p + k) (hus : u ∣ s) (hvs : v ∣ s)
    (hdiv : k ∣ u + v) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      (4 / p : ℚ) = 1 / s + 1 / y + 1 / z := by
  obtain ⟨ru, hru⟩ := hus
  obtain ⟨rv, hrv⟩ := hvs
  obtain ⟨h, hh⟩ := hdiv
  have hru0 : 0 < ru := positive_right_factor hs hru
  have hrv0 : 0 < rv := positive_right_factor hs hrv
  have hh0 : 0 < h := positive_right_factor (by positivity : 0 < u + v) hh
  refine ⟨p * rv * h, p * ru * h, by positivity, by positivity, ?_⟩
  have hpsQ : 4 * (s : ℚ) = (p : ℚ) + k := by exact_mod_cast hps
  have hhQ : (u : ℚ) + v = (k : ℚ) * h := by exact_mod_cast hh
  have hruQ : (s : ℚ) = (u : ℚ) * ru := by exact_mod_cast hru
  have hrvQ : (s : ℚ) = (v : ℚ) * rv := by exact_mod_cast hrv
  have he : 4 * (s : ℚ) * h = (p : ℚ) * h + u + v := by
    linear_combination (h : ℚ) * hpsQ - hhQ
  have hsplit := split_identity (p : ℚ) s h u v
    (by positivity) (by positivity) (by positivity) he
  have hy : (v : ℚ) / ((p : ℚ) * s * h) = 1 / ((p : ℚ) * rv * h) := by
    rw [hrvQ]
    field_simp
  have hz : (u : ℚ) / ((p : ℚ) * s * h) = 1 / ((p : ℚ) * ru * h) := by
    rw [hruQ]
    field_simp
  push_cast
  rw [hy, hz] at hsplit
  simpa only [add_comm, add_left_comm, add_assoc] using hsplit


/-- In the sharp interval the given first denominator is indeed the least one;
only the last two denominators need to be interchanged. -/
lemma order_tail {p s y z : ℕ} (hp : p.Prime) (hpm : p % 4 = 1)
    (hs : 0 < s) (hy : 0 < y) (hz : 0 < z) (hhalf : 2 * s < p)
    (he : (4 / p : ℚ) = 1 / s + 1 / y + 1 / z) :
    ∃ Y Z : ℕ, s < Y ∧ Y < Z ∧
      (4 / p : ℚ) = 1 / s + 1 / Y + 1 / Z := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  have hzq : (0 : ℚ) < z := by exact_mod_cast hz
  have hhalfq : 2 * (s : ℚ) < p := by exact_mod_cast hhalf
  have hbound : (4 / p : ℚ) < 2 / s :=
    (div_lt_div_iff₀ hpq hsq).mpr (by nlinarith)
  have htwo : (2 / s : ℚ) = 1 / s + 1 / s := by ring
  have hsy : s < y := by
    by_contra h
    have hle : (y : ℚ) ≤ s := by exact_mod_cast (show y ≤ s by omega)
    have hrec := one_div_le_one_div_of_le hyq hle
    have hpos := one_div_pos.mpr hzq
    linarith
  have hsz : s < z := by
    by_contra h
    have hle : (z : ℚ) ≤ s := by exact_mod_cast (show z ≤ s by omega)
    have hrec := one_div_le_one_div_of_le hzq hle
    have hpos := one_div_pos.mpr hyq
    linarith
  have hyz : y ≠ z := by
    rintro rfl
    apply no_repeat_prime_one_mod_four p y s hp hpm hy hs
    linarith [he]
  rcases lt_or_gt_of_ne hyz with h | h
  · exact ⟨y, z, hsy, h, he⟩
  · refine ⟨z, y, hsz, h, ?_⟩
    simpa only [add_comm, add_left_comm, add_assoc] using he

/-- Both divisor alternatives construct a solution with *this* least denominator. -/
theorem solution_of_divisorPair {p s k : ℕ} (hp : p.Prime) (hpm : p % 4 = 1)
    (hs : 0 < s) (hk : 0 < k) (hhalf : 2 * s < p) (hps : k + p = 4 * s)
    (hpair : DivisorPair p s k) :
    ∃ y z : ℕ, s < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / s + 1 / y + 1 / z := by
  obtain ⟨u, hu, v, hv, hdiv⟩ := hpair
  have hus := (Nat.mem_divisors.mp hu).1
  have hvs := (Nat.mem_divisors.mp hv).1
  have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hus hs
  have hv0 : 0 < v := Nat.pos_of_dvd_of_pos hvs hs
  have he : ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      (4 / p : ℚ) = 1 / s + 1 / y + 1 / z := by
    rcases hdiv with hdiv | hdiv
    · exact divisor_II_solution p s k u v hp.pos hs hk hu0 hv0 (by omega) hus hvs hdiv
    · exact divisor_I_solution p s k u v hp.pos hs hk hu0 hv0 (by omega) hus hvs hdiv
  obtain ⟨y, z, hy, hz, he⟩ := he
  exact order_tail hp hpm hs hy hz hhalf he

/-- Complete fixed-least-denominator criterion (Proposition 4 of descent.md). -/
theorem fixed_least_denominator_iff {p s k : ℕ} (hp : p.Prime) (hpm : p % 4 = 1)
    (hs : 0 < s) (hk : 0 < k) (hhalf : 2 * s < p) (hps : k + p = 4 * s) :
    (∃ y z : ℕ, s < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / s + 1 / y + 1 / z) ↔ DivisorPair p s k := by
  constructor
  · rintro ⟨y, z, hsy, hyz, he⟩
    exact divisorPair_of_solution hp hs (by omega) (by omega) hk hhalf hps he
  · exact solution_of_divisorPair hp hpm hs hk hhalf hps

/-- The exact criterion, with division-free interval endpoints and a named residual
numerator `k`. The equation `k+p=4*s` with `k>0` also says `k=4*s-p`. -/
def DivisorCriterion (p : ℕ) : Prop :=
  ∃ s k : ℕ, 0 < s ∧ 0 < k ∧ p < 4 * s ∧ 2 * s < p ∧
    k + p = 4 * s ∧ DivisorPair p s k

/-- The full requested equivalence, not a universal certificate-existence theorem. -/
theorem D_iff_divisorCriterion {p : ℕ} (hp : p.Prime) (hpm : p % 4 = 1) :
    D p ↔ DivisorCriterion p := by
  constructor
  · rintro ⟨s, y, z, hs, hsy, hyz, he⟩
    have hs0 : 0 < s := hs
    have hlo := (least_denominator_bounds hp.pos hs0 hsy hyz he).1
    have hhalf := least_denominator_lt_half hp hpm hs0 hsy hyz he
    have hk : 0 < 4 * s - p := by omega
    have hps : 4 * s - p + p = 4 * s := Nat.sub_add_cancel (by omega)
    exact ⟨s, 4 * s - p, hs0, hk, hlo, hhalf, hps,
      divisorPair_of_solution hp hs0 (by omega) (by omega) hk hhalf hps he⟩
  · rintro ⟨s, k, hs, hk, _, hhalf, hps, hpair⟩
    obtain ⟨y, z, hsy, hyz, he⟩ := solution_of_divisorPair hp hpm hs hk hhalf hps hpair
    exact ⟨s, y, z, hs, hsy, hyz, he⟩

/-- Expand the finite divisor sets into the two positive-divisor alternatives. -/
lemma divisorPair_iff {p s k : ℕ} (hs : 0 < s) : DivisorPair p s k ↔
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∣ s ∧ v ∣ s ∧ k ∣ u + v) ∨
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∣ s ∧ v ∣ s ∧ k ∣ u + p * v) := by
  constructor
  · rintro ⟨u, hu, v, hv, hdiv⟩
    have hus := (Nat.mem_divisors.mp hu).1
    have hvs := (Nat.mem_divisors.mp hv).1
    have hu0 := Nat.pos_of_dvd_of_pos hus hs
    have hv0 := Nat.pos_of_dvd_of_pos hvs hs
    rcases hdiv with hdiv | hdiv
    · exact Or.inl ⟨u, v, hu0, hv0, hus, hvs, hdiv⟩
    · exact Or.inr ⟨u, v, hu0, hv0, hus, hvs, hdiv⟩
  · rintro (⟨u, v, _, _, hus, hvs, hdiv⟩ | ⟨u, v, _, _, hus, hvs, hdiv⟩)
    · exact ⟨u, Nat.mem_divisors.mpr ⟨hus, by omega⟩,
        v, Nat.mem_divisors.mpr ⟨hvs, by omega⟩, Or.inl hdiv⟩
    · exact ⟨u, Nat.mem_divisors.mpr ⟨hus, by omega⟩,
        v, Nat.mem_divisors.mpr ⟨hvs, by omega⟩, Or.inr hdiv⟩

/-- The requested exact equivalence in fully expanded form.

`p < 4*s` and `2*s < p` mean the rational bounds `p/4 < s < p/2`:
no truncating natural division is used at the interval endpoints.
-/
theorem D_iff_divisor_pair {p : ℕ} (hp : p.Prime) (hpm : p % 4 = 1) :
    D p ↔ ∃ s k : ℕ, 0 < s ∧ 0 < k ∧ p < 4 * s ∧ 2 * s < p ∧
      k = 4 * s - p ∧
      ((∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∣ s ∧ v ∣ s ∧ k ∣ u + v) ∨
       (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ∣ s ∧ v ∣ s ∧ k ∣ u + p * v)) := by
  rw [D_iff_divisorCriterion hp hpm]
  constructor
  · rintro ⟨s, k, hs, hk, hlo, hhalf, hps, hpair⟩
    exact ⟨s, k, hs, hk, hlo, hhalf, by omega, (divisorPair_iff hs).mp hpair⟩
  · rintro ⟨s, k, hs, hk, hlo, hhalf, hps, hpair⟩
    exact ⟨s, k, hs, hk, hlo, hhalf, by
      rw [hps]
      exact Nat.sub_add_cancel (Nat.le_of_lt hlo), (divisorPair_iff hs).mpr hpair⟩

/-- Search only `s<p`; `k` is determined and `u,v` range over the finite divisors
of `s`. The filters retain exactly `p/4 < s < p/2`. -/
def DivisorSearch (p : ℕ) : Prop :=
  ∃ s ∈ Finset.range p, 0 < s ∧ p < 4 * s ∧ 2 * s < p ∧
    DivisorPair p s (4 * s - p)

lemma divisorCriterion_iff_search (p : ℕ) : DivisorCriterion p ↔ DivisorSearch p := by
  constructor
  · rintro ⟨s, k, hs, hk, hlo, hhalf, hps, hpair⟩
    have hkval : k = 4 * s - p := by omega
    exact ⟨s, Finset.mem_range.mpr (by omega), hs, hlo, hhalf, hkval ▸ hpair⟩
  · rintro ⟨s, _, hs, hlo, hhalf, hpair⟩
    exact ⟨s, 4 * s - p, hs, by omega, hlo, hhalf, by omega, hpair⟩

/-- Complete bounded search for the prime target. -/
theorem D_iff_divisorSearch {p : ℕ} (hp : p.Prime) (hpm : p % 4 = 1) :
    D p ↔ DivisorSearch p :=
  (D_iff_divisorCriterion hp hpm).trans (divisorCriterion_iff_search p)

instance (p s k : ℕ) : Decidable (DivisorPair p s k) := by
  unfold DivisorPair
  infer_instance

instance (p : ℕ) : Decidable (DivisorSearch p) := by
  unfold DivisorSearch
  infer_instance

/-- Executable complete test on primes `1 mod 4`. Its correctness theorem is
conditional on primality and the congruence, not on certificate existence. -/
def divisorTest (p : ℕ) : Bool := decide (DivisorSearch p)

@[simp] theorem divisorTest_eq_true {p : ℕ} (hp : p.Prime) (hpm : p % 4 = 1) :
    divisorTest p = true ↔ D p := by
  simp only [divisorTest, decide_eq_true_eq]
  exact (D_iff_divisorSearch hp hpm).symm

/-- Explicit bounds for every accepted divisor-pair certificate. -/
theorem divisorPair_bounds {p s k u v : ℕ}
    (hs : 0 < s) (hk : 0 < k) (hhalf : 2 * s < p) (hps : k + p = 4 * s)
    (hu : u ∈ s.divisors) (hv : v ∈ s.divisors) :
    s < p ∧ k < p ∧ 0 < u ∧ u ≤ s ∧ 0 < v ∧ v ≤ s := by
  have hus := (Nat.mem_divisors.mp hu).1
  have hvs := (Nat.mem_divisors.mp hv).1
  exact ⟨by omega, by omega, Nat.pos_of_dvd_of_pos hus hs, Nat.le_of_dvd hs hus,
    Nat.pos_of_dvd_of_pos hvs hs, Nat.le_of_dvd hs hvs⟩

end Erdos242Exact
