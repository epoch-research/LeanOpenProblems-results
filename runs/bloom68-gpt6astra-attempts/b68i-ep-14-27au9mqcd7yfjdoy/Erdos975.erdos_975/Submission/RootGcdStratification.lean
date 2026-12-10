import Submission.PolynomialCongruences

/-!
# Exact gcd stratification of integer-polynomial roots

This is the finite arithmetic reduction in §4.1 of `input_factorization.md`,
not an asymptotic result for Erdős 975. All counts use integer divisibility.
The constant coefficient may be zero, the polynomial may be zero, and moduli
may be composite or supported on primes dividing the constant coefficient.
In particular, the unit representative `0` at modulus `1` is retained.
-/

open Finset Polynomial

namespace Erdos975.RootGcdStratification

open PolynomialCongruences

/-- An integral model for `f(d*T)/d`. Its scaling identity requires only
`(d : ℤ) ∣ f.coeff 0`; division occurs solely in the constant coefficient. -/
noncomputable def reducedPolynomial (f : Polynomial ℤ) (d : ℕ) : Polynomial ℤ :=
  X * (f.divX.comp (C (d : ℤ) * X)) + C (f.coeff 0 / (d : ℤ))

/-- Polynomial, rather than merely rational-function, scaling identity. -/
theorem C_mul_reducedPolynomial (f : Polynomial ℤ) {d : ℕ}
    (hd : (d : ℤ) ∣ f.coeff 0) :
    C (d : ℤ) * reducedPolynomial f d = f.comp (C (d : ℤ) * X) := by
  calc
    _ = (C (d : ℤ) * X) * (f.divX.comp (C (d : ℤ) * X)) +
        C (f.coeff 0) := by
      simp only [reducedPolynomial, mul_add, ← mul_assoc, ← C_mul,
        Int.mul_ediv_cancel' hd]
    _ = (X * f.divX + C (f.coeff 0)).comp (C (d : ℤ) * X) := by
      simp only [add_comp, mul_comp, X_comp, C_comp]
    _ = _ := by rw [X_mul_divX_add]

/-- Evaluation form of the scaling identity, valid at every integer input. -/
theorem mul_eval_reducedPolynomial (f : Polynomial ℤ) {d : ℕ}
    (hd : (d : ℤ) ∣ f.coeff 0) (u : ℤ) :
    (d : ℤ) * (reducedPolynomial f d).eval u = f.eval ((d : ℤ) * u) := by
  simpa only [eval_mul, eval_C, eval_comp, eval_X] using
    congrArg (fun p : Polynomial ℤ => p.eval u) (C_mul_reducedPolynomial f hd)

/-- A common divisor of the input and a modulus at which it is a root divides
the constant coefficient. No range or positivity hypothesis is needed. -/
theorem gcd_dvd_constant_of_root (f : Polynomial ℤ) {r q : ℕ}
    (hr : (q : ℤ) ∣ f.eval (r : ℤ)) :
    (r.gcd q : ℤ) ∣ f.coeff 0 := by
  have hdr : (r.gcd q : ℤ) ∣ (r : ℤ) := by exact_mod_cast Nat.gcd_dvd_left r q
  have hdq : (r.gcd q : ℤ) ∣ (q : ℤ) := by exact_mod_cast Nat.gcd_dvd_right r q
  have hdiff : (r : ℤ) ∣ f.eval (r : ℤ) - f.coeff 0 := by
    simpa only [sub_zero, ← coeff_zero_eq_eval_zero] using
      Polynomial.sub_dvd_eval_sub (r : ℤ) 0 f
  have := dvd_sub (hdq.trans hr) (hdr.trans hdiff)
  simpa only [sub_sub_cancel] using this

/-- Cancellation of the positive gcd factor in the integer congruence.
Neither the remaining modulus nor the polynomial needs to be prime/primitive. -/
theorem dvd_eval_mul_iff (f : Polynomial ℤ) {q d : ℕ}
    (hd : 0 < d) (hdq : d ∣ q) (hdc : (d : ℤ) ∣ f.coeff 0) (u : ℤ) :
    (q : ℤ) ∣ f.eval ((d : ℤ) * u) ↔
      ((q / d : ℕ) : ℤ) ∣ (reducedPolynomial f d).eval u := by
  have hq : (q : ℤ) = (d : ℤ) * (q / d : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdq).symm
  rw [← mul_eval_reducedPolynomial f hdc, hq,
    mul_dvd_mul_iff_left (by exact_mod_cast hd.ne')]

/-- Unit roots are natural representatives satisfying an integer congruence.
At modulus `1`, `0` is coprime to the modulus and is included. -/
def unitRootResidues (f : Polynomial ℤ) (m : ℕ) : Finset ℕ :=
  (range m).filter fun u => u.Coprime m ∧ (m : ℤ) ∣ f.eval (u : ℤ)

/-- The actual number of unit roots, including the modulus-one convention. -/
def unitRootCount (f : Polynomial ℤ) (m : ℕ) : ℕ :=
  (unitRootResidues f m).card

/-- The fiber of `r ↦ gcd(r,q)` on the roots counted by `rootCount`. -/
def rootGcdFiber (f : Polynomial ℤ) (q d : ℕ) : Finset ℕ :=
  ((range q).filter fun r : ℕ => (q : ℤ) ∣ f.eval (r : ℤ)).filter
    fun r => r.gcd q = d

/-- The admissible gcd labels. Filtering the divisors of `q` (not the divisors
of `|f(0)|`) makes this finite definition work also when `f(0) = 0`. -/
def stratumDivisors (f : Polynomial ℤ) (q : ℕ) : Finset ℕ :=
  q.divisors.filter fun d => (d : ℤ) ∣ f.coeff 0

@[simp] theorem mem_unitRootResidues (f : Polynomial ℤ) (m u : ℕ) :
    u ∈ unitRootResidues f m ↔
      u < m ∧ u.Coprime m ∧ (m : ℤ) ∣ f.eval (u : ℤ) := by
  simp only [unitRootResidues, mem_filter, mem_range]

@[simp] theorem mem_rootGcdFiber (f : Polynomial ℤ) (q d r : ℕ) :
    r ∈ rootGcdFiber f q d ↔
      r < q ∧ (q : ℤ) ∣ f.eval (r : ℤ) ∧ r.gcd q = d := by
  simp only [rootGcdFiber, mem_filter, mem_range, and_assoc]

@[simp] theorem mem_stratumDivisors (f : Polynomial ℤ) {q d : ℕ} (hq : 0 < q) :
    d ∈ stratumDivisors f q ↔ d ∣ q ∧ (d : ℤ) ∣ f.coeff 0 := by
  simp [stratumDivisors, Nat.mem_divisors, hq.ne']

/-- Every admissible stratum label is positive. -/
theorem stratumDivisor_pos (f : Polynomial ℤ) {q d : ℕ}
    (hd : d ∈ stratumDivisors f q) : 0 < d :=
  Nat.pos_of_mem_divisors (mem_filter.mp hd).1

/-- Dividing a root by its gcd gives a unit root of the integral reduced polynomial. -/
theorem div_mem_unitRootResidues (f : Polynomial ℤ) {q d r : ℕ}
    (hq : 0 < q) (hr : r ∈ rootGcdFiber f q d) :
    r / d ∈ unitRootResidues (reducedPolynomial f d) (q / d) := by
  obtain ⟨hrq, hroot, hgcd⟩ := (mem_rootGcdFiber f q d r).mp hr
  have hd : 0 < d := hgcd ▸ Nat.gcd_pos_of_pos_right r hq
  have hdq : d ∣ q := hgcd ▸ Nat.gcd_dvd_right r q
  have hdr : d ∣ r := hgcd ▸ Nat.gcd_dvd_left r q
  have hdc : (d : ℤ) ∣ f.coeff 0 := hgcd ▸ gcd_dvd_constant_of_root f hroot
  refine (mem_unitRootResidues _ _ _).mpr
    ⟨Nat.div_lt_div_of_lt_of_dvd hdq hrq, ?_, ?_⟩
  · rw [← hgcd]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right r hq)
  · apply (dvd_eval_mul_iff f hd hdq hdc (r / d : ℕ)).mp
    simpa only [← Nat.cast_mul, Nat.mul_div_cancel' hdr] using hroot

/-- Multiplying a reduced unit root by its stratum label recovers a root in
exactly that gcd fiber, so different admissible labels cannot overcount. -/
theorem mul_mem_rootGcdFiber (f : Polynomial ℤ) {q d u : ℕ}
    (hq : 0 < q) (hdq : d ∣ q) (hdc : (d : ℤ) ∣ f.coeff 0)
    (hu : u ∈ unitRootResidues (reducedPolynomial f d) (q / d)) :
    d * u ∈ rootGcdFiber f q d := by
  obtain ⟨hum, hcop, hroot⟩ := (mem_unitRootResidues _ _ _).mp hu
  refine (mem_rootGcdFiber f q d _).mpr
    ⟨(Nat.lt_div_iff_mul_lt' hdq u).mp hum, ?_, ?_⟩
  · simpa only [Nat.cast_mul] using
      (dvd_eval_mul_iff f (Nat.pos_of_dvd_of_pos hdq hq) hdq hdc (u : ℤ)).mpr hroot
  · calc
      (d * u).gcd q = (d * u).gcd (d * (q / d)) := by
        rw [Nat.mul_div_cancel' hdq]
      _ = d := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

/-- The explicit finite bijection for each admissible gcd fiber: forward map
`r ↦ r/d`, inverse map `u ↦ d*u`. It also covers `q/d = 1`. -/
def rootGcdFiberEquiv (f : Polynomial ℤ) {q d : ℕ}
    (hq : 0 < q) (hdq : d ∣ q) (hdc : (d : ℤ) ∣ f.coeff 0) :
    ↥(rootGcdFiber f q d) ≃
      ↥(unitRootResidues (reducedPolynomial f d) (q / d)) where
  toFun r := ⟨r.val / d, div_mem_unitRootResidues f hq r.property⟩
  invFun u := ⟨d * u.val, mul_mem_rootGcdFiber f hq hdq hdc u.property⟩
  left_inv r := by
    apply Subtype.ext
    have hgcd := ((mem_rootGcdFiber f q d r.val).mp r.property).2.2
    have hdr : d ∣ r.val := by
      simpa only [hgcd] using Nat.gcd_dvd_left r.val q
    exact Nat.mul_div_cancel' hdr
  right_inv u := by
    apply Subtype.ext
    exact Nat.mul_div_right u.val (Nat.pos_of_dvd_of_pos hdq hq)

/-- Full arithmetic data of a root's canonical gcd decomposition. There is no
assumption on the sign, degree, primitivity, or constant coefficient of `f`. -/
theorem root_gcd_decomposition (f : Polynomial ℤ) {q r : ℕ}
    (hq : 0 < q) (hrq : r < q) (hroot : (q : ℤ) ∣ f.eval (r : ℤ)) :
    let d := r.gcd q
    let u := r / d
    0 < d ∧ d ∣ q ∧ (d : ℤ) ∣ f.coeff 0 ∧ r = d * u ∧
      u < q / d ∧ u.Coprime (q / d) ∧
        ((q / d : ℕ) : ℤ) ∣ (reducedPolynomial f d).eval (u : ℤ) := by
  dsimp only
  have hu := div_mem_unitRootResidues f hq
    ((mem_rootGcdFiber f q (r.gcd q) r).mpr ⟨hrq, hroot, rfl⟩)
  exact ⟨Nat.gcd_pos_of_pos_right r hq, Nat.gcd_dvd_right r q,
    gcd_dvd_constant_of_root f hroot,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left r q)).symm,
    (mem_unitRootResidues _ _ _).mp hu⟩

/-- Cardinality form of the explicit gcd-fiber bijection. -/
theorem card_rootGcdFiber (f : Polynomial ℤ) {q d : ℕ}
    (hq : 0 < q) (hdq : d ∣ q) (hdc : (d : ℤ) ∣ f.coeff 0) :
    (rootGcdFiber f q d).card = unitRootCount (reducedPolynomial f d) (q / d) := by
  simpa only [Fintype.card_coe, unitRootCount] using
    Fintype.card_congr (rootGcdFiberEquiv f hq hdq hdc)

/-- The root set is partitioned by its actual gcd with the modulus, and every
nonempty fiber has an admissible label. -/
theorem rootCount_eq_sum_gcdFibers (f : Polynomial ℤ) {q : ℕ} (hq : 0 < q) :
    rootCount f q = ∑ d ∈ stratumDivisors f q, (rootGcdFiber f q d).card := by
  unfold rootCount rootGcdFiber
  apply Finset.card_eq_sum_card_fiberwise
  intro r hr
  exact (mem_stratumDivisors f hq).mpr
    ⟨Nat.gcd_dvd_right r q, gcd_dvd_constant_of_root f (mem_filter.mp hr).2⟩

/-- Exact gcd stratification of the **actual integer root count**.
This includes all composite/bad-prime moduli, and also holds when `f.coeff 0 = 0`.
The summand for `d = q`, when admissible, counts the unit representative `0`
at modulus `1` rather than discarding it. -/
theorem rootCount_eq_sum_unitRootCount (f : Polynomial ℤ) {q : ℕ} (hq : 0 < q) :
    rootCount f q =
      ∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℤ) ∣ f.coeff 0),
        unitRootCount (reducedPolynomial f d) (q / d) := by
  rw [rootCount_eq_sum_gcdFibers f hq]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hdq, hdc⟩ := (mem_stratumDivisors f hq).mp hd
  exact card_rootGcdFiber f hq hdq hdc

/-- Equivalent indexing by positive divisors of `gcd(q, |f(0)|)`.
It remains valid at constant coefficient zero because `q > 0`. -/
theorem stratumDivisors_eq_gcd_divisors (f : Polynomial ℤ) {q : ℕ} (hq : 0 < q) :
    stratumDivisors f q = (q.gcd (f.coeff 0).natAbs).divisors := by
  ext d
  rw [mem_stratumDivisors f hq, Nat.mem_divisors]
  simp only [Int.natCast_dvd, Nat.dvd_gcd_iff,
    (Nat.gcd_pos_of_pos_left (f.coeff 0).natAbs hq).ne', ne_eq, not_false_eq_true,
    and_true]

/-- The same formula in the `d ∣ gcd(q, |f(0)|)` notation of §4.1. -/
theorem rootCount_eq_sum_unitRootCount_gcd (f : Polynomial ℤ) {q : ℕ} (hq : 0 < q) :
    rootCount f q =
      ∑ d ∈ (q.gcd (f.coeff 0).natAbs).divisors,
        unitRootCount (reducedPolynomial f d) (q / d) := by
  rw [← stratumDivisors_eq_gcd_divisors f hq]
  exact rootCount_eq_sum_unitRootCount f hq

/-- For zero constant coefficient, all positive divisors of `q` are admissible;
no exclusion of `c = 0` is necessary. -/
theorem stratumDivisors_of_constant_eq_zero (f : Polynomial ℤ) (q : ℕ)
    (hc : f.coeff 0 = 0) : stratumDivisors f q = q.divisors := by
  simp [stratumDivisors, hc]

/-- If the modulus is coprime to the integer constant term (expressed using
its natural absolute value), every root is a unit. The representative need not
be reduced modulo `q`, and positivity of `q` is not needed for this implication. -/
theorem coprime_of_root_of_coprime_constant (f : Polynomial ℤ) {q r : ℕ}
    (hqc : q.Coprime (f.coeff 0).natAbs) (hr : (q : ℤ) ∣ f.eval (r : ℤ)) :
    r.Coprime q :=
  Nat.eq_one_of_dvd_coprimes hqc (Nat.gcd_dvd_right r q)
    (Int.natCast_dvd.mp (gcd_dvd_constant_of_root f hr))

/-- Away from the constant term, the entire root count equals the unit-root count. -/
theorem rootCount_eq_unitRootCount_of_coprime_constant (f : Polynomial ℤ) {q : ℕ}
    (hqc : q.Coprime (f.coeff 0).natAbs) : rootCount f q = unitRootCount f q := by
  unfold rootCount unitRootCount unitRootResidues
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hrq, hr⟩
    exact ⟨hrq, coprime_of_root_of_coprime_constant f hqc hr, hr⟩
  · rintro ⟨hrq, _, hr⟩
    exact ⟨hrq, hr⟩

@[simp] theorem reducedPolynomial_one (f : Polynomial ℤ) : reducedPolynomial f 1 = f := by
  simp only [reducedPolynomial, Nat.cast_one, C_1, one_mul, comp_X, Int.ediv_one,
    X_mul_divX_add]

@[simp] theorem reducedPolynomial_zero (d : ℕ) :
    reducedPolynomial (0 : Polynomial ℤ) d = 0 := by
  simp [reducedPolynomial]

@[simp] theorem reducedPolynomial_C (c : ℤ) (d : ℕ) :
    reducedPolynomial (C c) d = C (c / (d : ℤ)) := by
  simp only [reducedPolynomial, divX_C, zero_comp, mul_zero, coeff_C_zero, zero_add]

@[simp] theorem unitRootResidues_zero (f : Polynomial ℤ) : unitRootResidues f 0 = ∅ := by
  simp [unitRootResidues]

/-- The unique unit root representative at modulus one is exactly `0`. -/
@[simp] theorem unitRootResidues_one (f : Polynomial ℤ) : unitRootResidues f 1 = {0} := by
  simp [unitRootResidues]

@[simp] theorem unitRootCount_zero (f : Polynomial ℤ) : unitRootCount f 0 = 0 := by
  simp [unitRootCount]

@[simp] theorem unitRootCount_one (f : Polynomial ℤ) : unitRootCount f 1 = 1 := by
  simp [unitRootCount]

/-! ## Kernel-checked numerical examples

Each test evaluates both the existing integer `rootCount` and the stratum sum.
These are finite checks of the identity, not evidence for an asymptotic claim.
-/

/-- At the bad-prime composite modulus `20`, the only contributing strata for
`T^3 + 12` are `d = 2, 4`, with one unit root each. -/
theorem example_cubic_bad_modulus :
    rootCount (X ^ 3 + C (12 : ℤ)) 20 = 2 ∧
      (∑ d ∈ stratumDivisors (X ^ 3 + C (12 : ℤ)) 20,
        unitRootCount (reducedPolynomial (X ^ 3 + C (12 : ℤ)) d) (20 / d)) = 2 := by
  have hdiv : (20 : ℕ).divisors = {1, 2, 4, 5, 10, 20} := by decide
  simp only [stratumDivisors, hdiv, reducedPolynomial, divX_add, divX_X_pow, divX_C]
  norm_num [rootCount, unitRootCount, unitRootResidues, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_filter, Nat.Coprime]

/-- For `T^2` modulo `12`, the roots are `0,6`. The zero-constant case retains
all divisor labels; the nonzero summands have `d = 6,12`, including modulus one. -/
theorem example_zero_constant :
    rootCount (X ^ 2 : Polynomial ℤ) 12 = 2 ∧
      (∑ d ∈ stratumDivisors (X ^ 2 : Polynomial ℤ) 12,
        unitRootCount (reducedPolynomial (X ^ 2 : Polynomial ℤ) d) (12 / d)) = 2 := by
  have hdiv : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  simp only [stratumDivisors, hdiv, reducedPolynomial, divX_X_pow]
  norm_num [rootCount, unitRootCount, unitRootResidues, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_filter, Nat.Coprime]

/-- The polynomial `T^3 - T + 2` has fixed divisor `2`. At modulus `22` it
has one unit root and one nonunit root, in different gcd strata. -/
theorem example_mixed_unit_nonunit :
    rootCount (X ^ 3 + C (-1 : ℤ) * X + C 2) 22 = 2 ∧
      (∑ d ∈ stratumDivisors (X ^ 3 + C (-1 : ℤ) * X + C 2) 22,
        unitRootCount (reducedPolynomial (X ^ 3 + C (-1 : ℤ) * X + C 2) d)
          (22 / d)) = 2 := by
  have hdiv : (22 : ℕ).divisors = {1, 2, 11, 22} := by decide
  have hX : (X : Polynomial ℤ).divX = 1 := by
    simpa using (divX_X_pow (R := ℤ) (n := 1))
  simp only [stratumDivisors, hdiv, reducedPolynomial, divX_add, divX_C_mul,
    divX_X_pow, hX, divX_C]
  norm_num [rootCount, unitRootCount, unitRootResidues, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_filter, Nat.Coprime]

/-- A nonmonic cubic at a composite modulus with high bad-prime valuations:
`2*T^3 + 3*T + 6` modulo `24` has its single root in the `d = 6` stratum. -/
theorem example_nonmonic :
    rootCount (C (2 : ℤ) * X ^ 3 + C 3 * X + C 6) 24 = 1 ∧
      (∑ d ∈ stratumDivisors (C (2 : ℤ) * X ^ 3 + C 3 * X + C 6) 24,
        unitRootCount (reducedPolynomial (C (2 : ℤ) * X ^ 3 + C 3 * X + C 6) d)
          (24 / d)) = 1 := by
  have hdiv : (24 : ℕ).divisors = {1, 2, 3, 4, 6, 8, 12, 24} := by decide
  have hX : (X : Polynomial ℤ).divX = 1 := by
    simpa using (divX_X_pow (R := ℤ) (n := 1))
  simp only [stratumDivisors, hdiv, reducedPolynomial, divX_add, divX_C_mul,
    divX_X_pow, hX, divX_C]
  norm_num [rootCount, unitRootCount, unitRootResidues, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_filter, Nat.Coprime]

/-- Negative constant term and negative values are treated by integer
congruences: `T^3 - 2` modulo `6` has just the root `2`. -/
theorem example_negative_constant :
    rootCount (X ^ 3 + C (-2 : ℤ)) 6 = 1 ∧
      (∑ d ∈ stratumDivisors (X ^ 3 + C (-2 : ℤ)) 6,
        unitRootCount (reducedPolynomial (X ^ 3 + C (-2 : ℤ)) d) (6 / d)) = 1 := by
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  simp only [stratumDivisors, hdiv, reducedPolynomial, divX_add, divX_X_pow, divX_C]
  norm_num [rootCount, unitRootCount, unitRootResidues, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_filter, Nat.Coprime]

/-- The zero polynomial counts every residue. Its six strata modulo `12`
contribute `4 + 2 + 2 + 2 + 1 + 1 = 12`, the last summand being modulus one. -/
theorem example_zero_polynomial :
    rootCount (0 : Polynomial ℤ) 12 = 12 ∧
      (∑ d ∈ stratumDivisors (0 : Polynomial ℤ) 12,
        unitRootCount (reducedPolynomial (0 : Polynomial ℤ) d) (12 / d)) = 12 := by
  have hdiv : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  simp only [stratumDivisors, hdiv, reducedPolynomial_zero]
  norm_num [rootCount, unitRootCount, unitRootResidues, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_filter, Nat.Coprime]

/-- A negative constant polynomial can also have every residue as a root.
No natural-part conversion of polynomial values occurs in either count. -/
theorem example_negative_polynomial :
    rootCount (C (-12 : ℤ)) 12 = 12 ∧
      (∑ d ∈ stratumDivisors (C (-12 : ℤ)) 12,
        unitRootCount (reducedPolynomial (C (-12 : ℤ)) d) (12 / d)) = 12 := by
  have hdiv : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  simp only [stratumDivisors, hdiv, reducedPolynomial_C]
  norm_num [rootCount, unitRootCount, unitRootResidues, Finset.range_add_one,
    Finset.filter_insert, Finset.filter_singleton, Finset.sum_filter, Nat.Coprime]

/-- The full identity at modulus one includes the single root/unit `0`. -/
theorem example_modulus_one :
    rootCount (X ^ 3 + C (2 : ℤ)) 1 = 1 ∧
      (∑ d ∈ stratumDivisors (X ^ 3 + C (2 : ℤ)) 1,
        unitRootCount (reducedPolynomial (X ^ 3 + C (2 : ℤ)) d) (1 / d)) = 1 := by
  simp [stratumDivisors, Finset.filter_singleton]

end Erdos975.RootGcdStratification
