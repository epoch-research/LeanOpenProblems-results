import Submission.GPY.Detector

/-!
# Exact expansion of the GPY divisor weights

The two GPY moment estimates start with the identities formalized here:
expand a squared truncated divisor sum, group the two divisors by their lcm,
and then partition the modulus by roots of the tuple product.  These are
finite identities, valid for arbitrary coefficients and arbitrary test
functions.  No asymptotic or prime-distribution hypothesis is used.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace GPY.DivisorExpansion

/-- An arbitrary truncated divisor sum associated with a finite tuple. -/
noncomputable def divisorWeight (D : Finset ℕ) (w : ℕ → ℝ)
    (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ D, if d ∣ Detector.tupleProduct S n then w d else 0

/-- The two divisor conditions combine into a single lcm condition. -/
theorem divisorWeight_sq (D : Finset ℕ) (w : ℕ → ℝ)
    (S : Finset ℕ) (n : ℕ) :
    (divisorWeight D w S n) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D,
        if Nat.lcm d e ∣ Detector.tupleProduct S n then w d * w e else 0 := by
  classical
  rw [pow_two, divisorWeight, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  by_cases h₁ : d ∣ Detector.tupleProduct S n <;>
    by_cases h₂ : e ∣ Detector.tupleProduct S n <;>
    simp [h₁, h₂, Nat.lcm_dvd_iff]

/-- Exact second-moment expansion with an arbitrary arithmetic test function.
Taking `f=1` gives GPY's unweighted moment; taking
`f n = theta (n+h₀)` gives the prime-weighted moment. -/
theorem weighted_square_expansion (A D : Finset ℕ) (w : ℕ → ℝ)
    (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ A, f n * (divisorWeight D w S n) ^ 2) =
      ∑ d ∈ D, ∑ e ∈ D,
        (w d * w e) * ∑ n ∈ A,
          if Nat.lcm d e ∣ Detector.tupleProduct S n then f n else 0 := by
  classical
  calc
    _ = ∑ n ∈ A, ∑ d ∈ D, ∑ e ∈ D,
        if Nat.lcm d e ∣ Detector.tupleProduct S n then
          f n * (w d * w e) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [divisorWeight_sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      split_ifs <;> simp_all
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ A,
        if Nat.lcm d e ∣ Detector.tupleProduct S n then
          f n * (w d * w e) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      split_ifs <;> simp_all [mul_comm]

/-- GPY's explicit coefficient, including the factorial normalization. -/
noncomputable def gpyCoefficient (R ell : ℕ) (S : Finset ℕ) (d : ℕ) : ℝ :=
  (1 / ((S.card + ell).factorial : ℝ)) *
    ((μ d : ℝ) * Real.log ((R : ℝ) / (d : ℝ)) ^ (S.card + ell))

/-- The abstract divisor weight specializes exactly to the concrete GPY one. -/
theorem truncated_eq_divisorWeight (R ell : ℕ) (S : Finset ℕ) (n : ℕ) :
    Detector.truncated R ell S n =
      divisorWeight (Finset.Icc 1 R) (gpyCoefficient R ell S) S n := by
  classical
  simp only [Detector.truncated, divisorWeight, gpyCoefficient, ← Finset.sum_filter,
    Finset.mul_sum]

/-- A direct expansion of the actual GPY truncated weight. -/
theorem gpy_weighted_square_expansion (A : Finset ℕ) (R ell : ℕ)
    (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ A, f n * (Detector.truncated R ell S n) ^ 2) =
      ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (gpyCoefficient R ell S d * gpyCoefficient R ell S e) *
          ∑ n ∈ A, if Nat.lcm d e ∣ Detector.tupleProduct S n then f n else 0 := by
  simpa only [truncated_eq_divisorWeight] using
    weighted_square_expansion A (Finset.Icc 1 R) (gpyCoefficient R ell S) S f

/-- The roots of the tuple product modulo `q`. -/
noncomputable def roots (q : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => q ∣ Detector.tupleProduct S a)

/-- Divisibility of the tuple product depends only on the residue class of
its argument, even for nonsquarefree moduli. -/
theorem tuple_dvd_mod_iff (q : ℕ) (S : Finset ℕ) (n : ℕ) :
    q ∣ Detector.tupleProduct S (n % q) ↔ q ∣ Detector.tupleProduct S n := by
  have hmod : Detector.tupleProduct S (n % q) ≡ Detector.tupleProduct S n [MOD q] := by
    unfold Detector.tupleProduct
    apply Nat.ModEq.prod
    intro h hh
    change ((n % q + h) % q) = ((n + h) % q)
    exact Nat.mod_add_mod n q h
  exact hmod.dvd_iff (dvd_refl q)

theorem mem_roots_mod {q : ℕ} (hq : 0 < q) (S : Finset ℕ) (n : ℕ) :
    n % q ∈ roots q S ↔ q ∣ Detector.tupleProduct S n := by
  simp only [roots, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hq, true_and]
  exact tuple_dvd_mod_iff q S n

/-- Exact partition by residue classes.  Applied with a prime test function,
this is the point at which prime counts in arithmetic progressions enter. -/
theorem split_by_root_residues {q : ℕ} (hq : 0 < q)
    (A S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ A, if q ∣ Detector.tupleProduct S n then f n else 0) =
      ∑ a ∈ roots q S, ∑ n ∈ A, if n % q = a then f n else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hsingle : (∑ a ∈ roots q S, if n % q = a then f n else 0) =
      if n % q ∈ roots q S then f n else 0 := by
    simpa using (Finset.sum_ite_eq (roots q S) (n % q) (fun _ => f n))
  rw [hsingle]
  simp only [mem_roots_mod hq]

/-- There are at most `q` root classes. -/
theorem card_roots_le (q : ℕ) (S : Finset ℕ) : (roots q S).card ≤ q := by
  classical
  simpa [roots] using Finset.card_filter_le (Finset.range q)
    (fun a => q ∣ Detector.tupleProduct S a)

/-- The prime shift translates the residue class; this translation does not
collapse distinct residue classes. -/
theorem shifted_residue_iff {q a n h : ℕ} (ha : a < q) :
    (n + h) % q = (a + h) % q ↔ n % q = a := by
  constructor
  · intro hs
    have hm : n ≡ a [MOD q] := (Nat.ModEq.refl h).add_right_cancel hs
    change n % q = a % q at hm
    simpa [Nat.mod_eq_of_lt ha] using hm
  · intro hs
    have hm : n ≡ a [MOD q] := by
      change n % q = a % q
      simpa [Nat.mod_eq_of_lt ha] using hs
    exact hm.add_right h


/-- Root classes in which the prime shift is coprime to the modulus. -/
noncomputable def reducedRoots (q : ℕ) (S : Finset ℕ) (h : ℕ) : Finset ℕ :=
  (roots q S).filter (fun a => Nat.Coprime (a + h) q)

/-- A prime strictly larger than a positive modulus cannot lie in a
non-reduced residue class modulo it. -/
theorem theta_zero_of_nonreduced {q a n h : ℕ} (hq : 0 < q)
    (hres : n % q = a) (hbad : ¬ Nat.Coprime (a + h) q)
    (hlarge : q < n + h) : Detector.theta (n + h) = 0 := by
  classical
  by_cases hp : (n + h).Prime
  · obtain ⟨r, hr, hra, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hmod : a + h ≡ n + h [MOD q] := by
      have hn : a ≡ n [MOD q] := by
        simpa [hres] using Nat.mod_modEq n q
      exact hn.add_right h
    have hrn : r ∣ n + h := (hmod.dvd_iff hrq).mp hra
    have hre : r = n + h := ((Nat.dvd_prime hp).mp hrn).resolve_left hr.ne_one
    rw [hre] at hrq
    exact False.elim ((Nat.not_dvd_of_pos_of_lt hq hlarge) hrq)
  · simp [Detector.theta, hp]

/-- For shifts greater than the modulus, the prime-weighted root sum contains
only reduced residue classes.  This isolates the precise class of progression
errors addressed by Bombieri–Vinogradov. -/
theorem prime_sum_split_by_reduced_roots {q h : ℕ} (hq : 0 < q)
    (A S : Finset ℕ) (hlarge : ∀ n ∈ A, q < n + h) :
    (∑ n ∈ A, if q ∣ Detector.tupleProduct S n then Detector.theta (n + h) else 0) =
      ∑ a ∈ reducedRoots q S h, ∑ n ∈ A,
        if n % q = a then Detector.theta (n + h) else 0 := by
  classical
  rw [split_by_root_residues hq]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hnot
  have hbad : ¬ Nat.Coprime (a + h) q := by
    intro hcop
    exact hnot (Finset.mem_filter.mpr ⟨ha, hcop⟩)
  apply Finset.sum_eq_zero
  intro n hn
  split_ifs with hr
  · exact theta_zero_of_nonreduced hq hr hbad (hlarge n hn)
  · rfl

/-- In the GPY range `q ≤ X` the non-reduced residue classes make no
contribution to a prime-weighted moment on `(X,2X]`. -/
theorem dyadic_prime_sum_reduced {q X h : ℕ} (hq : 0 < q) (hqX : q ≤ X)
    (S : Finset ℕ) :
    (∑ n ∈ Finset.Ioc X (2 * X),
      if q ∣ Detector.tupleProduct S n then Detector.theta (n + h) else 0) =
      ∑ a ∈ reducedRoots q S h, ∑ n ∈ Finset.Ioc X (2 * X),
        if n % q = a then Detector.theta (n + h) else 0 := by
  apply prime_sum_split_by_reduced_roots hq
  intro n hn
  have hn' := (Finset.mem_Ioc.mp hn).1
  omega


#print axioms divisorWeight_sq
#print axioms weighted_square_expansion
#print axioms truncated_eq_divisorWeight
#print axioms gpy_weighted_square_expansion
#print axioms tuple_dvd_mod_iff
#print axioms mem_roots_mod
#print axioms split_by_root_residues
#print axioms card_roots_le
#print axioms shifted_residue_iff
#print axioms theta_zero_of_nonreduced
#print axioms prime_sum_split_by_reduced_roots
#print axioms dyadic_prime_sum_reduced

end GPY.DivisorExpansion
