import Submission.GPY.SingularSubsets
import Submission.GPY.DivisorSquareTail

/-!
# Convergence of the singular-series Euler product

For a fixed finite set of shifts, primes larger than every shift give
pairwise distinct residues.  The corresponding local factor is
`1 + O_k(p⁻²)`, so the product over primes converges.  This file defines
that product and proves its convergence without assuming the Gallagher
average.  Uniform control while the set of shifts grows remains separate.
-/

open Filter Real Finset
open scoped BigOperators Topology

namespace GPY.SingularConvergence

open GPY.SingularSubsets

/-- A uniform quadratic remainder in Bernoulli's inequality. -/
theorem one_sub_pow_quadratic (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    0 ≤ (1 - u) ^ k - (1 - (k : ℝ) * u) ∧
      (1 - u) ^ k - (1 - (k : ℝ) * u) ≤ (k : ℝ) ^ 2 * u ^ 2 := by
  constructor
  · have h := one_add_mul_le_pow (a := -u) (by linarith : (-2 : ℝ) ≤ -u) k
    have hb : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
      simpa only [← sub_eq_add_neg, mul_neg] using h
    linarith
  · induction k with
    | zero => simp
    | succ n ih =>
      have hbase : 0 ≤ 1 - u := by linarith
      have hmul := mul_le_mul_of_nonneg_left ih hbase
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hp : 0 ≤ (n : ℝ) ^ 2 * u ^ 2 * u := by positivity
      have hp' : 0 ≤ ((n : ℝ) + 1) * u ^ 2 := by positivity
      rw [pow_succ, Nat.cast_succ]
      nlinarith

/-- The local factor when the `k` occupied residues are all distinct. -/
noncomputable def distinctFactor (k q : ℕ) : ℝ :=
  (1 - (k : ℝ) / (q : ℝ)) / (1 - 1 / (q : ℝ)) ^ k

/-- For `q ≥ max(2,k)`, a distinct-residue factor differs from 1 by at most
`2^k k²/q²`. -/
theorem distinctFactor_bounds (k q : ℕ) (hq : 2 ≤ q) (hkq : k ≤ q) :
    0 ≤ distinctFactor k q ∧ distinctFactor k q ≤ 1 ∧
      1 - distinctFactor k q ≤ ((2 : ℝ) ^ k * (k : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
  let u : ℝ := 1 / (q : ℝ)
  let D : ℝ := (1 - u) ^ k
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := by linarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu2 : u ≤ 1 / 2 := by
    dsimp [u]
    apply (div_le_iff₀ hqp).2
    linarith
  have hu1 : u ≤ 1 := by linarith
  have hD : (1 / 2 : ℝ) ^ k ≤ D := by
    dsimp [D]
    apply pow_le_pow_left₀ (by norm_num)
    linarith
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hkq
  have hnum : 0 ≤ 1 - (k : ℝ) * u := by
    have h : (k : ℝ) * u ≤ 1 := by
      dsimp [u]
      rw [mul_one_div]
      exact (div_le_one hqp).2 hkR
    linarith
  have hquad := one_sub_pow_quadratic u hu0 hu1 k
  have he : distinctFactor k q = (1 - (k : ℝ) * u) / D := by
    dsimp [distinctFactor, u, D]
    rw [mul_one_div]
  have hbase0 : 0 ≤ distinctFactor k q := by
    rw [he]
    exact div_nonneg hnum hDp.le
  have hbase1 : distinctFactor k q ≤ 1 := by
    rw [he]
    exact (div_le_one hDp).2 (by dsimp [D] at *; linarith [hquad.1])
  have hrem : 1 - distinctFactor k q = (D - (1 - (k : ℝ) * u)) / D := by
    rw [he]
    field_simp
  have hnum0 : 0 ≤ (k : ℝ) ^ 2 * u ^ 2 := by positivity
  have hnumle : D - (1 - (k : ℝ) * u) ≤ (k : ℝ) ^ 2 * u ^ 2 := by
    simpa [D] using hquad.2
  have hhalf : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hdiv := div_le_div₀ hnum0 hnumle hhalf hD
  have heq : ((k : ℝ) ^ 2 * u ^ 2) / (1 / 2 : ℝ) ^ k =
      ((2 : ℝ) ^ k * (k : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
    dsimp [u]
    simp only [div_eq_mul_inv, ← inv_pow]
    simp only [one_mul, inv_inv]
    ring
  exact ⟨hbase0, hbase1, by rw [hrem, ← heq]; exact hdiv⟩

/-- If `q` exceeds all the shifts, the residues of the set are distinct. -/
theorem setResidues_eq_of_sup_lt (S : Finset ℕ) (q : ℕ) (hq : S.sup id < q) :
    setResidues q S = S := by
  classical
  unfold setResidues
  have hmod : ∀ n ∈ S, n % q = n := by
    intro n hn
    exact Nat.mod_eq_of_lt ((Finset.le_sup hn).trans_lt hq)
  calc
    _ = S.image id := Finset.image_congr (fun n hn => hmod n hn)
    _ = S := Finset.image_id

/-- A finite set of integers below `q` has at most `q` elements. -/
theorem card_le_of_sup_lt (S : Finset ℕ) (q : ℕ) (hq : S.sup id < q) :
    S.card ≤ q := by
  have hs : S ⊆ Finset.range q := by
    intro n hn
    exact Finset.mem_range.mpr ((Finset.le_sup hn).trans_lt hq)
  simpa using Finset.card_le_card hs

/-- Beyond all shifts, the unordered local factor has the distinct-residue
formula. -/
theorem setLocalFactor_eq_distinctFactor (S : Finset ℕ) (q : ℕ)
    (hq : S.sup id < q) (hqpos : 0 < q) :
    setLocalFactor q S = distinctFactor S.card q := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
  rw [setLocalFactor, setResidues_eq_of_sup_lt S q hq, distinctFactor]
  congr 1
  field_simp

/-- The local factor with nonprimes replaced by 1, so its product over all
naturals is the singular series over primes. -/
noncomputable def primeFactor (S : Finset ℕ) (q : ℕ) : ℝ :=
  if q.Prime then setLocalFactor q S else 1

/-- The deviation of each prime factor from 1 is summable for any fixed
finite set of shifts. -/
theorem summable_primeFactor_sub_one (S : Finset ℕ) :
    Summable (fun q : ℕ => primeFactor S q - 1) := by
  let C : ℝ := (2 : ℝ) ^ S.card * (S.card : ℝ) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hseries : Summable (fun q : ℕ => C * (1 / (q : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left C
  apply hseries.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (max 2 (S.sup id + 1))] with q hq
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hsup : S.sup id < q := by
    have := (le_max_right 2 (S.sup id + 1)).trans hq
    omega
  have hkq : S.card ≤ q := card_le_of_sup_lt S q hsup
  have hb := distinctFactor_bounds S.card q hq2 hkq
  by_cases hp : q.Prime
  · rw [primeFactor, if_pos hp, setLocalFactor_eq_distinctFactor S q hsup (by omega)]
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : distinctFactor S.card q - 1 ≤ 0)]
    have heq : C * (1 / (q : ℝ) ^ 2) =
        ((2 : ℝ) ^ S.card * (S.card : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
      dsimp [C]
      ring
    rw [heq]
    linarith [hb.2.2]
  · simp only [primeFactor, if_neg hp, sub_self, norm_zero]
    exact mul_nonneg hC (by positivity)

/-- The singular series is the convergent product over prime moduli. -/
noncomputable def singularSeries (S : Finset ℕ) : ℝ :=
  ∏' q : ℕ, primeFactor S q

theorem multipliable_primeFactor (S : Finset ℕ) : Multipliable (primeFactor S) := by
  have h := Real.multipliable_one_add_of_summable (summable_primeFactor_sub_one S)
  simpa only [add_sub_cancel] using h

/-- Finite prime-cutoff products converge to the defined singular series for
each fixed finite set of shifts. -/
theorem tendsto_singularSeries_product (S : Finset ℕ) :
    Tendsto (fun Y : ℕ => ∏ q ∈ Finset.range Y, primeFactor S q)
      atTop (𝓝 (singularSeries S)) := by
  exact (multipliable_primeFactor S).tendsto_prod_tprod_nat

#print axioms one_sub_pow_quadratic
#print axioms distinctFactor_bounds
#print axioms setResidues_eq_of_sup_lt
#print axioms summable_primeFactor_sub_one
#print axioms multipliable_primeFactor
#print axioms tendsto_singularSeries_product

end GPY.SingularConvergence
