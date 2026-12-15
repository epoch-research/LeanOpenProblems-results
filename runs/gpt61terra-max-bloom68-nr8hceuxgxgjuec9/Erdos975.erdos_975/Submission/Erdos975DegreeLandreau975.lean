import Submission.Erdos975WeightedSieve975

/-!
# A degree-based cutoff for the Landreau sieve

For a fixed polynomial, the sum of the absolute values of the coefficients can
be absorbed into the input cutoff.  Thus eventually `f(n)^2 ≤ N^(2d+1)` for
`n ≤ N`, where `d` is the degree, without putting coefficient sizes in the
Landreau exponent.  The same argument works for the natural truncation of
negative values appearing in the specification.
-/

open Polynomial Finset Filter
open scoped Topology
namespace Erdos975DegreeLandreau975

open Erdos975Landreau975 Erdos975WeightedSieve975

/-- The `ℓ¹`-mass of the coefficients up through the degree. -/
def coefficientMass (f : ℤ[X]) : ℕ :=
  ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs

/-- A signed-coefficient size bound, uniform for `n ≤ N`. -/
theorem value_le_coefficientMass_mul_degree (f : ℤ[X]) (N n : ℕ)
    (hN : 1 ≤ N) (hn : n ≤ N) :
    value f n ≤ coefficientMass f * N ^ f.natDegree := by
  have heval : f.eval (n : ℤ) ≤
      ((coefficientMass f * N ^ f.natDegree : ℕ) : ℤ) := by
    rw [Polynomial.eval_eq_sum_range]
    simp only [coefficientMass, Nat.cast_sum, Finset.sum_mul, Nat.cast_mul, Nat.cast_pow]
    apply Finset.sum_le_sum
    intro i hi
    have hiD : i ≤ f.natDegree := by simpa using hi
    have hp : (n : ℤ) ^ i ≤ (N : ℤ) ^ f.natDegree := by
      have hnat : n ^ i ≤ N ^ f.natDegree :=
        (Nat.pow_le_pow_left hn i).trans (Nat.pow_le_pow_right hN hiD)
      exact_mod_cast hnat
    calc
      f.coeff i * (n : ℤ) ^ i ≤ ((f.coeff i).natAbs : ℤ) * (n : ℤ) ^ i :=
        mul_le_mul_of_nonneg_right Int.le_natAbs (by positivity)
      _ ≤ ((f.coeff i).natAbs : ℤ) * (N : ℤ) ^ f.natDegree :=
        mul_le_mul_of_nonneg_left hp (by positivity)
  exact (Int.toNat_le).mpr heval

/-- Once the cutoff dominates the square of the coefficient mass, the square
of every truncated polynomial value is bounded by a degree-only power. -/
theorem value_sq_le_degree_pow (f : ℤ[X]) (N n : ℕ) (hN : 1 ≤ N)
    (hn : n ≤ N) (hcoef : coefficientMass f ^ 2 ≤ N) :
    (value f n) ^ 2 ≤ N ^ (2 * f.natDegree + 1) := by
  have hb := value_le_coefficientMass_mul_degree f N n hN hn
  calc
    (value f n) ^ 2 ≤ (coefficientMass f * N ^ f.natDegree) ^ 2 :=
      Nat.pow_le_pow_left hb 2
    _ = coefficientMass f ^ 2 * N ^ (2 * f.natDegree) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm f.natDegree 2]
    _ ≤ N * N ^ (2 * f.natDegree) := Nat.mul_le_mul_right _ hcoef
    _ = N ^ (2 * f.natDegree + 1) := by rw [pow_succ]; ac_rfl

/-- Landreau plus finite interchange with an arbitrary supplied square-size
bound.  This isolates the sieve step from the polynomial coefficient bound. -/
theorem divisorMoment_le_weightedRoots_of_square_bound (f : ℤ[X]) (k r N : ℕ)
    (hr : 0 < r) (hN : 2 ≤ N)
    (hsize : ∀ n ∈ Ioc 0 N, (value f n) ^ 2 ≤ N ^ k) :
    divisorMoment f r N ≤ (2 ^ (k * r) : ℝ) * weightedRoots f (k * r) N := by
  classical
  let E := k * r
  let W : ℕ → ℝ := fun q ↦ ((tau q) ^ E : ℝ)
  have hpoint (n : ℕ) (hn : n ∈ Ioc 0 N) :
      ((tau (value f n)) ^ r : ℝ) ≤ (2 ^ E : ℝ) *
        ∑ q ∈ Ioc 0 N, if rootPredicate f q n then W q else 0 := by
    by_cases hv : value f n = 0
    · have hz : (tau (value f n) : ℝ) ^ r = 0 := by
        simp [hv, tau, hr.ne']
      rw [hz]
      positivity
    · have hvpos : 0 < value f n := Nat.pos_of_ne_zero hv
      have hvalpos : 0 ≤ f.eval (n : ℤ) := by
        by_contra h
        have hh : f.eval (n : ℤ) ≤ 0 := by omega
        have hz : (f.eval (n : ℤ)).toNat = 0 := Int.toNat_of_nonpos hh
        exact hv (by simpa [value] using hz)
      have hvcast : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
        Int.toNat_of_nonneg hvalpos
      have hland := landreau_moment N k r (value f n) hN hv (hsize n hn)
      have hsubset : (value f n).divisors.filter (fun q ↦ q ≤ N) ⊆
          (Ioc 0 N).filter (fun q ↦ rootPredicate f q n) := by
        intro q hq
        have hq' := mem_filter.mp hq
        have hdvd : q ∣ value f n := (Nat.mem_divisors.mp hq'.1).1
        have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hdvd hvpos
        have hi : (q : ℤ) ∣ f.eval (n : ℤ) := by
          rw [← hvcast]
          exact Int.natCast_dvd_natCast.mpr hdvd
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqpos, hq'.2⟩, hi⟩
      have hsum : (∑ q ∈ (value f n).divisors.filter (fun q ↦ q ≤ N), W q) ≤
          ∑ q ∈ Ioc 0 N, if rootPredicate f q n then W q else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro q _ _; dsimp [W]; positivity)
      have hlandR : ((tau (value f n)) ^ r : ℝ) ≤ (2 ^ E : ℝ) *
          ∑ q ∈ (value f n).divisors.filter (fun q ↦ q ≤ N), W q := by
        dsimp [E, W]
        exact_mod_cast hland
      exact hlandR.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  unfold divisorMoment
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (2 ^ E : ℝ) *
        ∑ q ∈ Ioc 0 N, if rootPredicate f q n then W q else 0 :=
      Finset.sum_le_sum hpoint
    _ = (2 ^ E : ℝ) * ∑ q ∈ Ioc 0 N,
        ∑ n ∈ Ioc 0 N, if rootPredicate f q n then W q else 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (2 ^ E : ℝ) * weightedRoots f E N := by
      congr 1
      unfold weightedRoots rootCount Erdos975Periodic.count
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [W]
      split_ifs <;> simp

/-- For a fixed polynomial, coefficient size affects only the threshold;
the Landreau weight exponent is determined by its degree and moment. -/
theorem divisorMoment_le_weightedRoots_eventually_degree (f : ℤ[X]) (r : ℕ)
    (hr : 0 < r) : ∀ᶠ N : ℕ in atTop,
    divisorMoment f r N ≤ (2 ^ ((2 * f.natDegree + 1) * r) : ℝ) *
      weightedRoots f ((2 * f.natDegree + 1) * r) N := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    eventually_ge_atTop (coefficientMass f ^ 2)] with N hN hcoef
  apply divisorMoment_le_weightedRoots_of_square_bound f (2 * f.natDegree + 1) r N hr hN
  intro n hn
  exact value_sq_le_degree_pow f N n (by omega) (mem_Ioc.mp hn).2 hcoef

#print axioms value_le_coefficientMass_mul_degree
#print axioms value_sq_le_degree_pow
#print axioms divisorMoment_le_weightedRoots_of_square_bound
#print axioms divisorMoment_le_weightedRoots_eventually_degree

end Erdos975DegreeLandreau975
