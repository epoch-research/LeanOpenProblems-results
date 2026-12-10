import Submission.Root975Mean

set_option autoImplicit false

/-!
# An analytic Euler-product criterion for real multiplicative coefficients

Uniform bounds at positive prime-power exponents, with only finitely many
nonzero first prime coefficients, imply absolute summability after division by
`n`. This is proved from local geometric estimates and bounded finite sums;
global Euler-product convergence is not an input. Positive local factors then
give a strictly positive global sum.

The namespace also provides weighted prime-power convolution identities and a
uniform convolution bound when one local coefficient sequence has bounded degree.
Only `Root975Mean` (and hence Mathlib) is imported.
-/

noncomputable section

open Finset
open scoped Topology

namespace Root975EulerCriterion

/-- The nonconstant absolute part of the local factor. -/
def primeTail (b : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑' k : ℕ, |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)

/-- The full signed local factor, including exponent zero. -/
def localFactor (b : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑' k : ℕ, b (p ^ k) / (p : ℝ) ^ k

/-- Division by the index, as an arithmetic function. The value at zero is zero. -/
def weighted (b : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := b n / (n : ℝ)
  map_zero' := by simp

@[simp] theorem weighted_apply (b : ArithmeticFunction ℝ) (n : ℕ) :
    weighted b n = b n / (n : ℝ) := rfl

theorem weighted_isMultiplicative {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative) :
    (weighted b).IsMultiplicative := by
  refine ⟨by simp [hb.map_one], ?_⟩
  intro m n hmn
  simp only [weighted_apply, hb.map_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm]

@[simp] theorem norm_div_nat_pow (x : ℝ) (p k : ℕ) :
    ‖x / (p : ℝ) ^ k‖ = |x| / (p : ℝ) ^ k := by
  rw [norm_div, norm_pow, Real.norm_natCast, Real.norm_eq_abs]

/-- A geometric majorant, with an arbitrary fixed shift. -/
theorem summable_div_pow_add {p : ℕ} (hp : 1 < p) (B : ℝ) (d : ℕ) :
    Summable (fun k : ℕ => B / (p : ℝ) ^ (k + d)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_trans Nat.zero_lt_one hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hs := (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / p)
    ((div_lt_one hp0).mpr hp1)).mul_left (B / (p : ℝ) ^ d)
  apply hs.congr
  intro k
  simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

/-- A bound on the positive exponents is sufficient: the exponent-zero term
is just a single finite term and need not satisfy the bound. -/
theorem local_abs_summable_of_bound {b : ℕ → ℝ} {p : ℕ} (hp : p.Prime)
    {B : ℝ} (hbound : ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B) :
    Summable (fun k : ℕ => |b (p ^ k)| / (p : ℝ) ^ k) := by
  apply (summable_nat_add_iff 1).mp
  apply (summable_div_pow_add hp.one_lt B 1).of_nonneg_of_le
  · intro k
    positivity
  · intro k
    exact div_le_div_of_nonneg_right (hbound (k + 1) (by omega)) (by positivity)

/-- Every prime is at least two, so the tail starting at exponent `d ≥ 1`
is bounded by `2 B / p^d`. -/
theorem local_abs_tail_le {b : ℕ → ℝ} {p : ℕ} (hp : p.Prime)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    (d : ℕ) (hd : 1 ≤ d) :
    (∑' k : ℕ, |b (p ^ (k + d))| / (p : ℝ) ^ (k + d)) ≤
      2 * B / (p : ℝ) ^ d := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hs := (summable_nat_add_iff d).mpr (local_abs_summable_of_bound hp hbound)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)).mul_left (B / (p : ℝ) ^ d)
  calc
    (∑' k : ℕ, |b (p ^ (k + d))| / (p : ℝ) ^ (k + d))
        ≤ ∑' k : ℕ, (B / (p : ℝ) ^ d) * ((1 : ℝ) / 2) ^ k := by
      apply hs.tsum_le_tsum _ hg.summable
      intro k
      calc
        |b (p ^ (k + d))| / (p : ℝ) ^ (k + d)
            ≤ B / (p : ℝ) ^ (k + d) :=
          div_le_div_of_nonneg_right (hbound (k + d) (by omega)) (by positivity)
        _ = (B / (p : ℝ) ^ d) * (1 / (p : ℝ)) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (B / (p : ℝ) ^ d) * ((1 : ℝ) / 2) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv k) (by positivity)
    _ = 2 * B / (p : ℝ) ^ d := by
      rw [hg.tsum_eq]
      norm_num
      ring

theorem primeTail_nonneg (b : ℕ → ℝ) (p : ℕ) : 0 ≤ primeTail b p := by
  exact tsum_nonneg (fun _ => by positivity)

/-- The first-order term is supported on a fixed finite set; all remaining
terms have the summable majorant `2 B / p²`. -/
theorem primeTail_le {b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    (S : Finset ℕ) (hzero : ∀ p : ℕ, p.Prime → p ∉ S → b p = 0)
    {p : ℕ} (hp : p.Prime) :
    primeTail b p ≤ (if p ∈ S then B / (p : ℝ) else 0) + 2 * B / (p : ℝ) ^ 2 := by
  have hs := (summable_nat_add_iff 1).mpr (local_abs_summable_of_bound hp (hbound p hp))
  have hsplit : primeTail b p = |b p| / (p : ℝ) +
      ∑' k : ℕ, |b (p ^ (k + 2))| / (p : ℝ) ^ (k + 2) := by
    rw [primeTail, hs.tsum_eq_zero_add]
    simp only [zero_add, pow_one, Nat.add_assoc]
  rw [hsplit]
  apply add_le_add _ (local_abs_tail_le hp hB (hbound p hp) 2 (by omega))
  by_cases hpS : p ∈ S
  · simp only [if_pos hpS]
    exact div_le_div_of_nonneg_right (by simpa using hbound p hp 1 le_rfl) (by positivity)
  · simp [hpS, hzero p hp hpS]

/-- Summability of the absolute local tails is obtained before any global
Euler-product theorem is used. -/
theorem summable_primeTail {b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    (S : Finset ℕ) (hzero : ∀ p : ℕ, p.Prime → p ∉ S → b p = 0) :
    Summable (fun p : Nat.Primes => primeTail b p) := by
  have hfirst : Summable (fun n : ℕ => if n ∈ S then B / (n : ℝ) else 0) :=
    summable_of_ne_finset_zero (fun n hn => if_neg hn)
  have hsecond : Summable (fun n : ℕ => 2 * B / (n : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2)).mul_left (2 * B)
  apply ((hfirst.add hsecond).subtype Nat.Prime).of_nonneg_of_le
  · intro p
    exact primeTail_nonneg b p
  · intro p
    exact primeTail_le hB hbound S hzero p.property

/-- **The local-to-global summability step.** For a nonnegative multiplicative
function, summable local tails bound every finite sum by the same exponential.
The finite smooth-number identity requires only local summability. -/
theorem summable_of_summable_prime_tails {f : ℕ → ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hnonneg : ∀ n : ℕ, 0 ≤ f n)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hloc : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => ‖f (p ^ k)‖))
    (htails : Summable (fun p : Nat.Primes => ∑' k : ℕ, f (p.val ^ (k + 1)))) :
    Summable f := by
  classical
  let t : ℕ → ℝ := fun p => ∑' k : ℕ, f (p ^ (k + 1))
  have ht0 : ∀ p : ℕ, 0 ≤ t p := fun p => tsum_nonneg (fun k => hnonneg _)
  have hfactor {p : ℕ} (hp : p.Prime) : (∑' k : ℕ, f (p ^ k)) = 1 + t p := by
    rw [(hloc hp).of_norm.tsum_eq_zero_add]
    simp only [pow_zero, hf1, t]
  apply summable_of_sum_range_le (c := Real.exp (∑' p : Nat.Primes, t p)) hnonneg
  intro N
  obtain ⟨hsm, hprod⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf1 hmul hloc N
  calc
    (∑ n ∈ range N, f n) = ∑ n ∈ (range N).subtype (· ∈ Nat.smoothNumbers N), f n := by
      rw [Finset.sum_subtype_eq_sum_filter]
      symm
      apply Finset.sum_filter_of_ne
      intro n hn hn0
      have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h => hn0 (h ▸ hf0))
      exact Nat.mem_smoothNumbers_of_lt hnpos (mem_range.mp hn)
    _ ≤ ∑' n : Nat.smoothNumbers N, f n :=
      hsm.of_norm.sum_le_tsum _ (fun n _ => hnonneg n)
    _ = ∏ p ∈ N.primesBelow, (1 + t p) := by
      rw [hprod.tsum_eq]
      exact Finset.prod_congr rfl (fun p hp => hfactor (Nat.mem_primesBelow.mp hp).2)
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, t p) := Real.prod_one_add_le_exp_sum _ ht0
    _ ≤ Real.exp (∑' p : Nat.Primes, t p) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.sum_subtype_of_mem t (fun p hp => (Nat.mem_primesBelow.mp hp).2)]
      change (∑ p ∈ (N.primesBelow.subtype Nat.Prime : Finset Nat.Primes), t p) ≤ _
      exact htails.sum_le_tsum (ι := Nat.Primes) _ (fun p _ => ht0 p)

/-- **Absolute convergence criterion with finitely many first-order exceptions.**
No convergence assumption, either global or for an Euler product, appears here. -/
theorem summable_abs_div_of_finite_prime_support {b : ArithmeticFunction ℝ}
    (hb : b.IsMultiplicative) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    (S : Finset ℕ) (hzero : ∀ p : ℕ, p.Prime → p ∉ S → b p = 0) :
    Summable (fun n : ℕ => |b n| / (n : ℝ)) := by
  let f : ℕ → ℝ := fun n => |b n| / (n : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f, hb.map_one]
  have hfnonneg : ∀ n : ℕ, 0 ≤ f n := fun n => by dsimp [f]; positivity
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hmn
    simp only [f, hb.map_mul_of_coprime hmn, abs_mul, Nat.cast_mul, div_mul_div_comm]
  apply summable_of_summable_prime_tails hf0 hf1 hfnonneg hfmul
  · intro p hp
    simp_rw [Real.norm_of_nonneg (hfnonneg _)]
    simpa only [f, Nat.cast_pow] using local_abs_summable_of_bound hp (hbound p hp)
  · simpa only [f, Nat.cast_pow, primeTail] using summable_primeTail hB hbound S hzero

/-- The common formulation with a positive exceptional modulus `M`. -/
theorem summable_abs_div_of_exceptional_modulus {b : ArithmeticFunction ℝ}
    (hb : b.IsMultiplicative) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    {M : ℕ} (hM : 0 < M) (hzero : ∀ p : ℕ, p.Prime → ¬ p ∣ M → b p = 0) :
    Summable (fun n : ℕ => |b n| / (n : ℝ)) := by
  apply summable_abs_div_of_finite_prime_support hb hB hbound M.primeFactors
  intro p hp hpM
  apply hzero p hp
  intro hdvd
  exact hpM (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.ne_of_gt hM⟩)

/-! ## Signed local factors and strict positivity -/

/-- Removing the exponent-zero term changes a local factor by at most its
absolute tail. The hypothesis is local absolute summability, not an Euler product. -/
theorem abs_localFactor_sub_one_le {b : ArithmeticFunction ℝ} (hb1 : b 1 = 1)
    (p : ℕ) (hs : Summable (fun k : ℕ => |b (p ^ k)| / (p : ℝ) ^ k)) :
    |localFactor b p - 1| ≤ primeTail b p := by
  have hn : Summable (fun k : ℕ => ‖b (p ^ k) / (p : ℝ) ^ k‖) := by
    simpa only [norm_div_nat_pow] using hs
  have heq : localFactor b p - 1 =
      ∑' k : ℕ, b (p ^ (k + 1)) / (p : ℝ) ^ (k + 1) := by
    rw [localFactor, hn.of_norm.tsum_eq_zero_add]
    simp [hb1]
  rw [heq]
  simpa only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, primeTail] using
    norm_tsum_le_tsum_norm
      (f := fun k : ℕ => b (p ^ (k + 1)) / (p : ℝ) ^ (k + 1))
      ((summable_nat_add_iff 1).mpr hn)

/-- In particular, the local factors have summable absolute deviations from one. -/
theorem summable_abs_localFactor_sub_one {b : ArithmeticFunction ℝ}
    (hb : b.IsMultiplicative) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    (S : Finset ℕ) (hzero : ∀ p : ℕ, p.Prime → p ∉ S → b p = 0) :
    Summable (fun p : Nat.Primes => |localFactor b p - 1|) := by
  apply (summable_primeTail hB hbound S hzero).of_nonneg_of_le (fun _ => abs_nonneg _)
  intro p
  exact abs_localFactor_sub_one_le hb.map_one p
    (local_abs_summable_of_bound p.property (hbound p p.property))

/-- The ordinary Euler-product identity is used only after absolute convergence
of the global weighted series has been established. -/
theorem hasProd_localFactor {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative)
    (hs : Summable (fun n : ℕ => |b n| / (n : ℝ))) :
    HasProd (fun p : Nat.Primes => localFactor b p) (∑' n : ℕ, b n / (n : ℝ)) := by
  have hw : Summable (fun n : ℕ => ‖weighted b n‖) := by
    simpa only [weighted_apply, norm_div, Real.norm_eq_abs, Nat.abs_cast] using hs
  simpa only [weighted_apply, Nat.cast_pow, localFactor] using
    (weighted_isMultiplicative hb).eulerProduct_hasProd hw

/-- A useful general positivity interface: a convergent Euler product with
summable absolute local tails and positive factors is an exponential of a real
sum of logarithms, hence cannot vanish. -/
theorem tsum_div_eq_exp_tsum_log {b : ArithmeticFunction ℝ} (hb : b.IsMultiplicative)
    (hs : Summable (fun n : ℕ => |b n| / (n : ℝ)))
    (ht : Summable (fun p : Nat.Primes => primeTail b p))
    (hpos : ∀ p : ℕ, p.Prime → 0 < localFactor b p) :
    (∑' n : ℕ, b n / (n : ℝ)) =
      Real.exp (∑' p : Nat.Primes, Real.log (localFactor b p)) := by
  have hdiff : Summable (fun p : Nat.Primes => localFactor b p - 1) := by
    apply ht.of_norm_bounded
    intro p
    rw [Real.norm_eq_abs]
    apply abs_localFactor_sub_one_le hb.map_one
    simpa only [Function.comp_def, Nat.cast_pow] using
      hs.comp_injective (Nat.pow_right_injective p.property.one_lt)
  have hlog : Summable (fun p : Nat.Primes => Real.log (localFactor b p)) := by
    simpa only [← add_sub_assoc, add_sub_cancel_left] using
      Real.summable_log_one_add_of_summable hdiff
  exact (hasProd_localFactor hb hs).unique
    (Real.hasProd_of_hasSum_log (fun p : Nat.Primes => hpos p p.property) hlog.hasSum)

/-- **Strict positivity criterion**, with no assumed global convergence. -/
theorem tsum_div_pos_of_finite_prime_support {b : ArithmeticFunction ℝ}
    (hb : b.IsMultiplicative) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    (S : Finset ℕ) (hzero : ∀ p : ℕ, p.Prime → p ∉ S → b p = 0)
    (hpos : ∀ p : ℕ, p.Prime → 0 < ∑' k : ℕ, b (p ^ k) / (p : ℝ) ^ k) :
    0 < ∑' n : ℕ, b n / (n : ℝ) := by
  rw [tsum_div_eq_exp_tsum_log hb
    (summable_abs_div_of_finite_prime_support hb hB hbound S hzero)
    (summable_primeTail hB hbound S hzero) hpos]
  exact Real.exp_pos _

/-- The positivity conclusion with a positive exceptional modulus. -/
theorem tsum_div_pos_of_exceptional_modulus {b : ArithmeticFunction ℝ}
    (hb : b.IsMultiplicative) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    {M : ℕ} (hM : 0 < M) (hzero : ∀ p : ℕ, p.Prime → ¬ p ∣ M → b p = 0)
    (hpos : ∀ p : ℕ, p.Prime → 0 < ∑' k : ℕ, b (p ^ k) / (p : ℝ) ^ k) :
    0 < ∑' n : ℕ, b n / (n : ℝ) := by
  apply tsum_div_pos_of_finite_prime_support hb hB hbound M.primeFactors _ hpos
  intro p hp hpM
  apply hzero p hp
  intro hdvd
  exact hpM (Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.ne_of_gt hM⟩)

/-- Both conclusions in exactly the modulus-based input form. -/
theorem summable_abs_div_and_pos_of_exceptional_modulus {b : ArithmeticFunction ℝ}
    (hb : b.IsMultiplicative) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → |b (p ^ k)| ≤ B)
    {M : ℕ} (hM : 0 < M) (hzero : ∀ p : ℕ, p.Prime → ¬ p ∣ M → b p = 0)
    (hpos : ∀ p : ℕ, p.Prime → 0 < ∑' k : ℕ, b (p ^ k) / (p : ℝ) ^ k) :
    Summable (fun n : ℕ => |b n| / (n : ℝ)) ∧
      0 < ∑' n : ℕ, b n / (n : ℝ) :=
  ⟨summable_abs_div_of_exceptional_modulus hb hB hbound hM hzero,
    tsum_div_pos_of_exceptional_modulus hb hB hbound hM hzero hpos⟩

/-! ## Local Dirichlet convolution -/

/-- Dirichlet convolution at a prime power is the ordinary finite Cauchy
convolution of the exponent sequences. -/
theorem convolution_prime_pow (a c : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    (a * c) (p ^ k) = ∑ j ∈ range (k + 1), a (p ^ j) * c (p ^ (k - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => a i * c j),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.pow_div (by have := mem_range.mp hj; omega) hp.pos]

/-- Weighted version, in the precise form needed for a Cauchy product theorem. -/
theorem convolution_prime_pow_div (a c : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    (a * c) (p ^ k) / (p : ℝ) ^ k =
      ∑ j ∈ range (k + 1), (a (p ^ j) / (p : ℝ) ^ j) *
        (c (p ^ (k - j)) / (p : ℝ) ^ (k - j)) := by
  rw [convolution_prime_pow a c hp, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le (by have := mem_range.mp hj; omega)]

/-- Local absolute convergence is preserved by Dirichlet convolution. -/
theorem local_abs_summable_convolution (a c : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime)
    (ha : Summable (fun k : ℕ => |a (p ^ k)| / (p : ℝ) ^ k))
    (hc : Summable (fun k : ℕ => |c (p ^ k)| / (p : ℝ) ^ k)) :
    Summable (fun k : ℕ => |(a * c) (p ^ k)| / (p : ℝ) ^ k) := by
  have han : Summable (fun k : ℕ => ‖a (p ^ k) / (p : ℝ) ^ k‖) := by
    simpa only [norm_div_nat_pow] using ha
  have hcn : Summable (fun k : ℕ => ‖c (p ^ k) / (p : ℝ) ^ k‖) := by
    simpa only [norm_div_nat_pow] using hc
  simpa only [← convolution_prime_pow_div a c hp, norm_div_nat_pow] using
    summable_norm_sum_mul_range_of_summable_norm han hcn

/-- **The local series convolution formula.** Its only analytic hypotheses
are absolute convergence of the two local weighted series. -/
theorem localFactor_convolution (a c : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (ha : Summable (fun k : ℕ => |a (p ^ k)| / (p : ℝ) ^ k))
    (hc : Summable (fun k : ℕ => |c (p ^ k)| / (p : ℝ) ^ k)) :
    (∑' k : ℕ, (a * c) (p ^ k) / (p : ℝ) ^ k) =
      (∑' k : ℕ, a (p ^ k) / (p : ℝ) ^ k) *
        (∑' k : ℕ, c (p ^ k) / (p : ℝ) ^ k) := by
  have han : Summable (fun k : ℕ => ‖a (p ^ k) / (p : ℝ) ^ k‖) := by
    simpa only [norm_div_nat_pow] using ha
  have hcn : Summable (fun k : ℕ => ‖c (p ^ k) / (p : ℝ) ^ k‖) := by
    simpa only [norm_div_nat_pow] using hc
  simpa only [← convolution_prime_pow_div a c hp] using
    (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm han hcn).symm

/-- A nonnegative local series with a positive constant coefficient has a
strictly positive value. This applies directly to root-count coefficients. -/
theorem localFactor_pos_of_nonneg {b : ℕ → ℝ} (hb1 : 0 < b 1) (p : ℕ)
    (hnonneg : ∀ k : ℕ, 0 ≤ b (p ^ k))
    (hs : Summable (fun k : ℕ => |b (p ^ k)| / (p : ℝ) ^ k)) :
    0 < localFactor b p := by
  have hn : Summable (fun k : ℕ => b (p ^ k) / (p : ℝ) ^ k) := by
    apply Summable.of_norm
    simpa only [norm_div_nat_pow] using hs
  exact hn.tsum_pos (fun k => div_nonneg (hnonneg k) (by positivity)) 0
    (by simpa only [pow_zero, div_one] using hb1)

/-- Positive local factors multiply to a positive convolution factor. -/
theorem localFactor_convolution_pos (a c : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime)
    (ha : Summable (fun k : ℕ => |a (p ^ k)| / (p : ℝ) ^ k))
    (hc : Summable (fun k : ℕ => |c (p ^ k)| / (p : ℝ) ^ k))
    (hapos : 0 < localFactor a p) (hcpos : 0 < localFactor c p) :
    0 < localFactor (a * c : ArithmeticFunction ℝ) p := by
  change 0 < ∑' k : ℕ, (a * c) (p ^ k) / (p : ℝ) ^ k
  rw [localFactor_convolution a c hp ha hc]
  exact mul_pos hapos hcpos

/-- A bounded local polynomial convolved with a bounded local series has a
bound independent of the exponent. The zero-th terms are included in both
coefficient bounds. -/
theorem abs_convolution_prime_pow_le (a c : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (d : ℕ) {D C : ℝ}
    (hzero : ∀ j : ℕ, d < j → a (p ^ j) = 0)
    (ha : ∀ j : ℕ, |a (p ^ j)| ≤ D) (hc : ∀ j : ℕ, |c (p ^ j)| ≤ C)
    (k : ℕ) :
    |(a * c) (p ^ k)| ≤ ((d : ℝ) + 1) * D * C := by
  classical
  have hD : 0 ≤ D := (abs_nonneg _).trans (ha 0)
  rw [convolution_prime_pow a c hp]
  calc
    |∑ j ∈ range (k + 1), a (p ^ j) * c (p ^ (k - j))|
        ≤ ∑ j ∈ range (k + 1), |a (p ^ j)| * |c (p ^ (k - j))| := by
      simpa only [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun j => a (p ^ j) * c (p ^ (k - j))) (range (k + 1))
    _ = ∑ j ∈ (range (k + 1)).filter (· ≤ d), |a (p ^ j)| * |c (p ^ (k - j))| := by
      symm
      apply Finset.sum_filter_of_ne
      intro j _ hj
      by_contra hnot
      exact hj (by rw [hzero j (Nat.lt_of_not_ge hnot), abs_zero, zero_mul])
    _ ≤ ∑ j ∈ range (d + 1), |a (p ^ j)| * |c (p ^ (k - j))| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
      · intro j _ _
        positivity
    _ ≤ ∑ _j ∈ range (d + 1), D * C := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul (ha j) (hc (k - j)) (abs_nonneg _) hD
    _ = ((d : ℝ) + 1) * D * C := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

end Root975EulerCriterion
