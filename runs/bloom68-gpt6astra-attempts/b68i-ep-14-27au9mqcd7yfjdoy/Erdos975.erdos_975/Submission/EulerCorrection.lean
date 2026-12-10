import Submission.IdealRootMean
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Absolutely convergent Euler corrections

This file supplies a converse to the usual absolutely convergent Euler-product
formula, and positivity criteria for real multiplicative corrections.
-/

noncomputable section

open Filter Finset ArithmeticFunction
open scoped Topology

namespace Erdos975.EulerCorrection

/-- The local series at the edge `s = 1`. -/
def localSeries (g : ArithmeticFunction ℝ) (p : ℕ) : ℝ :=
  ∑' k : ℕ, g (p ^ k) / (p : ℝ) ^ k

/-- The weighted arithmetic function used in the Euler product. -/
def weightOne (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => g n / (n : ℝ), by simp⟩

@[simp] theorem weightOne_apply (g : ArithmeticFunction ℝ) (n : ℕ) :
    weightOne g n = g n / (n : ℝ) := rfl

theorem weightOne_isMultiplicative {g : ArithmeticFunction ℝ}
    (hg : g.IsMultiplicative) : (weightOne g).IsMultiplicative := by
  refine ⟨by simp [hg.map_one], fun {m n} hmn => ?_⟩
  simp only [weightOne_apply, hg.map_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm]

/-- Pointwise absolute value, not Dirichlet-ring absolute value. -/
def absolute (g : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |g n|, by simp⟩

@[simp] theorem absolute_apply (g : ArithmeticFunction ℝ) (n : ℕ) :
    absolute g n = |g n| := rfl

theorem absolute_isMultiplicative {g : ArithmeticFunction ℝ}
    (hg : g.IsMultiplicative) : (absolute g).IsMultiplicative := by
  refine ⟨by simp [hg.map_one], fun {m n} hmn => ?_⟩
  simp only [absolute_apply, hg.map_mul_of_coprime hmn, abs_mul]

/-- A converse Euler criterion: local summability and a summable family of local
nonconstant terms imply global summability for a nonnegative multiplicative function. -/
theorem summable_of_local_nonneg (a : ArithmeticFunction ℝ)
    (ha : a.IsMultiplicative) (ha0 : ∀ n, 0 ≤ a n)
    (hloc : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ => a (p ^ k)))
    (htail : Summable (fun p : Nat.Primes => ∑' k : ℕ, a (p ^ (k + 1)))) :
    Summable a := by
  classical
  let tail : Nat.Primes → ℝ := fun p => ∑' k : ℕ, a (p ^ (k + 1))
  have htail0 (p : Nat.Primes) : 0 ≤ tail p := tsum_nonneg fun _ => ha0 _
  apply summable_of_sum_le ha0 (c := Real.exp (∑' p : Nat.Primes, tail p))
  intro s
  let t := s.biUnion Nat.primeFactors
  have hst (n : ℕ) (hn : n ∈ s.erase 0) : n ∈ Nat.factoredNumbers t := by
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (mem_erase.mp hn).1
    exact fun p hp => mem_biUnion.mpr ⟨n, (mem_erase.mp hn).2, hp⟩
  let u : Finset (Nat.factoredNumbers t) := (s.erase 0).attach.image
    (fun n => (⟨n.1, hst n.1 n.2⟩ : Nat.factoredNumbers t))
  have hu : (∑ n ∈ s, a n) = ∑ n ∈ u, a n := by
    dsimp [u]
    rw [sum_image]
    · rw [sum_attach]
      exact (sum_erase _ a.map_zero).symm
    · intro x hx y hy h
      apply Subtype.ext
      exact congrArg (fun z : Nat.factoredNumbers t => z.1) h
  have hlocal := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    ha.1 ha.2 (fun {p} hp => (hloc p hp).norm) t
  have hn : Summable (fun n : Nat.factoredNumbers t => a n) := hlocal.1.of_norm
  have hsum := hn.sum_le_tsum u (fun n _ => ha0 n)
  rw [hlocal.2.tsum_eq] at hsum
  rw [hu]
  apply hsum.trans
  let v : Finset Nat.Primes := (t.filter Nat.Prime).attach.image
    (fun p => (⟨p.1, (mem_filter.mp p.2).2⟩ : Nat.Primes))
  have hv : (∏ p ∈ t with p.Prime, ∑' k : ℕ, a (p ^ k)) =
      ∏ p ∈ v, (1 + tail p) := by
    change _ = ∏ p ∈ (t.filter Nat.Prime).attach.image
      (fun p => (⟨p.1, (mem_filter.mp p.2).2⟩ : Nat.Primes)), (1 + tail p)
    rw [prod_image]
    · rw [← prod_attach (t.filter Nat.Prime) (fun p => ∑' k : ℕ, a (p ^ k))]
      apply prod_congr rfl
      intro p hp
      rw [(hloc p.1 (mem_filter.mp p.2).2).tsum_eq_zero_add]
      simp only [pow_zero, ha.map_one, tail]
    · intro x hx y hy h
      apply Subtype.ext
      exact congrArg (fun z : Nat.Primes => z.1) h
  rw [hv]
  exact (Real.prod_one_add_le_exp_sum v htail0).trans
    (Real.exp_le_exp.mpr (htail.sum_le_tsum v (fun p _ => htail0 p)))

/-- Uniformly bounded coefficients give an absolutely convergent local series. -/
theorem summable_abs_div_prime_pow_of_bounded (u : ℕ → ℝ) {p : ℕ} (hp : p.Prime)
    {C : ℝ} (hC : ∀ k, |u k| ≤ C) :
    Summable (fun k : ℕ => |u k| / (p : ℝ) ^ k) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by positivity
  have hq : ‖(1 / (p : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_lt_one hp0).mpr (by linarith)
  apply ((summable_geometric_of_norm_lt_one hq).mul_left C).of_nonneg_of_le
  · intro k; positivity
  · intro k
    simpa only [one_div_pow, mul_one_div] using
      div_le_div_of_nonneg_right (hC k) (pow_nonneg hp0.le k)

/-- At a prime where the linear coefficient cancels, the whole nonconstant local
absolute sum is bounded by `2 C / p²`. -/
theorem local_tail_le (g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k : ℕ, 2 ≤ k → |g (p ^ k)| ≤ C)
    (hcancel : g p = 0)
    (hs : Summable (fun k : ℕ => |g (p ^ k)| / (p : ℝ) ^ k)) :
    (∑' k : ℕ, |g (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)) ≤ 2 * C / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by positivity
  have hq : (1 / (p : ℝ)) ≤ (1 / 2 : ℝ) := by
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have hbound (k : ℕ) : |g (p ^ (k + 2))| / (p : ℝ) ^ (k + 2) ≤
      (C / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k := by
    calc
      _ ≤ C / (p : ℝ) ^ (k + 2) :=
        div_le_div_of_nonneg_right (hC _ (by omega)) (by positivity)
      _ = (C / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ k := by
        rw [pow_add, one_div_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hq k) (by positivity)
  have hs1 := (summable_nat_add_iff 1).mpr hs
  rw [hs1.tsum_eq_zero_add]
  simp only [zero_add, pow_one, hcancel, abs_zero, zero_div, zero_add]
  have hs2 := (summable_nat_add_iff 2).mpr hs
  have hgeom := (summable_geometric_of_norm_lt_one
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left (C / (p : ℝ) ^ 2)
  calc
    (∑' k : ℕ, |g (p ^ (k + 1 + 1))| / (p : ℝ) ^ (k + 1 + 1))
      = ∑' k : ℕ, |g (p ^ (k + 2))| / (p : ℝ) ^ (k + 2) := by simp [Nat.add_assoc]
    _ ≤ ∑' k : ℕ, (C / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ k :=
      hs2.tsum_le_tsum hbound hgeom
    _ = 2 * C / (p : ℝ) ^ 2 := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- Finitely many exceptional primes cause no problem for absolute convergence.
The hypotheses only concern prime powers; no global bound on the coefficients is used. -/
theorem summable_abs_div_of_primePower_bounds (g : ArithmeticFunction ℝ)
    (hg : g.IsMultiplicative) (bad : Finset ℕ)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ C : ℝ, ∀ k : ℕ, |g (p ^ k)| ≤ C)
    (hcancel : ∀ p : ℕ, p.Prime → p ∉ bad → g p = 0)
    (hgood : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → p ∉ bad →
      ∀ k : ℕ, 2 ≤ k → |g (p ^ k)| ≤ C) :
    Summable (fun n : ℕ => |g n| / (n : ℝ)) := by
  classical
  have hloc (p : ℕ) (hp : p.Prime) :
      Summable (fun k : ℕ => |g (p ^ k)| / (p : ℝ) ^ k) := by
    obtain ⟨C, hC⟩ := hlocal p hp
    exact summable_abs_div_prime_pow_of_bounded (fun k => g (p ^ k)) hp hC
  obtain ⟨C, hC0, hC⟩ := hgood
  let tail : Nat.Primes → ℝ := fun p =>
    ∑' k : ℕ, |g (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)
  have htail : Summable tail := by
    have hs : Summable (fun p : Nat.Primes => 2 * C / (p : ℝ) ^ 2) := by
      simpa only [Function.comp_def, div_eq_mul_inv] using
        ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (2 * C)).comp_injective
          (show Function.Injective (fun p : Nat.Primes => (p : ℕ)) from Subtype.val_injective)
    apply hs.of_norm_bounded_eventually
    have hevent : ∀ᶠ p : Nat.Primes in cofinite, (p : ℕ) ∉ bad := by
      rw [eventually_cofinite]
      simp only [not_not]
      exact bad.finite_toSet.preimage
        (show Set.InjOn (fun p : Nat.Primes => (p : ℕ)) _ from
          Subtype.val_injective.injOn)
    filter_upwards [hevent] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun k => by positivity))]
    exact local_tail_le g p.2 hC0 (hC p p.2 hp) (hcancel p p.2 hp) (hloc p p.2)
  apply summable_of_local_nonneg (weightOne (absolute g))
    (weightOne_isMultiplicative (absolute_isMultiplicative hg)) (fun n => by simp; positivity)
  · intro p hp
    simpa only [weightOne_apply, absolute_apply, Nat.cast_pow] using hloc p hp
  · simpa only [weightOne_apply, absolute_apply, Nat.cast_pow] using htail

/-- A summable multiplicative real function has a positive sum if all of its
Euler factors are positive. Positivity is proved by summable logarithms, not
by taking a limit of positive finite products alone. -/
theorem tsum_pos_of_local_pos (a : ArithmeticFunction ℝ)
    (ha : a.IsMultiplicative) (hs : Summable a)
    (hpos : ∀ p : Nat.Primes, 0 < ∑' k : ℕ, a (p ^ k)) :
    0 < ∑' n : ℕ, a n := by
  let tail : Nat.Primes → ℝ := fun p => ∑' k : ℕ, a (p ^ (k + 1))
  have hinj : Function.Injective
      (fun pk : Nat.Primes × ℕ => (pk.1 : ℕ) ^ (pk.2 + 1)) := by
    exact Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective
  have htail : Summable tail := (hs.comp_injective hinj).prod
  have hlocal (p : Nat.Primes) :
      (∑' k : ℕ, a (p ^ k)) = 1 + tail p := by
    simpa only [Function.comp_def, pow_zero, ha.map_one, tail] using
      (hs.comp_injective (Nat.pow_right_injective p.2.one_lt)).tsum_eq_zero_add
  have hpos' (p : Nat.Primes) : 0 < 1 + tail p := by rw [← hlocal]; exact hpos p
  rw [← ha.eulerProduct_tprod hs.norm]
  simp_rw [hlocal]
  rw [← Real.rexp_tsum_eq_tprod hpos'
    (Real.summable_log_one_add_of_summable htail)]
  exact Real.exp_pos _

/-- The positive value at one of an absolutely convergent Dirichlet correction. -/
theorem correction_sum_pos (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative)
    (hs : Summable (fun n : ℕ => |g n| / (n : ℝ)))
    (hpos : ∀ p : ℕ, p.Prime → 0 < localSeries g p) :
    0 < ∑' n : ℕ, g n / (n : ℝ) := by
  apply tsum_pos_of_local_pos (weightOne g) (weightOne_isMultiplicative hg)
  · apply Summable.of_norm
    simpa only [weightOne_apply, Real.norm_eq_abs, abs_div, Nat.abs_cast] using hs
  · intro p
    simpa only [weightOne_apply, Nat.cast_pow, localSeries] using hpos p p.2

/-- Dirichlet convolution on a prime-power sequence is ordinary Cauchy convolution. -/
theorem mul_apply_prime_pow (a b : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) :
    (a * b) (p ^ k) = ∑ i ∈ range (k + 1), a (p ^ i) * b (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => a x * b y), Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by have := mem_range.mp hi; omega) hp.pos]

/-- Multiplicative extension of prescribed prime-power values. -/
def multiplicativeLift (u : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (fun p k => u (p ^ k)), by simp⟩

theorem multiplicativeLift_isMultiplicative (u : ℕ → ℝ) :
    (multiplicativeLift u).IsMultiplicative := by
  classical
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [multiplicativeLift], fun {m n} hm hn hmn => ?_⟩
  simp only [multiplicativeLift, coe_mk, hm, hn, mul_ne_zero hm hn, if_false,
    Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors _

theorem multiplicativeLift_prime_pow (u : ℕ → ℝ) (hu : u 1 = 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : multiplicativeLift u (p ^ k) = u (p ^ k) := by
  classical
  simp only [multiplicativeLift, coe_mk, pow_ne_zero _ hp.ne_zero, if_false,
    hp.factorization_pow]
  exact Finsupp.prod_single_index (by simpa only [pow_zero] using hu)

/-- The Dirichlet inverse of a normalized multiplicative function is multiplicative. -/
theorem inverse_isMultiplicative (a b : ArithmeticFunction ℝ)
    (ha : a.IsMultiplicative) (hab : a * b = 1) : b.IsMultiplicative := by
  have hb1 : b 1 = 1 := by
    have h := congrArg (fun u : ArithmeticFunction ℝ => u 1) hab
    simpa only [ArithmeticFunction.mul_apply_one, ha.map_one, one_mul,
      ArithmeticFunction.one_one] using h
  have hlift : a * multiplicativeLift b = 1 := by
    apply ((ha.mul (multiplicativeLift_isMultiplicative b)).eq_iff_eq_on_prime_powers _ _
      ArithmeticFunction.isMultiplicative_one).mpr
    intro p k hp
    rw [mul_apply_prime_pow _ _ hp]
    simp_rw [multiplicativeLift_prime_pow b hb1 hp]
    rw [← mul_apply_prime_pow _ _ hp, hab]
  have heq : multiplicativeLift b = b := by
    calc
      multiplicativeLift b = (b * a) * multiplicativeLift b := by rw [mul_comm b a, hab, one_mul]
      _ = b * (a * multiplicativeLift b) := mul_assoc _ _ _
      _ = b := by rw [hlift, mul_one]
  rw [← heq]
  exact multiplicativeLift_isMultiplicative b

/-- Weighting by `1/n` respects Dirichlet convolution. -/
theorem weightOne_mul (a b : ArithmeticFunction ℝ) :
    weightOne (a * b) = weightOne a * weightOne b := by
  ext n
  rw [weightOne_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, sum_div]
  apply sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisorsAntidiagonal.mp hd).1
  simp only [weightOne_apply]
  rw [← hdn, Nat.cast_mul, div_mul_div_comm]

set_option maxHeartbeats 1000000 in
/-- Multiplication of absolutely convergent local series. -/
theorem localSeries_mul (a b : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (ha : Summable (fun k : ℕ => |a (p ^ k)| / (p : ℝ) ^ k))
    (hb : Summable (fun k : ℕ => |b (p ^ k)| / (p : ℝ) ^ k)) :
    localSeries (a * b) p = localSeries a p * localSeries b p := by
  have ha' : Summable (fun k : ℕ => ‖weightOne a (p ^ k)‖) := by
    simpa only [weightOne_apply, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, Nat.cast_pow] using ha
  have hb' : Summable (fun k : ℕ => ‖weightOne b (p ^ k)‖) := by
    simpa only [weightOne_apply, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, Nat.cast_pow] using hb
  have h := ha'.of_norm.tsum_mul_tsum_eq_tsum_sum_range hb'.of_norm
    (summable_mul_of_summable_norm ha' hb')
  simp_rw [← mul_apply_prime_pow (weightOne a) (weightOne b) hp, ← weightOne_mul,
    weightOne_apply, Nat.cast_pow] at h
  exact h.symm

/-- Convolution with a uniformly bounded, locally finitely supported sequence is
uniformly bounded at a fixed prime. -/
theorem convolution_prime_pow_bound (a b : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (D : ℕ) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ k : ℕ, |a (p ^ k)| ≤ A) (hB : ∀ k : ℕ, |b (p ^ k)| ≤ B)
    (hBsupport : ∀ k : ℕ, D < k → b (p ^ k) = 0) (k : ℕ) :
    |(a * b) (p ^ k)| ≤ (D + 1 : ℕ) * (A * B) := by
  classical
  rw [mul_comm a b, mul_apply_prime_pow _ _ hp]
  let s := (range (k + 1)).filter (fun i => i ≤ D)
  have hs : (∑ i ∈ range (k + 1), b (p ^ i) * a (p ^ (k - i))) =
      ∑ i ∈ s, b (p ^ i) * a (p ^ (k - i)) := by
    symm
    apply sum_subset (filter_subset _ _) (fun i hi hnot => ?_)
    have hiD : D < i := by simpa only [s, mem_filter, hi, true_and, not_le] using hnot
    rw [hBsupport i hiD, zero_mul]
  rw [hs]
  calc
    _ ≤ ∑ i ∈ s, |b (p ^ i) * a (p ^ (k - i))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, A * B := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hA _) (hB _) (abs_nonneg _) hA0
    _ ≤ ∑ i ∈ range (D + 1), A * B := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have hiD := (mem_filter.mp hi).2
        exact mem_range.mpr (by omega)
      · intro i hi hnot
        exact mul_nonneg hA0 hB0
    _ = _ := by simp

end Erdos975.EulerCorrection
