import Submission.Erdos975QuadraticConstant
import Submission.Erdos975Periodic
import Submission.Erdos975Hyperbola

/-!
# Divisor pairing for `n² + 1`

The positive root mean and its harmonic consequence control the number of
small divisors.  Since `n² < n²+1 < (n+1)²` for positive `n`, divisor
complementation yields the full divisor-count asymptotic.  This module does
not import `Submission.Spec`.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.sigma

namespace Erdos975QuadraticDivisor

open Erdos975SourceAudit Erdos975QuadraticArithmetic Erdos975Periodic
open Erdos975CutoffSmoothing Erdos975Hyperbola

/-- The root predicate, stated on natural representatives. -/
def rootPredicate (d n : ℕ) : Prop := (n : ZMod d) ^ 2 + 1 = 0

instance (d : ℕ) : DecidablePred (rootPredicate d) := by
  unfold rootPredicate
  infer_instance

lemma rootPredicate_iff_dvd (d n : ℕ) : rootPredicate d n ↔ d ∣ n ^ 2 + 1 := by
  unfold rootPredicate
  have hcast : (((n ^ 2 + 1 : ℕ) : ZMod d)) = (n : ZMod d) ^ 2 + 1 := by
    push_cast
    rfl
  rw [← hcast]
  exact ZMod.natCast_eq_zero_iff _ _

lemma rootPredicate_periodic (d : ℕ) : Function.Periodic (rootPredicate d) d := by
  intro n
  simp [rootPredicate, Nat.cast_add]

/-- One positive period contains exactly `ρ(d)` roots. -/
theorem root_period_card (d : ℕ) (hd : 0 < d) :
    (((Ioc 0 d).filter (rootPredicate d)).card : ℝ) =
      polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) d := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  have hp : Function.Periodic (rootPredicate d) d := rootPredicate_periodic d
  have hcard : ((Ioc 0 d).filter (rootPredicate d)).card =
      ((range d).filter (rootPredicate d)).card := by
    have hset : Ioc 0 d = Ico 1 (1 + d) := by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hset, Nat.filter_Ico_card_eq_of_periodic 1 d (rootPredicate d) hp,
      Nat.count_eq_card_filter_range]
  have hequiv : ((range d).filter (rootPredicate d)).card =
      (Finset.univ.filter (fun r : ZMod d ↦ r ^ 2 + 1 = 0)).card := by
    apply Finset.card_bij (fun (n : ℕ) _ ↦ (n : ZMod d))
    · intro n hn
      simpa only [mem_filter, mem_univ, true_and, rootPredicate] using (mem_filter.mp hn).2
    · intro a ha b hb hab
      have ha' : a < d := mem_range.mp (mem_filter.mp ha).1
      have hb' : b < d := mem_range.mp (mem_filter.mp hb).1
      have h := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using h
    · intro r hr
      refine ⟨r.val, ?_, ?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (ZMod.val_lt r), ?_⟩
        have hr' := (mem_filter.mp hr).2
        simpa [rootPredicate, ZMod.natCast_zmod_val] using hr'
      · exact ZMod.natCast_zmod_val r
  rw [hcard, hequiv]
  simp only [polynomialRootCoeff, ArithmeticFunction.coe_mk, if_neg hd.ne']
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  congr 1
  ext r
  simp [Polynomial.IsRoot]


/-- The positive quadratic value and its divisors not exceeding the input. -/
def value (n : ℕ) : ℕ := n ^ 2 + 1

def diagonalSmall (n : ℕ) : ℕ := small (value n) n

noncomputable def diagonalSum (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (diagonalSmall n : ℝ)

/-- Positive inputs in `[d,N]` for which `d` is a quadratic divisor. -/
noncomputable def rootIntervalCount (d N : ℕ) : ℝ :=
  ∑ n ∈ Ioc (d - 1) N, if rootPredicate d n then 1 else 0

/-- On positive arguments `n² + 1` lies strictly between consecutive squares. -/
lemma sqrt_value (n : ℕ) (hn : 0 < n) : Nat.sqrt (value n) = n := by
  exact Nat.sqrt_add_eq' n (by omega)

lemma value_squareDivisors_zero (n : ℕ) (hn : 0 < n) :
    squareDivisors (value n) = 0 := by
  rw [squareDivisors_eq_indicator, sqrt_value n hn]
  have hneq : n * n ≠ value n := by simp [value, Nat.pow_two]
  simp [hneq]

/-- Every divisor of `n²+1` is paired with a unique complementary divisor,
with no square-root diagonal for `n > 0`. -/
theorem divisor_value_card (n : ℕ) (hn : 0 < n) :
    (value n).divisors.card = 2 * diagonalSmall n := by
  have h := divisor_hyperbola (value n)
  rw [value_squareDivisors_zero n hn, add_zero, sqrt_value n hn] at h
  exact h

/-- The small divisors are the moduli `d ≤ n` for which `n` is a root. -/
lemma diagonalSmall_as_root_sum (n : ℕ) :
    (diagonalSmall n : ℝ) =
      ∑ d ∈ Ioc 0 n, if rootPredicate d n then 1 else 0 := by
  have hv : 0 < value n := by simp [value]
  have hs : (value n).divisors.filter (fun d ↦ d ≤ n) =
      (Ioc 0 n).filter (fun d ↦ rootPredicate d n) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc, rootPredicate_iff_dvd]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdn⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hv, hdn⟩, hdvd⟩
    · rintro ⟨⟨_, hdn⟩, hdvd⟩
      exact ⟨⟨hdvd, hv.ne'⟩, hdn⟩
  rw [diagonalSmall, small, hs, ← Finset.sum_filter]
  simp

/-- Switching the divisor and input sums turns the moving small-divisor
cutoff into a sum of root counts over `[d,N]`. -/
theorem diagonalSum_eq_rootIntervals (N : ℕ) :
    diagonalSum N = ∑ d ∈ Ioc 0 N, rootIntervalCount d N := by
  unfold diagonalSum
  simp_rw [diagonalSmall_as_root_sum]
  calc
    (∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 n,
        if rootPredicate d n then (1 : ℝ) else 0) =
      ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N,
        if d ≤ n then if rootPredicate d n then (1 : ℝ) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      conv_rhs => rw [← Finset.sum_filter]
      have hs : (Ioc 0 N).filter (fun d ↦ d ≤ n) = Ioc 0 n := by
        ext d
        simp only [mem_filter, mem_Ioc]
        have hnN := (mem_Ioc.mp hn).2
        omega
      rw [hs]
    _ = ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
        if d ≤ n then if rootPredicate d n then (1 : ℝ) else 0 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ d ∈ Ioc 0 N, rootIntervalCount d N := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter]
      have hs : (Ioc 0 N).filter (fun n ↦ d ≤ n) = Ioc (d - 1) N := by
        ext n
        simp only [mem_filter, mem_Ioc]
        have hd0 := (mem_Ioc.mp hd).1
        omega
      rw [hs]
      rfl


/-- The root coefficient, abbreviated for the asymptotic estimates. -/
noncomputable def rho (d : ℕ) : ℝ := polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) d

lemma rho_nonneg (d : ℕ) : 0 ≤ rho d := by
  simp only [rho, polynomialRootCoeff, ArithmeticFunction.coe_mk]
  split_ifs <;> positivity

lemma rootCount_one_period (d : ℕ) (hd : 0 < d) :
    Erdos975Periodic.count (rootPredicate d) d = rho d := by
  unfold Erdos975Periodic.count
  rw [sum_indicator, root_period_card d hd]
  rfl

lemma rootIntervalCount_eq_sub (d N : ℕ) (hd : 0 < d) (hdN : d ≤ N) :
    rootIntervalCount d N = Erdos975Periodic.count (rootPredicate d) N - Erdos975Periodic.count (rootPredicate d) (d - 1) := by
  have h := Finset.sum_Ioc_consecutive
    (fun n : ℕ ↦ if rootPredicate d n then (1 : ℝ) else 0)
    (show 0 ≤ d - 1 by omega) (show d - 1 ≤ N by omega)
  dsimp only [rootIntervalCount, Erdos975Periodic.count]
  linarith

/-- Uniform periodic counting, with an additional period for the diagonal
restriction `d ≤ n`. -/
theorem rootIntervalCount_bounds (d N : ℕ) (hd : 0 < d) (hdN : d ≤ N) :
    rho d * ((N : ℝ) / d - 2) ≤ rootIntervalCount d N ∧
      rootIntervalCount d N ≤ rho d * ((N : ℝ) / d + 1) := by
  have hb := count_error_bounds (rootPredicate d) d N hd (rootPredicate_periodic d)
  rw [root_period_card d hd] at hb
  change rho d * ((N : ℝ) / d - 1) ≤ Erdos975Periodic.count (rootPredicate d) N ∧
    Erdos975Periodic.count (rootPredicate d) N ≤ rho d * ((N : ℝ) / d + 1) at hb
  have hearly0 : 0 ≤ Erdos975Periodic.count (rootPredicate d) (d - 1) := by
    unfold Erdos975Periodic.count
    positivity
  have hearly : Erdos975Periodic.count (rootPredicate d) (d - 1) ≤ rho d := by
    calc
      _ ≤ Erdos975Periodic.count (rootPredicate d) d := count_mono (rootPredicate d) (by omega)
      _ = rho d := rootCount_one_period d hd
  rw [rootIntervalCount_eq_sub d N hd hdN]
  constructor <;> nlinarith


/-- Ordinary and harmonic summatory functions of the root coefficient. -/
noncomputable def rhoSum (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, rho d
noncomputable def rhoHarmonic (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, rho d / (d : ℝ)

lemma Ioc_zero_eq_Icc_one (N : ℕ) : Ioc 0 N = Icc 1 N := by
  ext n
  simp only [mem_Ioc, mem_Icc]
  omega

lemma rhoSum_mean :
    Tendsto (fun N : ℕ ↦ rhoSum N / (N : ℝ)) atTop (𝓝 quadraticRootMean) := by
  simpa only [rhoSum, rho, Ioc_zero_eq_Icc_one] using quadraticRoot_mean

lemma rhoHarmonic_mean :
    Tendsto (fun N : ℕ ↦ rhoHarmonic N / Real.log (N : ℝ))
      atTop (𝓝 quadraticRootMean) := by
  simpa only [rhoHarmonic, rho, Ioc_zero_eq_Icc_one] using quadraticRoot_harmonic

/-- The error in the diagonal small-divisor sum is at most a bounded
multiple of the ordinary root summatory function. -/
theorem diagonalSum_bounds (N : ℕ) :
    (N : ℝ) * rhoHarmonic N - 2 * rhoSum N ≤ diagonalSum N ∧
      diagonalSum N ≤ (N : ℝ) * rhoHarmonic N + rhoSum N := by
  rw [diagonalSum_eq_rootIntervals]
  have hlo : (∑ d ∈ Ioc 0 N, rho d * ((N : ℝ) / d - 2)) ≤
      ∑ d ∈ Ioc 0 N, rootIntervalCount d N := by
    apply Finset.sum_le_sum
    intro d hd
    exact (rootIntervalCount_bounds d N (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2).1
  have hhi : (∑ d ∈ Ioc 0 N, rootIntervalCount d N) ≤
      ∑ d ∈ Ioc 0 N, rho d * ((N : ℝ) / d + 1) := by
    apply Finset.sum_le_sum
    intro d hd
    exact (rootIntervalCount_bounds d N (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2).2
  have hlo' : (∑ d ∈ Ioc 0 N, rho d * ((N : ℝ) / d - 2)) =
      (N : ℝ) * rhoHarmonic N - 2 * rhoSum N := by
    simp only [rhoHarmonic, rhoSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hhi' : (∑ d ∈ Ioc 0 N, rho d * ((N : ℝ) / d + 1)) =
      (N : ℝ) * rhoHarmonic N + rhoSum N := by
    simp only [rhoHarmonic, rhoSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [hlo'] at hlo
  rw [hhi'] at hhi
  exact ⟨hlo, hhi⟩

/-- The diagonal small-divisor count has the root harmonic constant. -/
theorem diagonalSum_mean :
    Tendsto (fun N : ℕ ↦ diagonalSum N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 quadraticRootMean) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := rhoSum_mean.div_atTop hlog
  have hl := rhoHarmonic_mean.sub (he.const_mul 2)
  have hu := rhoHarmonic_mean.add he
  have hl' : Tendsto (fun N : ℕ ↦ rhoHarmonic N / Real.log (N : ℝ) -
      2 * ((rhoSum N / (N : ℝ)) / Real.log (N : ℝ))) atTop (𝓝 quadraticRootMean) := by
    simpa using hl
  have hu' : Tendsto (fun N : ℕ ↦ rhoHarmonic N / Real.log (N : ℝ) +
      (rhoSum N / (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 quadraticRootMean) := by
    simpa using hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu'
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv := div_le_div_of_nonneg_right (diagonalSum_bounds N).1 (mul_nonneg hNr.le hlogpos.le)
    have heq : ((N : ℝ) * rhoHarmonic N - 2 * rhoSum N) /
        ((N : ℝ) * Real.log (N : ℝ)) =
        rhoHarmonic N / Real.log (N : ℝ) -
          2 * ((rhoSum N / (N : ℝ)) / Real.log (N : ℝ)) := by
      field_simp
    rwa [heq] at hdiv
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdiv := div_le_div_of_nonneg_right (diagonalSum_bounds N).2 (mul_nonneg hNr.le hlogpos.le)
    have heq : ((N : ℝ) * rhoHarmonic N + rhoSum N) /
        ((N : ℝ) * Real.log (N : ℝ)) =
        rhoHarmonic N / Real.log (N : ℝ) +
          (rhoSum N / (N : ℝ)) / Real.log (N : ℝ) := by
      field_simp
    rwa [heq] at hdiv


/-- The complete divisor sum, including the zero input. -/
noncomputable def divisorSum (N : ℕ) : ℝ :=
  ∑ n ∈ Iic N, ((value n).divisors.card : ℝ)

/-- Pairing is exact for all positive inputs; the zero input contributes one. -/
theorem divisorSum_eq (N : ℕ) : divisorSum N = 1 + 2 * diagonalSum N := by
  have hs : Iic N = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_Iic, mem_insert, mem_Ioc]
    omega
  unfold divisorSum
  rw [hs, Finset.sum_insert (by simp)]
  have hzero : ((value 0).divisors.card : ℝ) = 1 := by norm_num [value]
  rw [hzero, diagonalSum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have h := divisor_value_card n (mem_Ioc.mp hn).1
  exact_mod_cast h

/-- Exact ordinary divisor-count asymptotic in terms of the root mean. -/
theorem divisorSum_mean :
    Tendsto (fun N : ℕ ↦ divisorSum N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 (2 * quadraticRootMean)) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun N : ℕ ↦ ((1 : ℝ) / (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 0) := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_atTop hlog
  have h := h0.add (diagonalSum_mean.const_mul 2)
  have h' : Tendsto (fun N : ℕ ↦ ((1 : ℝ) / (N : ℝ)) / Real.log (N : ℝ) +
      2 * (diagonalSum N / ((N : ℝ) * Real.log (N : ℝ))))
      atTop (𝓝 (2 * quadraticRootMean)) := by simpa using h
  apply h'.congr
  intro N
  rw [divisorSum_eq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The quadratic divisor-sum constant is `3/π`. -/
theorem divisorSum_mean_exact :
    Tendsto (fun N : ℕ ↦ divisorSum N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 (3 / Real.pi)) := by
  have h := divisorSum_mean
  rw [quadraticRootMean_eq] at h
  have heq : (2 : ℝ) * (3 / (2 * Real.pi)) = 3 / Real.pi := by
    field_simp [Real.pi_ne_zero]
  rwa [heq] at h

#print axioms root_period_card
#print axioms divisorSum_mean_exact
#print axioms diagonalSum_mean
#print axioms rootIntervalCount_bounds
#print axioms divisor_value_card
#print axioms diagonalSum_eq_rootIntervals
end Erdos975QuadraticDivisor
