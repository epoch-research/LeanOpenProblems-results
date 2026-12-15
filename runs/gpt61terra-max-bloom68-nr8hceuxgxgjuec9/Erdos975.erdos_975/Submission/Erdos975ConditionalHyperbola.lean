import Submission.Erdos975ConditionalHarmonic
import Submission.Erdos975SourceAudit
import Submission.Erdos975Periodic
import Submission.Erdos975Hyperbola
import Submission.Erdos975Diagnostic

/-!
# Conditional divisor-hyperbola transfer for `X² + 1`

Here `ρ(q)` is `polynomialRootCoeff (X² + 1) q`, the number of roots in
`ZMod q` for `q > 0`, with the conventional value `ρ(0) = 0`.  Assuming only
that its ordinary mean tends to `C`, we prove that the divisor sum in the
specification, divided by `x log x`, tends to `2 * C`.  No separate root-mean
theorem or admitted specification theorem is used.

For positive `n`, the value `n² + 1` lies strictly between consecutive
squares.  Pairing its divisors at the square root therefore leaves no
diagonal.  After interchanging sums, the small divisors are roots modulo
`q`, counted on the interval `q ≤ n ≤ N`.  Periodicity bounds the total
error by `2 * ∑_{q≤N} ρ(q)`.  Summation by parts converts the assumed ordinary
mean into the needed harmonic mean.  The term at `n = 0` is exactly one.
The finite diagonal argument follows `Submission.Erdos975QuadraticDivisor`,
restated here so that this conditional proof does not import the separate
unconditional root-mean development.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.sigma

namespace Erdos975ConditionalHyperbola

open Erdos975SourceAudit Erdos975Periodic
open Erdos975CutoffSmoothing Erdos975Hyperbola

/-- The root coefficient in the source audit: a real-valued root count. -/
noncomputable def rho (q : ℕ) : ℝ :=
  polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q

@[simp] lemma rho_zero : rho 0 = 0 := by
  simp [rho]

/-- For positive moduli, the coefficient is literally the number of roots. -/
theorem rho_eq_root_card (q : ℕ) (hq : 0 < q) :
    rho q = (Nat.card {r : ZMod q // r ^ 2 + 1 = 0} : ℝ) := by
  classical
  have hequiv : {r : ZMod q //
      (((X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod q)))).IsRoot r} ≃
      {r : ZMod q // r ^ 2 + 1 = 0} :=
    Equiv.subtypeEquivRight fun r ↦ by simp [Polynomial.IsRoot]
  simp only [rho, polynomialRootCoeff, ArithmeticFunction.coe_mk, if_neg hq.ne']
  exact congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.card_congr hequiv)

/-- The root predicate on natural representatives. -/
def rootPredicate (q n : ℕ) : Prop := (n : ZMod q) ^ 2 + 1 = 0

instance (q : ℕ) : DecidablePred (rootPredicate q) := by
  unfold rootPredicate
  infer_instance

lemma rootPredicate_iff_dvd (q n : ℕ) : rootPredicate q n ↔ q ∣ n ^ 2 + 1 := by
  unfold rootPredicate
  have hcast : (((n ^ 2 + 1 : ℕ) : ZMod q)) = (n : ZMod q) ^ 2 + 1 := by
    push_cast
    rfl
  rw [← hcast]
  exact ZMod.natCast_eq_zero_iff _ _

lemma rootPredicate_periodic (q : ℕ) : Function.Periodic (rootPredicate q) q := by
  intro n
  simp [rootPredicate, Nat.cast_add]

/-- Each positive period contains exactly `ρ(q)` roots. -/
theorem root_period_card (q : ℕ) (hq : 0 < q) :
    (((Ioc 0 q).filter (rootPredicate q)).card : ℝ) = rho q := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  have hp : Function.Periodic (rootPredicate q) q := rootPredicate_periodic q
  have hcard : ((Ioc 0 q).filter (rootPredicate q)).card =
      ((range q).filter (rootPredicate q)).card := by
    have hset : Ioc 0 q = Ico 1 (1 + q) := by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hset, Nat.filter_Ico_card_eq_of_periodic 1 q (rootPredicate q) hp,
      Nat.count_eq_card_filter_range]
  have hequiv : ((range q).filter (rootPredicate q)).card =
      (Finset.univ.filter (fun r : ZMod q ↦ r ^ 2 + 1 = 0)).card := by
    apply Finset.card_bij (fun (n : ℕ) _ ↦ (n : ZMod q))
    · intro n hn
      simpa only [mem_filter, mem_univ, true_and, rootPredicate] using (mem_filter.mp hn).2
    · intro a ha b hb hab
      have ha' : a < q := mem_range.mp (mem_filter.mp ha).1
      have hb' : b < q := mem_range.mp (mem_filter.mp hb).1
      have h := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using h
    · intro r hr
      refine ⟨r.val, ?_, ?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (ZMod.val_lt r), ?_⟩
        have hr' := (mem_filter.mp hr).2
        simpa [rootPredicate, ZMod.natCast_zmod_val] using hr'
      · exact ZMod.natCast_zmod_val r
  rw [hcard, hequiv, rho_eq_root_card q hq]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The positive quadratic value and its divisors not exceeding the input. -/
def value (n : ℕ) : ℕ := n ^ 2 + 1

def diagonalSmall (n : ℕ) : ℕ := small (value n) n

noncomputable def diagonalSum (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, (diagonalSmall n : ℝ)

/-- Number of root representatives in the diagonal interval `[q,N]`. -/
noncomputable def rootIntervalCount (q N : ℕ) : ℝ :=
  ∑ n ∈ Ioc (q - 1) N, if rootPredicate q n then 1 else 0

lemma sqrt_value (n : ℕ) (hn : 0 < n) : Nat.sqrt (value n) = n := by
  exact Nat.sqrt_add_eq' n (by omega)

lemma value_squareDivisors_zero (n : ℕ) (hn : 0 < n) :
    squareDivisors (value n) = 0 := by
  rw [squareDivisors_eq_indicator, sqrt_value n hn]
  have hneq : n * n ≠ value n := by simp [value, Nat.pow_two]
  simp [hneq]

/-- Exact divisor pairing; no square-root diagonal occurs when `n > 0`. -/
theorem divisor_value_card (n : ℕ) (hn : 0 < n) :
    (value n).divisors.card = 2 * diagonalSmall n := by
  have h := divisor_hyperbola (value n)
  rw [value_squareDivisors_zero n hn, add_zero, sqrt_value n hn] at h
  exact h

/-- Small divisors are the moduli `q ≤ n` for which `n` is a root. -/
lemma diagonalSmall_as_root_sum (n : ℕ) :
    (diagonalSmall n : ℝ) =
      ∑ q ∈ Ioc 0 n, if rootPredicate q n then 1 else 0 := by
  have hv : 0 < value n := by simp [value]
  have hs : (value n).divisors.filter (fun q ↦ q ≤ n) =
      (Ioc 0 n).filter (fun q ↦ rootPredicate q n) := by
    ext q
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc, rootPredicate_iff_dvd]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hqn⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hv, hqn⟩, hdvd⟩
    · rintro ⟨⟨_, hqn⟩, hdvd⟩
      exact ⟨⟨hdvd, hv.ne'⟩, hqn⟩
  rw [diagonalSmall, small, hs, ← Finset.sum_filter]
  simp

/-- Switch the input and modulus sums; the modulus is bounded by the input. -/
theorem diagonalSum_eq_rootIntervals (N : ℕ) :
    diagonalSum N = ∑ q ∈ Ioc 0 N, rootIntervalCount q N := by
  unfold diagonalSum
  simp_rw [diagonalSmall_as_root_sum]
  calc
    (∑ n ∈ Ioc 0 N, ∑ q ∈ Ioc 0 n,
        if rootPredicate q n then (1 : ℝ) else 0) =
      ∑ n ∈ Ioc 0 N, ∑ q ∈ Ioc 0 N,
        if q ≤ n then if rootPredicate q n then (1 : ℝ) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      conv_rhs => rw [← Finset.sum_filter]
      have hs : (Ioc 0 N).filter (fun q ↦ q ≤ n) = Ioc 0 n := by
        ext q
        simp only [mem_filter, mem_Ioc]
        have hnN := (mem_Ioc.mp hn).2
        omega
      rw [hs]
    _ = ∑ q ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
        if q ≤ n then if rootPredicate q n then (1 : ℝ) else 0 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ q ∈ Ioc 0 N, rootIntervalCount q N := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Finset.sum_filter]
      have hs : (Ioc 0 N).filter (fun n ↦ q ≤ n) = Ioc (q - 1) N := by
        ext n
        simp only [mem_filter, mem_Ioc]
        have hq0 := (mem_Ioc.mp hq).1
        omega
      rw [hs]
      rfl

lemma rootCount_one_period (q : ℕ) (hq : 0 < q) :
    Erdos975Periodic.count (rootPredicate q) q = rho q := by
  unfold Erdos975Periodic.count
  rw [sum_indicator, root_period_card q hq]

lemma rootIntervalCount_eq_sub (q N : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    rootIntervalCount q N = Erdos975Periodic.count (rootPredicate q) N -
      Erdos975Periodic.count (rootPredicate q) (q - 1) := by
  have h := Finset.sum_Ioc_consecutive
    (fun n : ℕ ↦ if rootPredicate q n then (1 : ℝ) else 0)
    (show 0 ≤ q - 1 by omega) (show q - 1 ≤ N by omega)
  dsimp only [rootIntervalCount, Erdos975Periodic.count]
  linarith

/-- Periodicity gives an error of at most two periods' root counts. -/
theorem rootIntervalCount_bounds (q N : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    rho q * ((N : ℝ) / q - 2) ≤ rootIntervalCount q N ∧
      rootIntervalCount q N ≤ rho q * ((N : ℝ) / q + 1) := by
  have hb := count_error_bounds (rootPredicate q) q N hq (rootPredicate_periodic q)
  rw [root_period_card q hq] at hb
  have hearly0 : 0 ≤ Erdos975Periodic.count (rootPredicate q) (q - 1) := by
    unfold Erdos975Periodic.count
    positivity
  have hearly : Erdos975Periodic.count (rootPredicate q) (q - 1) ≤ rho q := by
    calc
      _ ≤ Erdos975Periodic.count (rootPredicate q) q := count_mono (rootPredicate q) (by omega)
      _ = rho q := rootCount_one_period q hq
  rw [rootIntervalCount_eq_sub q N hq hqN]
  constructor <;> nlinarith

/-- Ordinary and harmonic root summatory functions, both starting at one. -/
noncomputable def rhoSum (N : ℕ) : ℝ := ∑ q ∈ Ioc 0 N, rho q
noncomputable def rhoHarmonic (N : ℕ) : ℝ := ∑ q ∈ Ioc 0 N, rho q / (q : ℝ)

lemma Ioc_zero_eq_Icc_one (N : ℕ) : Ioc 0 N = Icc 1 N := by
  ext q
  simp only [mem_Ioc, mem_Icc]
  omega

/-- A finite, uniform estimate with all endpoints and error terms explicit. -/
theorem diagonalSum_bounds (N : ℕ) :
    (N : ℝ) * rhoHarmonic N - 2 * rhoSum N ≤ diagonalSum N ∧
      diagonalSum N ≤ (N : ℝ) * rhoHarmonic N + rhoSum N := by
  rw [diagonalSum_eq_rootIntervals]
  have hlo : (∑ q ∈ Ioc 0 N, rho q * ((N : ℝ) / q - 2)) ≤
      ∑ q ∈ Ioc 0 N, rootIntervalCount q N := by
    apply Finset.sum_le_sum
    intro q hq
    exact (rootIntervalCount_bounds q N (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2).1
  have hhi : (∑ q ∈ Ioc 0 N, rootIntervalCount q N) ≤
      ∑ q ∈ Ioc 0 N, rho q * ((N : ℝ) / q + 1) := by
    apply Finset.sum_le_sum
    intro q hq
    exact (rootIntervalCount_bounds q N (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2).2
  have hlo' : (∑ q ∈ Ioc 0 N, rho q * ((N : ℝ) / q - 2)) =
      (N : ℝ) * rhoHarmonic N - 2 * rhoSum N := by
    simp only [rhoHarmonic, rhoSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  have hhi' : (∑ q ∈ Ioc 0 N, rho q * ((N : ℝ) / q + 1)) =
      (N : ℝ) * rhoHarmonic N + rhoSum N := by
    simp only [rhoHarmonic, rhoSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [hlo'] at hlo
  rw [hhi'] at hhi
  exact ⟨hlo, hhi⟩

/-- The root mean implies the corresponding logarithmic harmonic mean. -/
theorem rhoHarmonic_tendsto_of_root_mean (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ rhoHarmonic N / Real.log (N : ℝ)) atTop (𝓝 C) := by
  have h := Erdos975ConditionalHarmonic.mean_to_harmonic
    (fun q ↦ polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) C hmean
  simpa only [rhoHarmonic, rho, Ioc_zero_eq_Icc_one] using h

/-- The small-divisor sum has the same constant as the ordinary root mean. -/
theorem diagonalSum_tendsto_of_root_mean (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ diagonalSum N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 C) := by
  have hA : Tendsto (fun N : ℕ ↦ rhoSum N / (N : ℝ)) atTop (𝓝 C) := by
    simpa only [rhoSum, rho, Ioc_zero_eq_Icc_one] using hmean
  have hH := rhoHarmonic_tendsto_of_root_mean C hmean
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he := hA.div_atTop hlog
  have hl := hH.sub (he.const_mul 2)
  have hu := hH.add he
  have hl' : Tendsto (fun N : ℕ ↦ rhoHarmonic N / Real.log (N : ℝ) -
      2 * ((rhoSum N / (N : ℝ)) / Real.log (N : ℝ))) atTop (𝓝 C) := by
    simpa using hl
  have hu' : Tendsto (fun N : ℕ ↦ rhoHarmonic N / Real.log (N : ℝ) +
      (rhoSum N / (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 C) := by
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

/-- The complete natural divisor sum, including the input zero. -/
noncomputable def divisorSum (N : ℕ) : ℝ :=
  ∑ n ∈ Iic N, ((value n).divisors.card : ℝ)

/-- Positive inputs are paired exactly, while the zero input contributes one. -/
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

/-- Natural-index divisor asymptotic, with `C` arbitrary. -/
theorem divisorSum_tendsto_of_root_mean (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ divisorSum N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 (2 * C)) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun N : ℕ ↦ ((1 : ℝ) / (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 0) := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_atTop hlog
  have h := h0.add ((diagonalSum_tendsto_of_root_mean C hmean).const_mul 2)
  have h' : Tendsto (fun N : ℕ ↦ ((1 : ℝ) / (N : ℝ)) / Real.log (N : ℝ) +
      2 * (diagonalSum N / ((N : ℝ) * Real.log (N : ℝ))))
      atTop (𝓝 (2 * C)) := by simpa using h
  apply h'.congr
  intro N
  rw [divisorSum_eq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Identification with the precise polynomial sum in `Submission.Spec`. -/
theorem sum_eq_divisorSum (x : ℝ) :
    Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x = divisorSum ⌊x⌋₊ := by
  simp only [Erdos975.Erdos975Sum, divisorSum, value, Nat.floor_int,
    eval_add, eval_pow, eval_X, eval_one, ArithmeticFunction.sigma_zero_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have hcast : ((n : ℤ) ^ 2 + 1) = ((n ^ 2 + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, Int.toNat_natCast]

/-- Explicit finite bounds for the specification's sum.  They include the
zero input and apply even for `N = 0`. -/
theorem erdos975_sum_finite_bounds (N : ℕ) :
    1 + 2 * ((N : ℝ) * rhoHarmonic N - 2 * rhoSum N) ≤
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) (N : ℝ) ∧
    Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) (N : ℝ) ≤
      1 + 2 * ((N : ℝ) * rhoHarmonic N + rhoSum N) := by
  simp only [sum_eq_divisorSum, Nat.floor_natCast, divisorSum_eq]
  have h := diagonalSum_bounds N
  constructor <;> linarith [h.1, h.2]

/-- **Conditional quadratic divisor-hyperbola theorem.**  A mean `C` for the
root coefficient implies the real-cutoff divisor-sum limit `2 * C`.  In fact
no positivity assumption is needed for the transfer itself. -/
theorem erdos975_X_sq_plus_one_of_root_mean (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x / (x * Real.log x))
      atTop (𝓝 (2 * C)) := by
  apply (Erdos975Diagnostic.real_tendsto_iff_nat _ _).2
  simpa only [sum_eq_divisorSum, Nat.floor_natCast] using
    divisorSum_tendsto_of_root_mean C hmean

/-- The same transfer accepts a root mean already stated with real cutoffs. -/
theorem erdos975_X_sq_plus_one_of_real_root_mean (C : ℝ)
    (hmean : Tendsto (fun t : ℝ ↦
      (∑ q ∈ Icc 1 ⌊t⌋₊, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / t)
      atTop (𝓝 C)) :
    Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x / (x * Real.log x))
      atTop (𝓝 (2 * C)) := by
  apply erdos975_X_sq_plus_one_of_root_mean C
  have hnat := hmean.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Nat.floor_natCast] using hnat

/-- The inclusive convention `q ≤ N` agrees with the sum from `q = 1`,
since the arithmetic function has value zero at `q = 0`. -/
theorem root_sum_Iic_eq_Icc (N : ℕ) :
    (∑ q ∈ Iic N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) =
      ∑ q ∈ Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q := by
  have hs : Iic N = insert 0 (Icc 1 N) := by
    ext q
    simp only [mem_Iic, mem_insert, mem_Icc]
    omega
  rw [hs, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

/-- The same transfer with the literal `∑ q ≤ N` root-mean hypothesis. -/
theorem erdos975_X_sq_plus_one_of_root_mean_Iic (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ≤ N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x / (x * Real.log x))
      atTop (𝓝 (2 * C)) := by
  apply erdos975_X_sq_plus_one_of_root_mean C
  simpa only [root_sum_Iic_eq_Icc] using hmean

/-- A bridge for a root-mean theorem stated directly using `Nat.card` of the
solution set rather than `polynomialRootCoeff`. -/
theorem erdos975_X_sq_plus_one_of_root_card_mean (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, (Nat.card {r : ZMod q // r ^ 2 + 1 = 0} : ℝ)) / (N : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x / (x * Real.log x))
      atTop (𝓝 (2 * C)) := by
  apply erdos975_X_sq_plus_one_of_root_mean C
  apply hmean.congr
  intro N
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  exact (rho_eq_root_card q (by have := (mem_Icc.mp hq).1; omega)).symm

/-- A positive root mean gives the positive-existence conclusion requested in
the specification, with the explicit choice `c = 2 * C`. -/
theorem erdos975_X_sq_plus_one_positive_of_root_mean (C : ℝ) (hC : 0 < C)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 C)) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x / (x * Real.log x))
      atTop (𝓝 c) :=
  ⟨2 * C, mul_pos (by norm_num) hC, erdos975_X_sq_plus_one_of_root_mean C hmean⟩

/-- An existential positive root mean directly gives the positive quadratic
instance of the specification. -/
theorem erdos975_X_sq_plus_one_of_exists_positive_root_mean
    (hmean : ∃ C > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ q ∈ Icc 1 N, polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) q) / (N : ℝ))
      atTop (𝓝 C)) :
    ∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum (X ^ 2 + 1 : ℤ[X]) x / (x * Real.log x))
      atTop (𝓝 c) := by
  obtain ⟨C, hC, hCmean⟩ := hmean
  exact erdos975_X_sq_plus_one_positive_of_root_mean C hC hCmean

#print axioms rho_eq_root_card
#print axioms root_period_card
#print axioms divisor_value_card
#print axioms rootIntervalCount_bounds
#print axioms diagonalSum_bounds
#print axioms rhoHarmonic_tendsto_of_root_mean
#print axioms diagonalSum_tendsto_of_root_mean
#print axioms divisorSum_tendsto_of_root_mean
#print axioms erdos975_sum_finite_bounds
#print axioms erdos975_X_sq_plus_one_of_root_mean
#print axioms erdos975_X_sq_plus_one_of_real_root_mean
#print axioms erdos975_X_sq_plus_one_of_root_mean_Iic
#print axioms erdos975_X_sq_plus_one_of_root_card_mean
#print axioms erdos975_X_sq_plus_one_positive_of_root_mean
#print axioms erdos975_X_sq_plus_one_of_exists_positive_root_mean

end Erdos975ConditionalHyperbola
