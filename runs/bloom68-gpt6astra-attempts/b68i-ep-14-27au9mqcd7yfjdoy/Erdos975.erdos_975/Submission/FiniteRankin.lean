import Submission.DivisorSieveDefs
import Submission.FinitePrimeLog

/-!
# A finite Rankin estimate for bounded multiplicative prime-power weights

The Euler products below are finite. A positive Dirichlet-convolution
majorant compares the tilted sum directly with the untilted harmonic sum.
The only infinite sum is the elementary convergent `3/2`-series used to bound
the finite prime-power tails.

Write `fα(n) = ρ(n) / n * exp (α * log n)`. Define a multiplicative correction
`g` by `g(p^e) = C / p^e * (exp (α * e * log p) - 1)` for `e ≥ 1`.
For every prime power, `fα(p^e) ≤ f0(p^e) + g(p^e) ≤ (f0 * g)(p^e)`;
positivity and multiplicativity extend this inequality to every integer.
Summing the convolution over a short smooth set gives `H(N)` times the
finite Euler product of `g`. This avoids a first-moment/Markov argument
and a separate small-`r` case.

The public results are `smooth_weight_le_rankin` (with an explicit constant)
and `finite_rankin_smooth_weight` (existence of a constant uniform in `ρ`).
-/

open Finset
open scoped ArithmeticFunction.zeta

namespace Erdos975.DivisorSieve

private lemma exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith

/-- An absolute constant bounding the higher-prime-power tails. -/
noncomputable def rankinTailConstant : ℝ :=
  (1 - Real.exp (-(3 / 4 : ℝ) * Real.log 2))⁻¹ *
    ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))

private lemma rankin_geom_lt_one : Real.exp (-(3 / 4 : ℝ) * Real.log 2) < 1 := by
  rw [Real.exp_lt_one_iff]
  have : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  nlinarith

private lemma rankin_geom_nonneg : 0 ≤ Real.exp (-(3 / 4 : ℝ) * Real.log 2) :=
  (Real.exp_pos _).le

theorem rankinTailConstant_nonneg : 0 ≤ rankinTailConstant := by
  unfold rankinTailConstant
  exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr rankin_geom_lt_one.le))
    (tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)

private lemma rankin_tail_local (p m : ℕ) (hp : p.Prime) :
    (∑ e ∈ range m, Real.exp (-(3 / 4 : ℝ) * ((e + 2 : ℕ) : ℝ) * Real.log p)) ≤
      (1 - Real.exp (-(3 / 4 : ℝ) * Real.log 2))⁻¹ *
        (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let b := Real.exp (-(3 / 4 : ℝ) * Real.log 2)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog : Real.log (2 : ℝ) ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hterm (e : ℕ) :
      Real.exp (-(3 / 4 : ℝ) * ((e + 2 : ℕ) : ℝ) * Real.log p) ≤
        (p : ℝ) ^ (-(3 / 2 : ℝ)) * b ^ e := by
    rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he (sub_nonneg.mpr hlog)]
  calc
    _ ≤ ∑ e ∈ range m, (p : ℝ) ^ (-(3 / 2 : ℝ)) * b ^ e :=
      sum_le_sum fun e _ => hterm e
    _ = (p : ℝ) ^ (-(3 / 2 : ℝ)) * ∑ e ∈ range m, b ^ e := by rw [mul_sum]
    _ ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) * (1 - b)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp0.le _)
      rw [← tsum_geometric_of_lt_one rankin_geom_nonneg rankin_geom_lt_one]
      exact Summable.sum_le_tsum _ (fun e _ => pow_nonneg rankin_geom_nonneg e)
        (summable_geometric_of_lt_one rankin_geom_nonneg rankin_geom_lt_one)
    _ = _ := mul_comm _ _

private lemma rankin_tail_sum (s : Finset ℕ) (m : ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, ∑ e ∈ range m,
      Real.exp (-(3 / 4 : ℝ) * ((e + 2 : ℕ) : ℝ) * Real.log p)) ≤
        rankinTailConstant := by
  calc
    _ ≤ ∑ p ∈ s, (1 - Real.exp (-(3 / 4 : ℝ) * Real.log 2))⁻¹ *
        (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
      sum_le_sum fun p hp => rankin_tail_local p m (hs p hp)
    _ = (1 - Real.exp (-(3 / 4 : ℝ) * Real.log 2))⁻¹ *
        ∑ p ∈ s, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [mul_sum]
    _ ≤ rankinTailConstant := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr rankin_geom_lt_one.le))
      exact Summable.sum_le_tsum _ (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (Real.summable_nat_rpow.mpr (by norm_num))

/-- The positive local correction, including its exponent-zero term. -/
noncomputable def rankinLocal (C : ℕ) (α : ℝ) (p e : ℕ) : ℝ :=
  if e = 0 then 1 else
    (C : ℝ) * (Real.exp (α * e * Real.log p) - 1) / (p : ℝ) ^ e

@[simp] theorem rankinLocal_zero (C : ℕ) (α : ℝ) (p : ℕ) :
    rankinLocal C α p 0 = 1 := by simp [rankinLocal]

private lemma rankinLocal_nonneg (C : ℕ) {α : ℝ} (hα : 0 ≤ α) {p : ℕ}
    (_hp : p.Prime) (e : ℕ) : 0 ≤ rankinLocal C α p e := by
  unfold rankinLocal
  split_ifs
  · norm_num
  · apply div_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    apply mul_nonneg (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ α * e * Real.log p))

private lemma rankinLocal_one_le (C : ℕ) {α A : ℝ} (hα : 0 ≤ α) {p : ℕ}
    (hp : p.Prime) (hA : α * Real.log p ≤ A) :
    rankinLocal C α p 1 ≤ (C : ℝ) * (α * Real.exp A * (Real.log p / p)) := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have he : Real.exp (α * Real.log p) - 1 ≤ α * Real.log p * Real.exp A :=
    (exp_sub_one_le _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA)
      (mul_nonneg hα hlog))
  simp only [rankinLocal, one_ne_zero, if_false, Nat.cast_one, mul_one, pow_one]
  calc
    _ ≤ (C : ℝ) * (α * Real.log p * Real.exp A) / p := by gcongr
    _ = _ := by ring

private lemma rankinLocal_high_le (C : ℕ) {α : ℝ} (hα : α ≤ 1 / 4) {p : ℕ}
    (hp : p.Prime) (e : ℕ) :
    rankinLocal C α p (e + 2) ≤
      (C : ℝ) * Real.exp (-(3 / 4 : ℝ) * ((e + 2 : ℕ) : ℝ) * Real.log p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hpow : 0 < (p : ℝ) ^ (e + 2) := pow_pos hp0 _
  simp only [rankinLocal, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, if_false]
  calc
    _ ≤ (C : ℝ) * Real.exp (α * (e + 2 : ℕ) * Real.log p) / (p : ℝ) ^ (e + 2) := by
      gcongr
      linarith
    _ = (C : ℝ) * Real.exp ((α - 1) * (e + 2 : ℕ) * Real.log p) := by
      rw [mul_div_assoc, ← Real.exp_log hpow, ← Real.exp_sub, Real.log_pow]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      have hnon : 0 ≤ ((e + 2 : ℕ) : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hlog
      nlinarith

/-- Uniform bound for the correction Euler product. -/
theorem rankin_correction_product_le (C : ℕ) (s : Finset ℕ) (m : ℕ)
    {α L A : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 4) (hL : 0 ≤ L)
    (hA : α * L ≤ A) (hs : ∀ p ∈ s, p.Prime ∧ Real.log p ≤ L) :
    (∏ p ∈ s, ∑ e ∈ range (m + 2), rankinLocal C α p e) ≤
      Real.exp ((C : ℝ) * (2 * A * Real.exp A + rankinTailConstant)) := by
  let u : ℕ → ℝ := fun p => (C : ℝ) * (α * Real.exp A * (Real.log p / p) +
    ∑ e ∈ range m, Real.exp (-(3 / 4 : ℝ) * ((e + 2 : ℕ) : ℝ) * Real.log p))
  have hlocal (p : ℕ) (hp : p ∈ s) :
      (∑ e ∈ range (m + 2), rankinLocal C α p e) ≤ 1 + u p := by
    have hpa : α * Real.log p ≤ A :=
      (mul_le_mul_of_nonneg_left (hs p hp).2 hα0).trans hA
    rw [show m + 2 = (m + 1) + 1 by omega, sum_range_succ', sum_range_succ']
    simp only [rankinLocal_zero, zero_add, Nat.add_assoc]
    have hone := rankinLocal_one_le C hα0 (hs p hp).1 hpa
    have htail := Finset.sum_le_sum (s := range m)
      (fun e _ => rankinLocal_high_le C hα1 (hs p hp).1 e)
    rw [← mul_sum] at htail
    dsimp [u]
    linarith
  have hplog : (∑ p ∈ s, Real.log p / p) ≤ 2 * L := by
    simpa using sum_prime_log_div_le s (Real.exp L) (Real.one_le_exp hL)
      (fun p hp => ⟨(hs p hp).1,
        by
          rw [← Real.exp_log (by exact_mod_cast (hs p hp).1.pos : (0 : ℝ) < p)]
          exact Real.exp_le_exp.mpr (hs p hp).2⟩)
  have hsum : (∑ p ∈ s, u p) ≤ (C : ℝ) * (2 * A * Real.exp A + rankinTailConstant) := by
    simp only [u, mul_add, sum_add_distrib, ← mul_sum]
    have ht := rankin_tail_sum s m (fun p hp => (hs p hp).1)
    have hfirst := mul_le_mul_of_nonneg_left hplog
      (mul_nonneg hα0 (Real.exp_pos A).le)
    have hfirst' : α * Real.exp A * (∑ p ∈ s, Real.log p / p) ≤ 2 * A * Real.exp A := by
      nlinarith [mul_le_mul_of_nonneg_right hA (Real.exp_pos A).le]
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  calc
    _ ≤ ∏ p ∈ s, Real.exp (u p) := by
      apply prod_le_prod
      · intro p hp
        exact sum_nonneg fun e _ => rankinLocal_nonneg C hα0 (hs p hp).1 e
      · intro p hp
        exact (hlocal p hp).trans (by simpa [add_comm] using Real.add_one_le_exp (u p))
    _ = Real.exp (∑ p ∈ s, u p) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hsum

/-- The multiplicative extension of the positive local corrections. -/
noncomputable def rankinCorrection (C : ℕ) (α : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (rankinLocal C α), by simp⟩

private theorem rankinCorrection_multiplicative (C : ℕ) (α : ℝ) :
    (rankinCorrection C α).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [rankinCorrection], ?_⟩
  intro m n hm hn hmn
  simp only [rankinCorrection, ArithmeticFunction.coe_mk, if_neg hm, if_neg hn,
    if_neg (mul_ne_zero hm hn), Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors _

@[simp] theorem rankinCorrection_prime_pow (C : ℕ) (α : ℝ) {p : ℕ}
    (hp : p.Prime) (e : ℕ) :
    rankinCorrection C α (p ^ e) = rankinLocal C α p e := by
  simp only [rankinCorrection, ArithmeticFunction.coe_mk,
    if_neg (pow_ne_zero e hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (rankinLocal_zero C α p)

private theorem rankinCorrection_nonneg (C : ℕ) {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    0 ≤ rankinCorrection C α n := by
  by_cases hn : n = 0
  · simp [hn]
  change 0 ≤ if n = 0 then 0 else n.factorization.prod (rankinLocal C α)
  rw [if_neg hn]
  exact prod_nonneg fun p hp => rankinLocal_nonneg C hα (Nat.prime_of_mem_primeFactors hp) _

/-- The tilted harmonic weight as an arithmetic function. -/
noncomputable def rankinWeight (ρ : ArithmeticFunction ℕ) (α : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => (ρ n : ℝ) / n * Real.exp (α * Real.log n), by simp⟩

@[simp] theorem rankinWeight_apply (ρ : ArithmeticFunction ℕ) (α : ℝ) (n : ℕ) :
    rankinWeight ρ α n = (ρ n : ℝ) / n * Real.exp (α * Real.log n) := rfl

private theorem rankinWeight_nonneg (ρ : ArithmeticFunction ℕ) (α : ℝ) (n : ℕ) :
    0 ≤ rankinWeight ρ α n := by rw [rankinWeight_apply]; positivity

private theorem rankinWeight_multiplicative (ρ : ArithmeticFunction ℕ)
    (hρ : ρ.IsMultiplicative) (α : ℝ) : (rankinWeight ρ α).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [hρ.map_one], ?_⟩
  intro m n hm hn hmn
  simp only [rankinWeight_apply, hρ.map_mul_of_coprime hmn, Nat.cast_mul]
  rw [Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hn), mul_add, Real.exp_add]
  ring

private lemma add_le_convolution (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    {q : ℕ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) : f q + g q ≤ (f * g) q := by
  classical
  rw [ArithmeticFunction.mul_apply]
  have hsub : {(q, 1), (1, q)} ⊆ q.divisorsAntidiagonal := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisorsAntidiagonal, hq0]
  have h := sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => mul_nonneg (hf x.1) (hg x.2))
  simpa [hq1, hf1, hg1] using h

/-- Pointwise positive-convolution majorant. In particular no division by a
possibly zero value of `ρ` is involved. -/
theorem rankinWeight_le_convolution (ρ : ArithmeticFunction ℕ) (hρ : ρ.IsMultiplicative)
    (C : ℕ) (hC : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 1 ≤ e → ρ (p ^ e) ≤ C)
    {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    rankinWeight ρ α n ≤ (rankinWeight ρ 0 * rankinCorrection C α) n := by
  have hw := rankinWeight_multiplicative ρ hρ α
  have hw0 := rankinWeight_multiplicative ρ hρ 0
  have hg := rankinCorrection_multiplicative C α
  have hconv := hw0.mul hg
  have hprime (p : ℕ) (hp : p.Prime) (e : ℕ) :
      rankinWeight ρ α (p ^ e) ≤ (rankinWeight ρ 0 * rankinCorrection C α) (p ^ e) := by
    by_cases he : e = 0
    · simp [he, hw.map_one, hconv.map_one]
    have hepos : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have ht : 0 ≤ Real.exp (α * e * Real.log p) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hc : (ρ (p ^ e) : ℝ) ≤ C := by exact_mod_cast hC p hp e hepos
    have hmain : rankinWeight ρ α (p ^ e) ≤
        rankinWeight ρ 0 (p ^ e) + rankinCorrection C α (p ^ e) := by
      simp only [rankinWeight_apply, rankinCorrection_prime_pow C α hp, rankinLocal,
        if_neg he, Nat.cast_pow, Real.log_pow, zero_mul, Real.exp_zero, mul_one]
      rw [← mul_assoc, div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right (pow_pos hp0 e)]
      nlinarith [mul_le_mul_of_nonneg_right hc ht]
    apply hmain.trans
    exact add_le_convolution _ _ (rankinWeight_nonneg ρ 0) (rankinCorrection_nonneg C hα)
      hw0.map_one hg.map_one (pow_ne_zero e hp.ne_zero)
      (ne_of_gt (one_lt_pow₀ hp.one_lt he))
  by_cases hn : n = 0
  · simp [hn]
  rw [hw.multiplicative_factorization _ hn, hconv.multiplicative_factorization _ hn]
  exact prod_le_prod
    (fun p _ => rankinWeight_nonneg ρ α _)
    (fun p hp => hprime p (Nat.prime_of_mem_primeFactors hp) _)

private theorem sum_convolution_le (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (Q : Finset ℕ) (N M : ℕ) (hM : M ≠ 0)
    (hQ : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ N ∧ q ∣ M) :
    (∑ q ∈ Q, (f * g) q) ≤ (∑ a ∈ Icc 1 N, f a) * ∑ b ∈ M.divisors, g b := by
  classical
  have hd : (Q : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro z hx hy
    exact hxy ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hy).1)
  have hsub : Q.biUnion Nat.divisorsAntidiagonal ⊆ (Icc 1 N) ×ˢ M.divisors := by
    intro x hx
    obtain ⟨q, hq, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hxq, hq0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have ha : x.1 ≠ 0 := left_ne_zero_of_mul (hxq ▸ hq0)
    have hb : x.2 ≠ 0 := right_ne_zero_of_mul (hxq ▸ hq0)
    have had : x.1 ∣ q := ⟨x.2, hxq.symm⟩
    have hbd : x.2 ∣ q := ⟨x.1, by simpa [mul_comm] using hxq.symm⟩
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) had).trans (hQ q hq).2.1⟩,
      Nat.mem_divisors.mpr ⟨hbd.trans (hQ q hq).2.2, hM⟩⟩
  calc
    _ = ∑ x ∈ Q.biUnion Nat.divisorsAntidiagonal, f x.1 * g x.2 := by
      simp only [ArithmeticFunction.mul_apply]
      exact (sum_biUnion hd).symm
    _ ≤ ∑ x ∈ (Icc 1 N) ×ˢ M.divisors, f x.1 * g x.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => mul_nonneg (hf x.1) (hg x.2))
    _ = _ := by rw [sum_product, sum_mul_sum]

/-- The exact finite Euler expansion, with every prime-power coefficient. -/
theorem rankinCorrection_euler (C : ℕ) (α : ℝ) (s : Finset ℕ) (k : ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∑ d ∈ (∏ p ∈ s, p ^ k).divisors, rankinCorrection C α d) =
      ∏ p ∈ s, ∑ e ∈ range (k + 1), rankinLocal C α p e := by
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have hm := hz.mul (rankinCorrection_multiplicative C α)
  rw [← ArithmeticFunction.coe_zeta_mul_apply]
  rw [hm.map_prod (fun p => p ^ k) s (fun p hp q hq hpq =>
    Nat.Coprime.pow k k ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq))]
  apply prod_congr rfl
  intro p hp
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow (hs p hp)]
  exact sum_congr rfl fun e _ => rankinCorrection_prime_pow C α (hs p hp) e

private theorem dvd_prime_product (s : Finset ℕ) (N q : ℕ) (hq0 : q ≠ 0)
    (hqN : q ≤ N) (hq : q.primeFactors ⊆ s) : q ∣ ∏ p ∈ s, p ^ (N + 1) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hq0]
  change (∏ p ∈ q.primeFactors, p ^ q.factorization p) ∣ _
  apply (prod_dvd_prod_of_dvd _ _ (fun p _ =>
    pow_dvd_pow p ((Nat.factorization_lt p hq0).le.trans (hqN.trans (Nat.le_succ N))))).trans
  exact prod_dvd_prod_of_subset _ _ _ hq

/-- Finite convolution/Euler comparison. The exponent cutoff `N + 1` is
more than sufficient for every positive integer at most `N`. -/
theorem rankin_sum_le_harmonic_mul_product (ρ : ArithmeticFunction ℕ)
    (hρ : ρ.IsMultiplicative) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 1 ≤ e → ρ (p ^ e) ≤ C)
    {α : ℝ} (hα : 0 ≤ α) (s Q : Finset ℕ) (N : ℕ)
    (hs : ∀ p ∈ s, p.Prime)
    (hQ : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ N ∧ q.primeFactors ⊆ s) :
    (∑ q ∈ Q, rankinWeight ρ α q) ≤ harmonicWeight ρ N *
      ∏ p ∈ s, ∑ e ∈ range (N + 2), rankinLocal C α p e := by
  let M := ∏ p ∈ s, p ^ (N + 1)
  have hM : M ≠ 0 := prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hs p hp).ne_zero
  have hqd (q : ℕ) (hq : q ∈ Q) : 1 ≤ q ∧ q ≤ N ∧ q ∣ M :=
    ⟨(hQ q hq).1, (hQ q hq).2.1,
      dvd_prime_product s N q (Nat.ne_zero_of_lt (hQ q hq).1)
        (hQ q hq).2.1 (hQ q hq).2.2⟩
  calc
    _ ≤ ∑ q ∈ Q, (rankinWeight ρ 0 * rankinCorrection C α) q :=
      sum_le_sum fun q _ => rankinWeight_le_convolution ρ hρ C hC hα q
    _ ≤ (∑ a ∈ Icc 1 N, rankinWeight ρ 0 a) * ∑ b ∈ M.divisors, rankinCorrection C α b :=
      sum_convolution_le _ _ (rankinWeight_nonneg ρ 0) (rankinCorrection_nonneg C hα)
        Q N M hM hqd
    _ = _ := by
      rw [rankinCorrection_euler C α s (N + 1) hs]
      simp [harmonicWeight, Nat.add_assoc]

/-- A constant depending only on the prime-power bound and the fixed tilt. -/
noncomputable def finiteRankinConstant (C : ℕ) (A : ℝ) : ℝ :=
  Real.exp ((C : ℝ) * (2 * A * Real.exp A + rankinTailConstant))

theorem finiteRankinConstant_pos (C : ℕ) (A : ℝ) : 0 < finiteRankinConstant C A :=
  Real.exp_pos _

/-- **Finite Rankin smooth-weight estimate**, with an explicit uniform constant.

Only coprime multiplicativity and a uniform bound on positive prime powers
are assumed. No squarefree restriction, asymptotic result, or root-mean
hypothesis is used. The result is valid for all `r ≥ 2`, without a large-`r`
restriction. -/
theorem smooth_weight_le_rankin (ρ : ArithmeticFunction ℕ) (hρ : ρ.IsMultiplicative)
    (C : ℕ) (hC : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 1 ≤ e → ρ (p ^ e) ≤ C)
    (A : ℝ) (hA : 0 ≤ A) {N r : ℕ} (hN : 2 ≤ N) (hr : 2 ≤ r)
    (hscale : 4 * A * (r : ℝ) ≤ Real.log N) :
    (∑ q ∈ smoothModuli N r, (ρ q : ℝ) / q) ≤
      finiteRankinConstant C A * harmonicWeight ρ N * Real.exp (-A * r / 4) := by
  classical
  let L : ℝ := Real.log N / r
  let α : ℝ := A * r / Real.log N
  let s : Finset ℕ := (Icc 1 N).filter fun p => p.Prime ∧ p ^ r ≤ N
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hNr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hα0 : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 / 4 := by
    apply (div_le_iff₀ hlogN).mpr
    nlinarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hαL : α * L = A := by
    dsimp [α, L]
    field_simp
  have hαN : α * Real.log N = A * r := by
    dsimp [α]
    exact div_mul_cancel₀ _ hlogN.ne'
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Real.log p ≤ L := by
    obtain ⟨_, hpp, hpow⟩ := mem_filter.mp hp
    refine ⟨hpp, ?_⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpN : (p : ℝ) ^ r ≤ N := by exact_mod_cast hpow
    have hh := Real.log_le_log (pow_pos hp0 r) hpN
    rw [Real.log_pow] at hh
    apply (le_div_iff₀ hr0).mpr
    nlinarith
  have hQs (q : ℕ) (hq : q ∈ smoothModuli N r) :
      1 ≤ q ∧ q ≤ N ∧ q.primeFactors ⊆ s := by
    obtain ⟨hq1, hqN, _, hqp⟩ := mem_smoothModuli N r q |>.mp hq
    refine ⟨hq1, hqN, ?_⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.one_le,
      (Nat.le_of_mem_primeFactors hp).trans hqN⟩, hpp, hqp p hp⟩
  have hH : 0 ≤ harmonicWeight ρ N :=
    sum_nonneg fun q _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have htilt : (∑ q ∈ smoothModuli N r, rankinWeight ρ α q) ≤
      harmonicWeight ρ N * finiteRankinConstant C A := by
    apply (rankin_sum_le_harmonic_mul_product ρ hρ C hC hα0 s (smoothModuli N r) N
      (fun p hp => (hs p hp).1) hQs).trans
    exact mul_le_mul_of_nonneg_left
      (rankin_correction_product_le C s N hα0 hα1 hL hαL.le hs) hH
  have hrankin (q : ℕ) (hq : q ∈ smoothModuli N r) :
      (ρ q : ℝ) / q ≤ Real.exp (-A * r / 4) * rankinWeight ρ α q := by
    obtain ⟨hq1, _, hq4, _⟩ := mem_smoothModuli N r q |>.mp hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    have hpow : (N : ℝ) < (q : ℝ) ^ 4 := by exact_mod_cast hq4
    have hh := Real.log_lt_log hN0 hpow
    rw [Real.log_pow] at hh
    have hmult := mul_le_mul_of_nonneg_left hh.le hα0
    rw [hαN] at hmult
    have he : 0 ≤ α * Real.log q + (-A * r / 4) := by norm_num at hmult; nlinarith
    calc
      (ρ q : ℝ) / q ≤ (ρ q : ℝ) / q * Real.exp (α * Real.log q + (-A * r / 4)) := by
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp he)
      _ = _ := by rw [Real.exp_add, rankinWeight_apply]; ring
  calc
    _ ≤ ∑ q ∈ smoothModuli N r, Real.exp (-A * r / 4) * rankinWeight ρ α q :=
      sum_le_sum hrankin
    _ = Real.exp (-A * r / 4) * ∑ q ∈ smoothModuli N r, rankinWeight ρ α q := by rw [mul_sum]
    _ ≤ Real.exp (-A * r / 4) * (harmonicWeight ρ N * finiteRankinConstant C A) :=
      mul_le_mul_of_nonneg_left htilt (Real.exp_pos _).le
    _ = _ := by ring

/-- Requested existential API; the constant is uniform even in `ρ`.
The natural bound `C` need not separately be assumed at least one. -/
theorem finite_rankin_smooth_weight (C : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ρ : ArithmeticFunction ℕ), ρ.IsMultiplicative →
      (∀ p : ℕ, p.Prime → ∀ e : ℕ, 1 ≤ e → ρ (p ^ e) ≤ C) →
      ∀ N : ℕ, 2 ≤ N → ∀ r : ℕ, 2 ≤ r →
        4 * A * (r : ℝ) ≤ Real.log N →
        (∑ q ∈ smoothModuli N r, (ρ q : ℝ) / q) ≤
          B * harmonicWeight ρ N * Real.exp (-A * r / 4) := by
  refine ⟨finiteRankinConstant C A, finiteRankinConstant_pos C A, ?_⟩
  intro ρ hρ hC N hN r hr hscale
  exact smooth_weight_le_rankin ρ hρ C hC A hA.le hN hr hscale

end Erdos975.DivisorSieve
