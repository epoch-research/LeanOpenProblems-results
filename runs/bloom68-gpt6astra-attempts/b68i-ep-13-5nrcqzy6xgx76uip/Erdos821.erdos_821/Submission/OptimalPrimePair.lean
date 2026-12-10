/-
Copyright (c) 2026 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in Submission/LICENSE.LeanPool.
Authors: Arend Mellendijk

The Möbius cancellation and optimal-weight arguments below are adapted from
LeanPool/SelbergSieve4/{AuxResults,Selberg}.lean. Modified here to use Mathlib's
BoundingSieve, an integer cutoff, and the explicit prime-pair root density.
-/
import Submission.PrimePairCertificate

/-!
# Finite optimal Selberg weights for prime pairs

This file concerns only a finite quadratic optimization and its sieve certificate.
It does not prove `OriginalErdos821`, nor any logarithmic bound on the remainder.
The explicit weights are given in the equivalent divisor-sum (Möbius inversion)
form of the usual Selberg formula.
-/

noncomputable section

namespace Erdos821.OptimalPrimePair

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-! The finite algebraic construction. Only the density fields of `BoundingSieve`
are used; there is no hypothesis asserting a value of the main quadratic form. -/

private theorem moebius_upper_sum (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on {n | Squarefree n}
    (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ← isMultiplicative_moebius.map_mul_of_coprime, hmul]
      exact coprime_of_squarefree_mul (hmul.symm ▸ hm)
    · intro d _ hdl
      rw [if_neg hdl.symm, smul_zero]
    · intro h
      exact (h (mem_divisors.mpr ⟨hl, hm_pos.ne'⟩)).elim
  · simp_all

private theorem moebius_between {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  have h : (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
    rw [← moebius_upper_sum l m (hP.squarefree_of_dvd hm)]
    rw [← Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm, sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases h₁ : l ∣ d <;> by_cases h₂ : d ∣ m <;> simp [h₁, h₂]
  exact_mod_cast h

namespace FiniteSelberg

variable (s : BoundingSieve)

/-- The finite normalizing sum at an integer cutoff. -/
def mass (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors, if l ≤ z then s.selbergTerms l else 0

/-- Explicit inverted diagonal coordinates. The sum automatically vanishes off
 the divisors of `prodPrimes` at most `z`. -/
def weights (z d : ℕ) : ℝ :=
  (s.nu d)⁻¹ * (μ d : ℝ) * (mass s z)⁻¹ *
    ∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ l ≤ z then s.selbergTerms l else 0

theorem mass_pos (z : ℕ) (hz : 1 ≤ z) : 0 < mass s z := by
  unfold mass
  rw [← sum_filter]
  apply sum_pos
  · intro l hl
    exact s.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp hl).1)
  · exact ⟨1, mem_filter.mpr ⟨one_mem_divisors.mpr s.prodPrimes_ne_zero, hz⟩⟩

theorem weights_one (z : ℕ) (hz : 1 ≤ z) : weights s z 1 = 1 := by
  simp only [weights, s.nu_mult.map_one, inv_one, moebius_apply_one, Int.cast_one,
    mul_one, one_mul, one_dvd, true_and]
  exact inv_mul_cancel₀ (mass_pos s z hz).ne'

theorem weights_eq_zero (z d : ℕ) (hd : ¬(d ∣ s.prodPrimes ∧ d ≤ z)) :
    weights s z d = 0 := by
  have hsum : (∑ l ∈ s.prodPrimes.divisors,
      if d ∣ l ∧ l ≤ z then s.selbergTerms l else 0) = 0 := by
    apply sum_eq_zero
    intro l hl
    apply if_neg
    intro h
    exact hd ⟨h.1.trans (dvd_of_mem_divisors hl),
      (Nat.le_of_dvd (pos_of_mem_divisors hl) h.1).trans h.2⟩
  simp [weights, hsum]

theorem nu_mul_weights (z d : ℕ) (hd : d ∣ s.prodPrimes) :
    s.nu d * weights s z d = (mass s z)⁻¹ * (μ d : ℝ) *
      ∑ l ∈ s.prodPrimes.divisors, if d ∣ l ∧ l ≤ z then s.selbergTerms l else 0 := by
  unfold weights
  have h := s.nu_ne_zero hd
  field_simp

theorem diagonal (z l : ℕ) (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * weights s z d else 0) =
      if l ≤ z then s.selbergTerms l * (μ l : ℝ) * (mass s z)⁻¹ else 0 := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ k ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ k ∧ k ≤ z then
          s.selbergTerms k * (mass s z)⁻¹ * (μ d : ℝ) else 0 := by
      apply sum_congr rfl
      intro d hd
      rw [nu_mul_weights s z d (dvd_of_mem_divisors hd)]
      simp only [mul_sum, ite_sum_zero]
      apply sum_congr rfl
      intro k _
      by_cases h₁ : l ∣ d <;> by_cases h₂ : d ∣ k ∧ k ≤ z <;>
        simp [h₁, h₂, mul_comm, mul_left_comm, mul_assoc]
    _ = ∑ k ∈ s.prodPrimes.divisors, if k ≤ z then
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
          s.selbergTerms k * (mass s z)⁻¹ else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      simp only [sum_mul, ite_sum_zero]
      apply sum_congr rfl
      intro d _
      by_cases h₁ : l ∣ d <;> by_cases h₂ : d ∣ k <;> by_cases h₃ : k ≤ z <;>
        simp [h₁, h₂, h₃, mul_comm, mul_left_comm]
    _ = ∑ k ∈ s.prodPrimes.divisors, if k = l then
        (if l ≤ z then s.selbergTerms l * (μ l : ℝ) * (mass s z)⁻¹ else 0)
        else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [moebius_between s.prodPrimes_squarefree l k (dvd_of_mem_divisors hk)]
      by_cases h : k = l
      · subst k
        simp [mul_comm]
      · simp [h, Ne.symm h]
    _ = _ := by simp [hl]

/-- The main quadratic value is proved, not an assumption on the weights. -/
theorem mainSum_weights (z : ℕ) (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (weights s z)) = (mass s z)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _ = ∑ l ∈ s.prodPrimes.divisors,
        if l ≤ z then s.selbergTerms l * ((mass s z)⁻¹) ^ 2 else 0 := by
      apply sum_congr rfl
      intro l hl
      rw [diagonal s z l hl]
      have hg := (s.selbergTerms_pos (dvd_of_mem_divisors hl)).ne'
      have hm : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hl)
      split_ifs
      · rw [mul_pow, mul_pow, hm]
        field_simp
      · simp
    _ = mass s z * ((mass s z)⁻¹) ^ 2 := by
      simp only [mass, sum_mul, ite_mul, zero_mul]
    _ = _ := by
      have h := (mass_pos s z hz).ne'
      field_simp

/-- The usual lcm-kernel expression of Mathlib's main sum. -/
theorem mainSum_eq_lcm (w : ℕ → ℝ) :
    s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
        w d * w e * s.nu (Nat.lcm d e) := by
  rw [s.mainSum_lambdaSquared_eq_sum_sum_mul]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e _
  rw [s.nu_mult.map_lcm (s.nu_ne_zero
    ((Nat.gcd_dvd_left d e).trans (dvd_of_mem_divisors hd)))]
  ring

/-- Möbius inversion recovers the normalization from the diagonal coordinates. -/
theorem normalization_identity (w : ℕ → ℝ) :
    (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) *
      ∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0) = w 1 := by
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        (∑ l ∈ s.prodPrimes.divisors, if l ∣ d then (μ l : ℝ) else 0) *
          (s.nu d * w d) := by simp only [sum_mul, ite_mul, zero_mul]
    _ = ∑ d ∈ s.prodPrimes.divisors, if d = 1 then w 1 else 0 := by
      apply sum_congr rfl
      intro d hd
      have h := moebius_between s.prodPrimes_squarefree 1 d (dvd_of_mem_divisors hd)
      simp only [one_dvd, true_and, moebius_apply_one, Int.cast_one] at h
      rw [h]
      by_cases h₁ : d = 1
      · simp [h₁, s.nu_mult.map_one]
      · simp [h₁, Ne.symm h₁]
    _ = _ := by simp [one_mem_divisors.mpr s.prodPrimes_ne_zero]

/-- Optimality of the finite main term among all normalized weights at this cutoff. -/
theorem mainSum_ge (z : ℕ) (hz : 1 ≤ z) (w : ℕ → ℝ) (hw₁ : w 1 = 1)
    (hw : ∀ d, z < d → w d = 0) :
    1 / mass s z ≤ s.mainSum (BoundingSieve.lambdaSquared w) := by
  let Y (l : ℕ) : ℝ :=
    ∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * w d else 0
  have hY (l : ℕ) (hl : z < l) : Y l = 0 := by
    apply sum_eq_zero
    intro d hd
    by_cases hld : l ∣ d
    · have hzd := hl.trans_le (Nat.le_of_dvd (pos_of_mem_divisors hd) hld)
      simp [hld, hw d hzd]
    · simp [hld]
  have hnorm : (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * Y l) = 1 := by
    rw [show (∑ l ∈ s.prodPrimes.divisors, (μ l : ℝ) * Y l) = w 1 from
      normalization_identity s w, hw₁]
  have hmain : s.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ * (Y l)^2 :=
    s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w
  have hC := sum_sq_le_sum_mul_sum_of_sq_le_mul s.prodPrimes.divisors
    (f := fun l => if l ≤ z then s.selbergTerms l else 0)
    (g := fun l => (s.selbergTerms l)⁻¹ * (Y l)^2)
    (r := fun l => (μ l : ℝ) * Y l)
    (fun l hl => by
      split_ifs
      · exact (s.selbergTerms_pos (dvd_of_mem_divisors hl)).le
      · exact le_rfl)
    (fun l hl => mul_nonneg (inv_nonneg.mpr
      (s.selbergTerms_pos (dvd_of_mem_divisors hl)).le) (sq_nonneg _))
    (fun l hl => by
      apply le_of_eq
      have hg := (s.selbergTerms_pos (dvd_of_mem_divisors hl)).ne'
      have hm : (μ l : ℝ)^2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hl)
      by_cases h : l ≤ z
      · rw [if_pos h, mul_pow, hm, one_mul, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
      · simp [h, hY l (Nat.lt_of_not_ge h)])
  rw [hnorm, one_pow, ← hmain] at hC
  apply (div_le_iff₀ (mass_pos s z hz)).mpr
  simpa only [mass, mul_comm] using hC

end FiniteSelberg

/-! Specialization to `n * (a*n+1)`. -/

open PrimePairCertificate

/-- The local root count, viewed as a real number. -/
def rho (a p : ℕ) : ℝ := if p ∣ a then 1 else 2

/-- The actual root density, including the zero-modulus convention. -/
def density (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (rootCount a d : ℝ) / d, by simp⟩

theorem density_multiplicative (a : ℕ) : (density a).IsMultiplicative := by
  constructor
  · simp [density, rootCount, pairPolynomial]
  · intro m n h
    change (rootCount a (m * n) : ℝ) / (m * n : ℕ) =
      ((rootCount a m : ℝ) / m) * ((rootCount a n : ℝ) / n)
    have heq := (rootCounts_multiplicative a).map_mul_of_coprime h
    change rootCount a (m * n) = rootCount a m * rootCount a n at heq
    rw [heq]
    push_cast
    ring

theorem density_prime (a p : ℕ) (hp : p.Prime) :
    density a p = rho a p / p := by
  change (rootCount a p : ℝ) / p = _
  rw [rootCount_prime a p hp]
  by_cases h : p ∣ a <;> simp [rho, h]

theorem rho_pos (a p : ℕ) : 0 < rho a p := by
  unfold rho
  split_ifs <;> norm_num

theorem rho_lt_prime (a p : ℕ) (ha : Even a) (hp : p.Prime) : rho a p < p := by
  by_cases h : p ∣ a
  · simpa [rho, h] using (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  · have h₂ : p ≠ 2 := by
      rintro rfl
      exact h (even_iff_two_dvd.mp ha)
    have hp₂ : 2 < p := by have := hp.two_le; omega
    simpa [rho, h] using (show (2 : ℝ) < p by exact_mod_cast hp₂)

/-- An algebraic sieve datum: the empty support is intentional. All counting
information comes from `primePairCount_le_certificate`, not this dummy support. -/
def pairSieve (a z : ℕ) (ha : Even a) : BoundingSieve where
  support := ∅
  prodPrimes := primorial z
  prodPrimes_squarefree := squarefree_primorial z
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := density a
  nu_mult := density_multiplicative a
  nu_pos_of_prime := by
    intro p hp _
    rw [density_prime a p hp]
    exact div_pos (rho_pos a p) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    rw [density_prime a p hp]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (rho_lt_prime a p ha hp)

/-- The permitted squarefree divisors at the cutoff. -/
def D (z : ℕ) : Finset ℕ := (primorial z).divisors.filter (· ≤ z)

/-- The squarefree Euler factor product. It is only used on squarefree `d`. -/
def g (a d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, rho a p / ((p : ℝ) - rho a p)

/-- Explicit finite Selberg denominator. -/
def G (a z : ℕ) : ℝ := ∑ d ∈ D z, g a d

theorem mem_D (z d : ℕ) : d ∈ D z ↔ Squarefree d ∧ d ≤ z := by
  simp only [D, mem_filter, mem_divisors, primorial_ne_zero, ne_eq, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hd, hdz⟩
    exact ⟨(squarefree_primorial z).squarefree_of_dvd hd, hdz⟩
  · rintro ⟨hd, hdz⟩
    exact ⟨hd.dvd_primorial.trans (primorial_dvd_primorial hdz), hdz⟩

theorem D_subset_Icc (z : ℕ) : D z ⊆ Icc 1 z := by
  intro d hd
  obtain ⟨hds, hdz⟩ := (mem_D z d).mp hd
  exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hds.ne_zero, hdz⟩

theorem one_mem_D (z : ℕ) (hz : 1 ≤ z) : 1 ∈ D z :=
  (mem_D z 1).mpr ⟨squarefree_one, hz⟩

/-- This is exactly the sum over squarefree positive integers at most `z`. -/
theorem G_eq_sum_squarefree (a z : ℕ) :
    G a z = ∑ d ∈ (Icc 1 z).filter Squarefree,
      ∏ p ∈ d.primeFactors, rho a p / ((p : ℝ) - rho a p) := by
  have hD : D z = (Icc 1 z).filter Squarefree := by
    ext d
    simp only [mem_D, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hs, hz⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hs.ne_zero, hz⟩, hs⟩
    · tauto
  simp only [G, hD, g]

theorem selbergTerms_eq_g (a z d : ℕ) (ha : Even a) (hd : d ∣ primorial z) :
    (pairSieve a z ha).selbergTerms d = g a d := by
  rw [BoundingSieve.selbergTerms_apply,
    ← BoundingSieve.prod_primeFactors_nu (s := pairSieve a z ha) hd, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  change density a p * (1 - density a p)⁻¹ = rho a p / ((p : ℝ) - rho a p)
  have hp' := prime_of_mem_primeFactors hp
  rw [density_prime a p hp']
  have hpn : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  have hr : (p : ℝ) - rho a p ≠ 0 := (sub_pos.mpr (rho_lt_prime a p ha hp')).ne'
  field_simp

theorem mass_eq_G (a z : ℕ) (ha : Even a) : FiniteSelberg.mass (pairSieve a z ha) z = G a z := by
  unfold FiniteSelberg.mass G D
  rw [sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [selbergTerms_eq_g a z d ha (dvd_of_mem_divisors hd)]

theorem G_pos (a z : ℕ) (ha : Even a) (hz : 1 ≤ z) : 0 < G a z := by
  rw [← mass_eq_G a z ha]
  exact FiniteSelberg.mass_pos _ z hz

/-- Explicit optimal weights in divisor-sum form:
`w d = μ(d)/(ν(d) G) * ∑_{l ∈ D, d ∣ l} g(l)`.
This is the Möbius-inverted form of the usual coprime-sum Selberg formula. -/
def optimalWeights (a z d : ℕ) : ℝ :=
  (density a d)⁻¹ * (μ d : ℝ) * (G a z)⁻¹ * ∑ l ∈ D z, if d ∣ l then g a l else 0

theorem weights_eq_optimalWeights (a z : ℕ) (ha : Even a) :
    FiniteSelberg.weights (pairSieve a z ha) z = optimalWeights a z := by
  funext d
  unfold FiniteSelberg.weights optimalWeights
  rw [mass_eq_G a z ha]
  congr 1
  simp only [D, sum_filter]
  apply sum_congr rfl
  intro l hl
  rw [selbergTerms_eq_g a z l ha (dvd_of_mem_divisors hl)]
  by_cases h₁ : d ∣ l <;> by_cases h₂ : l ≤ z <;> simp [h₁, h₂]

theorem optimalWeights_one (a z : ℕ) (ha : Even a) (hz : 1 ≤ z) :
    optimalWeights a z 1 = 1 := by
  rw [← weights_eq_optimalWeights a z ha]
  exact FiniteSelberg.weights_one _ z hz

theorem optimalWeights_support (a z d : ℕ) (hd : d ∉ D z) : optimalWeights a z d = 0 := by
  have hsum : (∑ l ∈ D z, if d ∣ l then g a l else 0) = 0 := by
    apply sum_eq_zero
    intro l hl
    apply if_neg
    intro h
    obtain ⟨hs, hz⟩ := (mem_D z l).mp hl
    exact hd ((mem_D z d).mpr ⟨hs.squarefree_of_dvd h,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) h).trans hz⟩)
  simp [optimalWeights, hsum]

/-- Identifies the certificate's exact root-count quadratic form with Mathlib's
Selberg main sum. This bridge uses the actual CRT density, not a hypothesis. -/
theorem quadraticForm_eq_mainSum (a z : ℕ) (ha : Even a) (w : ℕ → ℝ)
    (hw : ∀ d, d ∉ D z → w d = 0) :
    quadraticForm a (D z) w = (pairSieve a z ha).mainSum (BoundingSieve.lambdaSquared w) := by
  rw [FiniteSelberg.mainSum_eq_lcm]
  change (∑ d ∈ D z, ∑ e ∈ D z, w d * w e * density a (Nat.lcm d e)) =
    ∑ d ∈ (primorial z).divisors, ∑ e ∈ (primorial z).divisors,
      w d * w e * density a (Nat.lcm d e)
  have hsub : D z ⊆ (primorial z).divisors := filter_subset _ _
  symm
  calc
    _ = ∑ d ∈ D z, ∑ e ∈ (primorial z).divisors,
        w d * w e * density a (Nat.lcm d e) := by
      symm
      apply sum_subset hsub
      intro d _ hd
      simp [hw d hd]
    _ = _ := by
      apply sum_congr rfl
      intro d _
      symm
      apply sum_subset hsub
      intro e _ he
      simp [hw e he]

/-- Exact optimal main term for the explicitly constructed finite weights. -/
theorem quadraticForm_optimalWeights (a z : ℕ) (ha : Even a) (hz : 1 ≤ z) :
    quadraticForm a (D z) (optimalWeights a z) = 1 / G a z := by
  rw [quadraticForm_eq_mainSum a z ha _ (optimalWeights_support a z),
    ← weights_eq_optimalWeights a z ha, FiniteSelberg.mainSum_weights _ z hz,
    mass_eq_G a z ha, one_div]

/-- Sharp finite main term, retaining the exact finite error majorant.
No logarithmic estimate, asymptotic, or conclusion about `OriginalErdos821` is asserted. -/
theorem primePairCount_le_optimal (a N z : ℕ) (ha : Even a) (ha₂ : 2 ≤ a) (hz : 2 ≤ z) :
    (primePairCount a N : ℝ) ≤ (z : ℝ) + (N : ℝ) / G a z +
      errorForm a (D z) (optimalWeights a z) := by
  have hz₁ : 1 ≤ z := by omega
  have h := primePairCount_le_certificate a N z (D z) (optimalWeights a z)
    (by omega) (D_subset_Icc z) (one_mem_D z hz₁) (optimalWeights_one a z ha hz₁)
  rw [quadraticForm_optimalWeights a z ha hz₁, one_div, ← div_eq_mul_inv] at h
  exact h

/-- The denominator is optimal for this finite quadratic problem, not merely
an attained value. Values of `w` outside `D z` are immaterial. -/
theorem one_div_G_le_quadraticForm (a z : ℕ) (ha : Even a) (hz : 1 ≤ z)
    (w : ℕ → ℝ) (hw₁ : w 1 = 1) : 1 / G a z ≤ quadraticForm a (D z) w := by
  let v : ℕ → ℝ := fun d => if d ∈ D z then w d else 0
  have hv : ∀ d, d ∉ D z → v d = 0 := by
    intro d hd
    simp [v, hd]
  have hv₁ : v 1 = 1 := by simp [v, one_mem_D z hz, hw₁]
  have hvz : ∀ d, z < d → v d = 0 := by
    intro d hd
    apply hv
    intro h
    exact (not_le_of_gt hd) ((mem_D z d).mp h).2
  have heq : quadraticForm a (D z) v = quadraticForm a (D z) w := by
    unfold quadraticForm
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he
    simp [v, hd, he]
  calc
    1 / G a z ≤ (pairSieve a z ha).mainSum (BoundingSieve.lambdaSquared v) := by
      rw [← mass_eq_G a z ha]
      exact FiniteSelberg.mainSum_ge _ z hz v hv₁ hvz
    _ = quadraticForm a (D z) w :=
      (quadraticForm_eq_mainSum a z ha v hv).symm.trans heq

theorem optimalWeights_minimizes (a z : ℕ) (ha : Even a) (hz : 1 ≤ z)
    (w : ℕ → ℝ) (hw₁ : w 1 = 1) :
    quadraticForm a (D z) (optimalWeights a z) ≤ quadraticForm a (D z) w := by
  rw [quadraticForm_optimalWeights a z ha hz]
  exact one_div_G_le_quadraticForm a z ha hz w hw₁

end Erdos821.OptimalPrimePair
