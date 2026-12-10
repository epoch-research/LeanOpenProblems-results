/-
Portions adapted from TauCeti/NumberTheory/ArithmeticDirichletSeries/{Convolution,Moebius}.
Copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0 license. Adaptations here use real coefficients and Mathlib 4.33.1.
-/
import Submission.Root975Mean

/-!
# The local ideal-theoretic input for `Root975Mean`

This file proves multiplicativity and the finite positive local inverse factors
for the coefficients counting **all** nonzero integral ideals.  It imports no
TauCeti modules. The finite ideal-convolution reindexing and Möbius divisor-sum
argument are adapted, over `ℝ`, from TauCeti's `Convolution` and `Moebius`
(2026, Apache 2.0). No analytic root-count mean is assumed.

## Main declarations

* `idealNormCoeff_isMultiplicative` and
  `idealNormCoeff_dirichletInverse_isMultiplicative`.
* `idealNormCoeff_dirichletInverse_prime_pow_eq_coeff_prod`: the coefficient
  identity for the finite polynomial `∏ (1 - X^inertiaDeg)`.
* `idealNormCoeff_dirichletInverse_prime_pow_eq_zero` and
  `abs_idealNormCoeff_dirichletInverse_prime_pow_le`: cutoff `[K:ℚ]` and bound
  `2^[K:ℚ]`, at every rational prime, including ramified primes.
* `idealNormCoeff_dirichletInverse_local_hasSum` and
  `idealNormCoeff_dirichletInverse_local_pos`: the weighted series converges
  to `∏ (1 - 1/Norm(P)) > 0`.

The support proof uses squarefreeness and `Norm (p) = p^[K:ℚ]`, rather than
assuming a ramification identity. It also proves the sum-of-inertia-degrees
bound as `IdealLocal.sum_inertiaDeg_primesAbove_le`.

This closes the ideal-theoretic input only. It does not assert the global
summability or positivity of the root correction, or a general root-count mean.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped NumberField nonZeroDivisors

namespace Root975Mean
namespace IdealLocal

variable (K : Type*) [Field K] [NumberField K]

/-- Norm transport for real-valued functions on nonzero ideals. -/
def normSum (f : (Ideal (𝓞 K))⁰ → ℝ) : ArithmeticFunction ℝ where
  toFun n := ∑ I ∈ normFiber K n, f I
  map_zero' := by simp

@[simp] theorem normSum_apply (f : (Ideal (𝓞 K))⁰ → ℝ) (n : ℕ) :
    normSum K f n = ∑ I ∈ normFiber K n, f I := rfl

@[simp] theorem normSum_one : normSum K (fun _ => 1) = idealNormCoeff K := by
  ext n
  simp

/-- Coprime norms force relative primality of ideals. -/
theorem isRelPrime_of_coprime_norm {A B : Ideal (𝓞 K)}
    (h : (Ideal.absNorm A).Coprime (Ideal.absNorm B)) : IsRelPrime A B := by
  intro D hDA hDB
  apply Ideal.isUnit_iff.mpr
  apply Ideal.absNorm_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes h (map_dvd Ideal.absNorm hDA) (map_dvd Ideal.absNorm hDB)

/-- An ideal with norm `m*n`, for coprime `m,n`, splits with exactly those norms. -/
theorem exists_norm_split {m n : ℕ} (h : m.Coprime n)
    (A : (Ideal (𝓞 K))⁰) (hA : Ideal.absNorm (A : Ideal (𝓞 K)) = m * n) :
    ∃ B C : (Ideal (𝓞 K))⁰,
      Ideal.absNorm (B : Ideal (𝓞 K)) = m ∧
      Ideal.absNorm (C : Ideal (𝓞 K)) = n ∧ B * C = A := by
  have hdiv : (A : Ideal (𝓞 K)) ∣
      Ideal.span {(m : 𝓞 K)} * Ideal.span {(n : 𝓞 K)} := by
    rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, ← hA,
      Ideal.dvd_iff_le]
    exact Ideal.span_singleton_absNorm_le _
  obtain ⟨B, C, hB, hC, hBC⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have hB0 : B ≠ 0 := by intro hz; simp [hz] at hBC; exact nonZeroDivisors.coe_ne_zero A hBC
  have hC0 : C ≠ 0 := by intro hz; simp [hz] at hBC; exact nonZeroDivisors.coe_ne_zero A hBC
  have hBN : Ideal.absNorm B ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    simpa only [Ideal.absNorm_span_natCast] using map_dvd Ideal.absNorm hB
  have hCN : Ideal.absNorm C ∣ n ^ Module.finrank ℤ (𝓞 K) := by
    simpa only [Ideal.absNorm_span_natCast] using map_dvd Ideal.absNorm hC
  have hmul : Ideal.absNorm B * Ideal.absNorm C = m * n := by
    rw [← map_mul, ← hBC, hA]
  have hmC : m.Coprime (Ideal.absNorm C) := (h.pow_right _).of_dvd_right hCN
  have hnB : n.Coprime (Ideal.absNorm B) := (h.symm.pow_right _).of_dvd_right hBN
  have hBm : Ideal.absNorm B = m := Nat.dvd_antisymm
    (hnB.symm.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right _ _))
    (hmC.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_right _ _))
  have hCn : Ideal.absNorm C = n := Nat.dvd_antisymm
    (hmC.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left _ _))
    (hnB.dvd_of_dvd_mul_left (hmul.symm ▸ dvd_mul_left _ _))
  exact ⟨⟨B, mem_nonZeroDivisors_of_ne_zero hB0⟩,
    ⟨C, mem_nonZeroDivisors_of_ne_zero hC0⟩, hBm, hCn, Subtype.ext hBC.symm⟩

/-- Multiplication is injective on a product of coprime norm fibers. -/
theorem norm_mul_inj {m n : ℕ} (h : m.Coprime n)
    {B C D E : (Ideal (𝓞 K))⁰}
    (hB : Ideal.absNorm (B : Ideal (𝓞 K)) = m)
    (hC : Ideal.absNorm (C : Ideal (𝓞 K)) = n)
    (hD : Ideal.absNorm (D : Ideal (𝓞 K)) = m)
    (hE : Ideal.absNorm (E : Ideal (𝓞 K)) = n)
    (heq : B * C = D * E) : B = D ∧ C = E := by
  have heq' : (B : Ideal (𝓞 K)) * C = (D : Ideal (𝓞 K)) * E := congrArg Subtype.val heq
  have hBE : IsRelPrime (B : Ideal (𝓞 K)) E :=
    isRelPrime_of_coprime_norm K (by simpa [hB, hE] using h)
  have hDC : IsRelPrime (D : Ideal (𝓞 K)) C :=
    isRelPrime_of_coprime_norm K (by simpa [hD, hC] using h)
  have hBD : B = D := Subtype.ext (dvd_antisymm
    (hBE.dvd_of_dvd_mul_right (heq' ▸ dvd_mul_right _ _))
    (hDC.dvd_of_dvd_mul_right (heq'.symm ▸ dvd_mul_right _ _)))
  exact ⟨hBD, mul_left_cancel (hBD ▸ heq)⟩

/-- Norm transport preserves coprime multiplicativity. -/
theorem normSum_isMultiplicative (f : (Ideal (𝓞 K))⁰ → ℝ) (h1 : f 1 = 1)
    (hf : ∀ A B : (Ideal (𝓞 K))⁰, IsRelPrime (A : Ideal (𝓞 K)) (B : Ideal (𝓞 K)) →
      f (A * B) = f A * f B) : (normSum K f).IsMultiplicative := by
  classical
  refine ⟨by simp [h1], fun {m n} h => ?_⟩
  simp only [normSum_apply, sum_mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun BC : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ => BC.1 * BC.2)
    ?_ ?_ ?_ ?_
  · rintro ⟨B,C⟩ hBC
    simp only [mem_product, mem_normFiber] at hBC ⊢
    simp [map_mul, hBC.1, hBC.2]
  · rintro ⟨B,C⟩ hBC ⟨D,E⟩ hDE heq
    simp only [mem_coe, mem_product, mem_normFiber] at hBC hDE
    exact Prod.ext (norm_mul_inj K h hBC.1 hBC.2 hDE.1 hDE.2 heq).1
      (norm_mul_inj K h hBC.1 hBC.2 hDE.1 hDE.2 heq).2
  · intro A hA
    obtain ⟨B,C,hB,hC,hBC⟩ := exists_norm_split K h A ((mem_normFiber K).mp hA)
    exact ⟨(B,C), by simp [hB,hC], hBC⟩
  · rintro ⟨B,C⟩ hBC
    simp only [mem_product, mem_normFiber] at hBC
    exact (hf B C (isRelPrime_of_coprime_norm K (by simpa [hBC.1,hBC.2] using h))).symm

/-- The real norm transport of the ideal Möbius function. -/
def mobiusCoeff : ArithmeticFunction ℝ :=
  normSum K (fun A => (UniqueFactorizationMonoid.moebius (A : Ideal (𝓞 K)) : ℝ))

theorem mobiusCoeff_isMultiplicative : (mobiusCoeff K).IsMultiplicative := by
  apply normSum_isMultiplicative
  · change (UniqueFactorizationMonoid.moebius (1 : Ideal (𝓞 K)) : ℝ) = 1
    rw [UniqueFactorizationMonoid.moebius_one, Int.cast_one]
  · intro A B h
    simp [h.moebius_mul]

open UniqueFactorizationMonoid

/-- The distinct prime ideal factors of an ideal. -/
def primeFactors (A : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (normalizedFactors A).toFinset

@[simp] theorem mem_primeFactors {A P : Ideal (𝓞 K)} :
    P ∈ primeFactors K A ↔ P ∈ normalizedFactors A := Multiset.mem_toFinset

theorem primeFactors_prod_of_squarefree {A : Ideal (𝓞 K)} (hA : A ≠ 0)
    (hs : Squarefree A) : (primeFactors K A).prod id = A := by
  rw [primeFactors, Finset.prod_eq_multiset_prod, Multiset.map_id, Multiset.toFinset_val,
    ((squarefree_iff_nodup_normalizedFactors hA).mp hs).dedup]
  exact associated_iff_eq.mp (prod_normalizedFactors hA)

theorem subset_factors {A : Ideal (𝓞 K)} {S : Finset (Ideal (𝓞 K))}
    (hS : S ⊆ primeFactors K A) : S.val ⊆ normalizedFactors A := by
  intro P hP
  exact (mem_primeFactors K).mp (hS hP)

theorem subset_prod_ne_zero {A : Ideal (𝓞 K)} {S : Finset (Ideal (𝓞 K))}
    (hS : S ⊆ primeFactors K A) : S.prod id ≠ 0 := by
  simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id] using
    prod_ne_zero_of_subset_normalizedFactors (subset_factors K hS)

theorem normalizedFactors_subset_prod {A : Ideal (𝓞 K)} {S : Finset (Ideal (𝓞 K))}
    (hS : S ⊆ primeFactors K A) : normalizedFactors (S.prod id) = S.val := by
  simpa only [Finset.prod_eq_multiset_prod, Multiset.map_id] using
    normalizedFactors_prod_eq_self_of_subset (subset_factors K hS)

theorem subset_prod_dvd {A : Ideal (𝓞 K)} (hA : A ≠ 0)
    {S : Finset (Ideal (𝓞 K))} (hS : S ⊆ primeFactors K A) : S.prod id ∣ A := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id]
  exact (Multiset.prod_dvd_prod_of_le ((Multiset.le_iff_subset S.nodup).mpr
    (subset_factors K hS))).trans (prod_normalizedFactors hA).dvd

theorem squarefree_subset_prod {A : Ideal (𝓞 K)} {S : Finset (Ideal (𝓞 K))}
    (hS : S ⊆ primeFactors K A) : Squarefree (S.prod id) := by
  apply (squarefree_iff_nodup_normalizedFactors (subset_prod_ne_zero K hS)).mpr
  rw [normalizedFactors_subset_prod K hS]
  exact S.nodup

theorem primeFactors_subset_of_dvd {A B : Ideal (𝓞 K)} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : A ∣ B) : primeFactors K A ⊆ primeFactors K B := by
  exact Multiset.toFinset_subset.mpr (Multiset.subset_of_le
    ((dvd_iff_normalizedFactors_le_normalizedFactors hA hB).mp h))

/-- The finite set of factorizations of a nonzero ideal. -/
def antidiagonal (A : (Ideal (𝓞 K))⁰) :
    Finset ((Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰) := by
  have hfin : Fintype {I : Ideal (𝓞 K) // I ∣ (A : Ideal (𝓞 K))} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd _ (nonZeroDivisors.coe_ne_zero A)
  have hdvd : {I : Ideal (𝓞 K) | I ∣ (A : Ideal (𝓞 K))}.Finite :=
    Set.Finite.ofFinset
      (Finset.univ.image (Subtype.val : {I : Ideal (𝓞 K) // I ∣ (A : Ideal (𝓞 K))} → _))
      (by simp)
  have hfinite : {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ | p.1 * p.2 = A}.Finite := by
    refine Set.Finite.of_finite_image (f := fun p => ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
      (hdvd.subset ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.2 : Ideal (𝓞 K)), by simpa using congrArg Subtype.val hp.symm⟩
    · rintro p hp q hq hpq
      have h1 : p.1 = q.1 := Subtype.ext hpq
      have h2 : p.2 = q.2 := by
        refine mul_left_cancel (a := p.1) ?_
        rw [hp, ← hq, h1]
      exact Prod.ext h1 h2
  exact hfinite.toFinset

@[simp] theorem mem_antidiagonal {A : (Ideal (𝓞 K))⁰}
    {q : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰} : q ∈ antidiagonal K A ↔ q.1 * q.2 = A := by
  simp [antidiagonal]

theorem fst_dvd_of_mem_antidiagonal {A : (Ideal (𝓞 K))⁰}
    {q : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰} (hq : q ∈ antidiagonal K A) :
    (q.1 : Ideal (𝓞 K)) ∣ (A : Ideal (𝓞 K)) :=
  ⟨(q.2 : Ideal (𝓞 K)), congrArg Subtype.val ((mem_antidiagonal K).mp hq).symm⟩

/-- The squarefree divisors are enumerated by subsets of the distinct prime factors.
The weight `F` is arbitrary; this includes the Möbius divisor sum and local Euler factors. -/
theorem sum_moebius_mul (A : (Ideal (𝓞 K))⁰) (F : Ideal (𝓞 K) → ℝ) :
    ∑ q ∈ antidiagonal K A,
      (moebius (q.1 : Ideal (𝓞 K)) : ℝ) * F q.1 =
    ∑ S ∈ (primeFactors K (A : Ideal (𝓞 K))).powerset,
      (-1 : ℝ) ^ S.card * F (S.prod id) := by
  classical
  have hA0 : (A : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero A
  rw [← Finset.sum_filter_of_ne
    (p := fun q : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ => Squarefree (q.1 : Ideal (𝓞 K)))
    (fun q _ hq => by
      by_contra hs
      exact hq (by rw [moebius_of_not_squarefree hs, Int.cast_zero, zero_mul]))]
  refine Finset.sum_nbij (fun q => primeFactors K (q.1 : Ideal (𝓞 K))) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact Finset.mem_powerset.mpr (primeFactors_subset_of_dvd K
      (nonZeroDivisors.coe_ne_zero q.1) hA0 (fst_dvd_of_mem_antidiagonal K hq.1))
  · intro q hq r hr heq
    rw [Finset.mem_coe, Finset.mem_filter] at hq hr
    dsimp only at heq
    have h1 : q.1 = r.1 := Subtype.ext (by
      rw [← primeFactors_prod_of_squarefree K (nonZeroDivisors.coe_ne_zero q.1) hq.2,
        ← primeFactors_prod_of_squarefree K (nonZeroDivisors.coe_ne_zero r.1) hr.2, heq])
    have h2 : q.2 = r.2 := by
      refine mul_left_cancel (a := q.1) ?_
      rw [(mem_antidiagonal K).mp hq.1, ← (mem_antidiagonal K).mp hr.1, h1]
    exact Prod.ext h1 h2
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset] at hS
    obtain ⟨C, hC⟩ := subset_prod_dvd K hA0 hS
    have hC0 : C ≠ 0 := by rintro rfl; simp only [mul_zero] at hC; exact hA0 hC
    refine ⟨(⟨S.prod id, mem_nonZeroDivisors_of_ne_zero (subset_prod_ne_zero K hS)⟩,
      ⟨C, mem_nonZeroDivisors_of_ne_zero hC0⟩), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨(mem_antidiagonal K).mpr (Subtype.ext hC.symm), squarefree_subset_prod K hS⟩
    · dsimp [primeFactors]
      rw [normalizedFactors_subset_prod K hS, Finset.val_toFinset]
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hq0 := nonZeroDivisors.coe_ne_zero q.1
    rw [primeFactors_prod_of_squarefree K hq0 hq.2, hq.2.moebius_eq,
      factors_eq_normalizedFactors, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [primeFactors, Multiset.toFinset_card_of_nodup
      ((squarefree_iff_nodup_normalizedFactors hq0).mp hq.2)]

/-- Ideal Möbius cancellation, including the unit ideal. -/
theorem sum_moebius_antidiagonal (A : (Ideal (𝓞 K))⁰) :
    ∑ q ∈ antidiagonal K A, (moebius (q.1 : Ideal (𝓞 K)) : ℝ) =
      if A = 1 then 1 else 0 := by
  classical
  have h := sum_moebius_mul K A (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  by_cases hA : A = 1
  · subst A
    simp only [Submonoid.coe_one, primeFactors, normalizedFactors_one,
      Multiset.toFinset_zero, powerset_empty, sum_singleton, card_empty, pow_zero, ↓reduceIte]
  · rw [if_neg hA]
    have hne : (primeFactors K (A : Ideal (𝓞 K))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, primeFactors, Ne, Multiset.toFinset_eq_empty,
        normalizedFactors_eq_zero_iff (nonZeroDivisors.coe_ne_zero A), Ideal.isUnit_iff]
      exact fun h => hA (Subtype.ext (by simpa [Ideal.one_eq_top] using h))
    exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hne

/-- Finite norm fibers turn ideal convolution into Dirichlet convolution. -/
theorem normSum_convolution (f g : (Ideal (𝓞 K))⁰ → ℝ) :
    normSum K (fun A => ∑ q ∈ antidiagonal K A, f q.1 * g q.2) =
      normSum K f * normSum K g := by
  ext n
  rcases n with _ | n
  · simp
  simp only [normSum_apply, ArithmeticFunction.mul_apply, Finset.sum_mul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun ⟨A, q⟩ =>
      ⟨(Ideal.absNorm (q.1 : Ideal (𝓞 K)), Ideal.absNorm (q.2 : Ideal (𝓞 K))),
        ⟨q.1, q.2⟩⟩)
    (fun ⟨_d, ⟨B, C⟩⟩ => ⟨B * C, (B, C)⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_sigma, mem_normFiber, mem_antidiagonal,
      Nat.mem_divisorsAntidiagonal] <;>
    aesop (add simp [map_mul])

theorem normSum_delta : normSum K (fun A => if A = 1 then 1 else 0) = 1 := by
  classical
  ext n
  by_cases hn : n = 1
  · subst n; simp
  · simp only [normSum_apply, ArithmeticFunction.one_apply, hn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro I hI
    rw [if_neg]
    intro h1
    subst I
    exact hn (by simpa using ((mem_normFiber K).mp hI).symm)

theorem mobiusCoeff_mul_idealNormCoeff : mobiusCoeff K * idealNormCoeff K = 1 := by
  rw [mobiusCoeff, ← normSum_one, ← normSum_convolution]
  simp only [mul_one, sum_moebius_antidiagonal]
  exact normSum_delta K

/-- The canonical Dirichlet inverse is not an assumed local factor: it is the
norm transport of the ideal Möbius function. -/
theorem dirichletInverse_eq_mobiusCoeff :
    ArithmeticFunction.dirichletInverse (idealNormCoeff K) (idealNormCoeffOneInvertible K) =
      mobiusCoeff K := by
  symm
  calc
    mobiusCoeff K = mobiusCoeff K * 1 := (mul_one _).symm
    _ = mobiusCoeff K * (idealNormCoeff K *
        ArithmeticFunction.dirichletInverse (idealNormCoeff K) (idealNormCoeffOneInvertible K)) := by
      rw [ArithmeticFunction.self_mul_dirichletInverse]
    _ = _ := by rw [← mul_assoc, mobiusCoeff_mul_idealNormCoeff, one_mul]

/-! ## Rational-prime local factors, with ramification allowed -/

/-- The principal ideal generated by a rational integer. -/
def rationalIdeal (p : ℕ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}

theorem rationalIdeal_ne_zero {p : ℕ} (hp : p ≠ 0) : rationalIdeal K p ≠ 0 := by
  simpa only [rationalIdeal, Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot,
    Nat.cast_eq_zero] using hp

@[simp] theorem norm_rationalIdeal (p : ℕ) :
    Ideal.absNorm (rationalIdeal K p) = p ^ Module.finrank ℚ K := by
  rw [rationalIdeal, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]

/-- Distinct prime ideals dividing `(p)`. This definition includes ramified primes only once. -/
def primesAbove (p : ℕ) : Finset (Ideal (𝓞 K)) := primeFactors K (rationalIdeal K p)

/-- The factorization index set agrees with Mathlib's primes-over finset. -/
theorem primesAbove_eq_primesOverFinset (p : ℕ) :
    primesAbove K p = IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) := by
  unfold primesAbove primeFactors IsDedekindDomain.primesOverFinset
  rw [factors_eq_normalizedFactors]
  congr 2
  simp [rationalIdeal, Ideal.map_span]

theorem isPrime_and_liesOver_of_mem_primesAbove {p : ℕ} (hp : p.Prime)
    {P : Ideal (𝓞 K)} (hP : P ∈ primesAbove K p) :
    P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero] using hp.ne_zero
  have hpprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let : (Ideal.span {(p : ℤ)}).IsMaximal := hpprime.isMaximal hp0
  rw [primesAbove_eq_primesOverFinset] at hP
  exact (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mp hP

/-- The norm of a prime above `p` is `p` to its inertia degree. -/
theorem norm_eq_pow_inertiaDeg {p : ℕ} (hp : p.Prime)
    {P : Ideal (𝓞 K)} (hP : P ∈ primesAbove K p) :
    Ideal.absNorm P = p ^ P.inertiaDeg ℤ := by
  obtain ⟨hprime, hover⟩ := isPrime_and_liesOver_of_mem_primesAbove K hp hP
  let : P.IsPrime := hprime
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hover
  exact (Ideal.pow_inertiaDeg p P).symm

/-- The exponent in a squarefree product is the sum of its inertia degrees. -/
theorem norm_subset_prod_eq_pow_sum_inertiaDeg {p : ℕ} (hp : p.Prime)
    {S : Finset (Ideal (𝓞 K))} (hS : S ⊆ primesAbove K p) :
    Ideal.absNorm (S.prod id) = p ^ (∑ P ∈ S, P.inertiaDeg ℤ) := by
  rw [map_prod]
  calc
    (∏ P ∈ S, Ideal.absNorm (id P)) = ∏ P ∈ S, p ^ P.inertiaDeg ℤ :=
      Finset.prod_congr rfl (fun P hP => norm_eq_pow_inertiaDeg K hp (hS hP))
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

theorem mem_primesAbove {p : ℕ} (hp : p ≠ 0) {P : Ideal (𝓞 K)} :
    P ∈ primesAbove K p ↔ Prime P ∧ P ∣ rationalIdeal K p := by
  rw [primesAbove, mem_primeFactors, mem_normalizedFactors_iff (rationalIdeal_ne_zero K hp)]

/-- A squarefree ideal of prime-power norm divides `(p)`, not just a power of `(p)`.
This is the step that makes the inverse local factor finite even at ramified primes. -/
theorem squarefree_dvd_rationalIdeal {p k : ℕ} {I : Ideal (𝓞 K)}
    (hs : Squarefree I) (hN : Ideal.absNorm I = p ^ k) : I ∣ rationalIdeal K p := by
  apply (hs.dvd_pow_iff_dvd (Nat.succ_ne_zero k)).mp
  apply dvd_trans (b := rationalIdeal K p ^ k) ?_ (pow_dvd_pow _ (Nat.le_succ k))
  rw [rationalIdeal, Ideal.span_singleton_pow, ← Nat.cast_pow, ← hN, Ideal.dvd_iff_le]
  exact Ideal.span_singleton_absNorm_le I

/-- The degree cutoff follows from `Norm (p) = p^d`; no good-prime restriction is needed. -/
theorem squarefree_norm_pow_le_degree {p k : ℕ} (hp : p.Prime) {I : Ideal (𝓞 K)}
    (hs : Squarefree I) (hN : Ideal.absNorm I = p ^ k) : k ≤ Module.finrank ℚ K := by
  have h := map_dvd Ideal.absNorm (squarefree_dvd_rationalIdeal K hs hN)
  rw [hN, norm_rationalIdeal] at h
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h

theorem mobiusCoeff_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime)
    (hk : Module.finrank ℚ K < k) : mobiusCoeff K (p ^ k) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro I hI
  have hs : ¬ Squarefree (I : Ideal (𝓞 K)) := fun hs =>
    (Nat.not_le_of_gt hk) (squarefree_norm_pow_le_degree K hp hs ((mem_normFiber K).mp hI))
  rw [moebius_of_not_squarefree hs, Int.cast_zero]

theorem norm_subset_prod_eq_pow {p : ℕ} (hp : p.Prime)
    {S : Finset (Ideal (𝓞 K))} (hS : S ⊆ primesAbove K p) :
    ∃ k ≤ Module.finrank ℚ K, Ideal.absNorm (S.prod id) = p ^ k := by
  apply (Nat.dvd_prime_pow hp).mp
  rw [← norm_rationalIdeal K p]
  exact map_dvd Ideal.absNorm (subset_prod_dvd K (rationalIdeal_ne_zero K hp.ne_zero) hS)

theorem prime_le_norm {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)}
    (hP : P ∈ primesAbove K p) : p ≤ Ideal.absNorm P := by
  have hprime : Prime P := ((mem_primesAbove K hp.ne_zero).mp hP).1
  have hdiv := map_dvd Ideal.absNorm ((mem_primesAbove K hp.ne_zero).mp hP).2
  rw [norm_rationalIdeal] at hdiv
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact hprime.not_isUnit (Ideal.isUnit_iff.mpr hk)
  rw [hk]
  simpa only [pow_one] using (pow_le_pow_right₀ hp.one_lt.le (Nat.one_le_iff_ne_zero.mpr hk0))

/-- There are at most `[K:ℚ]` distinct prime ideals above a rational prime. -/
theorem card_primesAbove_le {p : ℕ} (hp : p.Prime) :
    (primesAbove K p).card ≤ Module.finrank ℚ K := by
  have hdiv := map_dvd Ideal.absNorm
    (subset_prod_dvd K (rationalIdeal_ne_zero K hp.ne_zero)
      (show primesAbove K p ⊆ primeFactors K (rationalIdeal K p) from Subset.rfl))
  rw [norm_rationalIdeal] at hdiv
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  calc
    p ^ (primesAbove K p).card = ∏ P ∈ primesAbove K p, p := by simp
    _ ≤ ∏ P ∈ primesAbove K p, Ideal.absNorm P :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun P hP => prime_le_norm K hp hP)
    _ = Ideal.absNorm ((primesAbove K p).prod id) := (map_prod Ideal.absNorm id _).symm
    _ ≤ p ^ Module.finrank ℚ K := Nat.le_of_dvd (pow_pos hp.pos _) hdiv

/-- The sum of inertia degrees is at most `[K:ℚ]`. The proof uses the divisor
of `(p)` formed by its distinct prime factors and `Norm (p) = p^[K:ℚ]`, so it
works with arbitrary ramification without assuming a fundamental identity. -/
theorem sum_inertiaDeg_primesAbove_le {p : ℕ} (hp : p.Prime) :
    (∑ P ∈ primesAbove K p, P.inertiaDeg ℤ) ≤ Module.finrank ℚ K := by
  have hdiv := map_dvd Ideal.absNorm
    (subset_prod_dvd K (rationalIdeal_ne_zero K hp.ne_zero)
      (show primesAbove K p ⊆ primeFactors K (rationalIdeal K p) from Subset.rfl))
  rw [norm_rationalIdeal, norm_subset_prod_eq_pow_sum_inertiaDeg K hp Subset.rfl] at hdiv
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdiv

/-- Explicit finite-factorization formula for every prime-power inverse coefficient. -/
theorem mobiusCoeff_prime_pow_eq_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mobiusCoeff K (p ^ k) =
      ∑ S ∈ (primesAbove K p).powerset,
        if Ideal.absNorm (S.prod id) = p ^ k then (-1 : ℝ) ^ S.card else 0 := by
  classical
  let A : (Ideal (𝓞 K))⁰ :=
    ⟨rationalIdeal K p, mem_nonZeroDivisors_of_ne_zero (rationalIdeal_ne_zero K hp.ne_zero)⟩
  have hnorm : ∀ q : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰,
      (moebius (q.1 : Ideal (𝓞 K)) : ℝ) *
        (if Ideal.absNorm (q.1 : Ideal (𝓞 K)) = p ^ k then 1 else 0) ≠ 0 →
      Ideal.absNorm (q.1 : Ideal (𝓞 K)) = p ^ k := by
    intro q hq
    by_contra hn
    simp [hn] at hq
  have heq :
      ∑ q ∈ antidiagonal K A, (moebius (q.1 : Ideal (𝓞 K)) : ℝ) *
        (if Ideal.absNorm (q.1 : Ideal (𝓞 K)) = p ^ k then 1 else 0) =
      mobiusCoeff K (p ^ k) := by
    change _ = ∑ I ∈ normFiber K (p ^ k), (moebius (I : Ideal (𝓞 K)) : ℝ)
    refine Finset.sum_bij_ne_zero (fun q _ _ => q.1) ?_ ?_ ?_ ?_
    · intro q _ hq
      exact (mem_normFiber K).mpr (hnorm q hq)
    · intro q hq _ r hr _ hqr
      apply Prod.ext hqr
      apply mul_left_cancel (a := q.1)
      rw [(mem_antidiagonal K).mp hq, ← (mem_antidiagonal K).mp hr, hqr]
    · intro I hI hI0
      have hs : Squarefree (I : Ideal (𝓞 K)) := by
        by_contra hs
        exact hI0 (by rw [moebius_of_not_squarefree hs, Int.cast_zero])
      have hNI := (mem_normFiber K).mp hI
      obtain ⟨C, hC⟩ := squarefree_dvd_rationalIdeal K hs hNI
      have hC0 : C ≠ 0 := by
        rintro rfl
        simp only [mul_zero] at hC
        exact rationalIdeal_ne_zero K hp.ne_zero hC
      refine ⟨(I, ⟨C, mem_nonZeroDivisors_of_ne_zero hC0⟩),
        (mem_antidiagonal K).mpr (Subtype.ext hC.symm), ?_, rfl⟩
      simpa only [hNI, ↓reduceIte, mul_one] using hI0
    · intro q _ hq
      simp [hnorm q hq]
  rw [← heq, sum_moebius_mul K A (fun I => if Ideal.absNorm I = p ^ k then 1 else 0)]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp

/-- The usual finite Euler polynomial, with the actual inertia degrees. -/
theorem mobiusCoeff_prime_pow_eq_coeff_prod {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mobiusCoeff K (p ^ k) =
      (∏ P ∈ primesAbove K p, (1 - Polynomial.X ^ P.inertiaDeg ℤ : Polynomial ℝ)).coeff k := by
  classical
  rw [mobiusCoeff_prime_pow_eq_sum K hp, Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro S hS
  rw [norm_subset_prod_eq_pow_sum_inertiaDeg K hp (mem_powerset.mp hS),
    Finset.prod_pow_eq_pow_sum]
  simp only [(Nat.pow_right_injective hp.two_le).eq_iff]
  have hC : (-1 : Polynomial ℝ) ^ S.card = Polynomial.C ((-1 : ℝ) ^ S.card) := by simp
  rw [hC, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- Uniform coefficient bound, including `k = 0` and all ramified primes. -/
theorem abs_mobiusCoeff_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |mobiusCoeff K (p ^ k)| ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  classical
  rw [mobiusCoeff_prime_pow_eq_sum K hp]
  calc
    _ ≤ ∑ S ∈ (primesAbove K p).powerset,
        |if Ideal.absNorm (S.prod id) = p ^ k then (-1 : ℝ) ^ S.card else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (primesAbove K p).powerset, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro S _
      split_ifs <;> simp
    _ = (2 : ℝ) ^ (primesAbove K p).card := by simp
    _ ≤ (2 : ℝ) ^ Module.finrank ℚ K :=
      pow_le_pow_right₀ (by norm_num) (card_primesAbove_le K hp)

/-- The local inverse series is absolutely summable because it has finite support. -/
theorem summable_abs_mobiusCoeff_local {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => |mobiusCoeff K (p ^ k)| / (p : ℝ) ^ k) := by
  apply summable_of_ne_finset_zero (s := range (Module.finrank ℚ K + 1))
  intro k hk
  have hdk : Module.finrank ℚ K < k := by
    have := Nat.le_of_not_gt (show ¬ k < Module.finrank ℚ K + 1 from by simpa using hk)
    omega
  rw [mobiusCoeff_prime_pow_eq_zero K hp hdk, abs_zero, zero_div]

/-- **The exact positive local Euler factor.** The product is over all distinct
prime ideals dividing `(p)`; there is no exclusion of ramified primes. -/
theorem mobiusCoeff_local_eq_prod {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, mobiusCoeff K (p ^ k) / (p : ℝ) ^ k) =
      ∏ P ∈ primesAbove K p, (1 - 1 / (Ideal.absNorm P : ℝ)) := by
  classical
  rw [tsum_eq_sum (s := range (Module.finrank ℚ K + 1)) (fun k hk => by
    have hdk : Module.finrank ℚ K < k := by
      have := Nat.le_of_not_gt (show ¬ k < Module.finrank ℚ K + 1 from by simpa using hk)
      omega
    rw [mobiusCoeff_prime_pow_eq_zero K hp hdk, zero_div])]
  simp_rw [mobiusCoeff_prime_pow_eq_sum K hp, Finset.sum_div]
  rw [Finset.sum_comm, Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one]
  apply Finset.sum_congr rfl
  intro S hS
  obtain ⟨e, he, hN⟩ := norm_subset_prod_eq_pow K hp (mem_powerset.mp hS)
  rw [Finset.sum_eq_single_of_mem e (mem_range.mpr (Nat.lt_succ_of_le he))]
  · rw [hN, if_pos rfl]
    have hprod : (∏ P ∈ S, (1 : ℝ) / Ideal.absNorm P) =
        1 / (Ideal.absNorm (S.prod id) : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      congr 1
      rw [map_prod, Nat.cast_prod]
      rfl
    rw [hprod, hN, Nat.cast_pow]
    ring
  · intro k _ hke
    have hn : Ideal.absNorm (S.prod id) ≠ p ^ k := by
      intro hk
      exact hke ((Nat.pow_right_injective hp.two_le) (hk.symm.trans hN))
    rw [if_neg hn, zero_div]

theorem mobiusCoeff_local_pos {p : ℕ} (hp : p.Prime) :
    0 < ∑' k : ℕ, mobiusCoeff K (p ^ k) / (p : ℝ) ^ k := by
  rw [mobiusCoeff_local_eq_prod K hp]
  apply Finset.prod_pos
  intro P hP
  have hN : (1 : ℝ) < Ideal.absNorm P :=
    lt_of_lt_of_le (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hp.one_lt)
      (Nat.cast_le.mpr (prime_le_norm K hp hP))
  exact sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one hN)).mpr hN)

end IdealLocal

variable (K : Type*) [Field K] [NumberField K]

/-- The coefficient function counting all nonzero ideals is multiplicative. -/
theorem idealNormCoeff_isMultiplicative : (idealNormCoeff K).IsMultiplicative := by
  rw [← IdealLocal.normSum_one]
  exact IdealLocal.normSum_isMultiplicative K (fun _ => 1) rfl (by intros; simp)

/-- The Dirichlet inverse of the all-ideal counting coefficients is multiplicative. -/
theorem idealNormCoeff_dirichletInverse_isMultiplicative :
    (ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K)).IsMultiplicative := by
  rw [IdealLocal.dirichletInverse_eq_mobiusCoeff]
  exact IdealLocal.mobiusCoeff_isMultiplicative K

/-- The exact standard local inverse polynomial `∏_{P|p}(1 - X^f(P))`. -/
theorem idealNormCoeff_dirichletInverse_prime_pow_eq_coeff_prod {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k) =
      (∏ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        (1 - Polynomial.X ^ P.inertiaDeg ℤ : Polynomial ℝ)).coeff k := by
  rw [IdealLocal.dirichletInverse_eq_mobiusCoeff, IdealLocal.mobiusCoeff_prime_pow_eq_coeff_prod K hp,
    IdealLocal.primesAbove_eq_primesOverFinset]

/-- Uniform finite support of the ideal inverse at **every** rational prime. -/
theorem idealNormCoeff_dirichletInverse_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime)
    (hk : Module.finrank ℚ K < k) :
    ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k) = 0 := by
  rw [IdealLocal.dirichletInverse_eq_mobiusCoeff]
  exact IdealLocal.mobiusCoeff_prime_pow_eq_zero K hp hk

/-- The degree-only bound `2^[K:ℚ]` holds for all exponents, including zero. -/
theorem abs_idealNormCoeff_dirichletInverse_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k)| ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  rw [IdealLocal.dirichletInverse_eq_mobiusCoeff]
  exact IdealLocal.abs_mobiusCoeff_prime_pow_le K hp k

/-- Norm-form version of the uniform bound for analytic consumers. -/
theorem norm_idealNormCoeff_dirichletInverse_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k)‖ ≤ (2 : ℝ) ^ Module.finrank ℚ K := by
  simpa only [Real.norm_eq_abs] using abs_idealNormCoeff_dirichletInverse_prime_pow_le K hp k

/-- Absolute summability of the finite inverse local series. -/
theorem idealNormCoeff_dirichletInverse_local_abs_summable {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ =>
      |ArithmeticFunction.dirichletInverse (idealNormCoeff K)
        (idealNormCoeffOneInvertible K) (p ^ k)| / (p : ℝ) ^ k) := by
  simp only [IdealLocal.dirichletInverse_eq_mobiusCoeff]
  exact IdealLocal.summable_abs_mobiusCoeff_local K hp

/-- The weighted inverse local series is exactly the finite Euler factor
`∏_{P ∣ (p)} (1 - 1/Norm(P))`. -/
theorem idealNormCoeff_dirichletInverse_local_eq_prod {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k) / (p : ℝ) ^ k) =
      ∏ P ∈ IdealLocal.primesAbove K p, (1 - 1 / (Ideal.absNorm P : ℝ)) := by
  simp only [IdealLocal.dirichletInverse_eq_mobiusCoeff]
  exact IdealLocal.mobiusCoeff_local_eq_prod K hp

/-- The local-product identity with Mathlib's standard primes-over index set. -/
theorem idealNormCoeff_dirichletInverse_local_eq_primesOver_prod {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k) / (p : ℝ) ^ k) =
      ∏ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        (1 - 1 / (Ideal.absNorm P : ℝ)) := by
  rw [idealNormCoeff_dirichletInverse_local_eq_prod K hp,
    IdealLocal.primesAbove_eq_primesOverFinset]

/-- A `HasSum` version, so the Euler-product identity is accompanied by convergence. -/
theorem idealNormCoeff_dirichletInverse_local_hasSum {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k) / (p : ℝ) ^ k)
      (∏ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        (1 - 1 / (Ideal.absNorm P : ℝ))) := by
  have hs : Summable (fun k : ℕ => ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k) / (p : ℝ) ^ k) := by
    apply Summable.of_norm
    simpa only [norm_div, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p)] using
      idealNormCoeff_dirichletInverse_local_abs_summable K hp
  simpa only [idealNormCoeff_dirichletInverse_local_eq_primesOver_prod K hp] using hs.hasSum

/-- Strict positivity of the inverse local series, at ramified as well as unramified primes. -/
theorem idealNormCoeff_dirichletInverse_local_pos {p : ℕ} (hp : p.Prime) :
    0 < ∑' k : ℕ, ArithmeticFunction.dirichletInverse (idealNormCoeff K)
      (idealNormCoeffOneInvertible K) (p ^ k) / (p : ℝ) ^ k := by
  simp only [IdealLocal.dirichletInverse_eq_mobiusCoeff]
  exact IdealLocal.mobiusCoeff_local_pos K hp

end Root975Mean
