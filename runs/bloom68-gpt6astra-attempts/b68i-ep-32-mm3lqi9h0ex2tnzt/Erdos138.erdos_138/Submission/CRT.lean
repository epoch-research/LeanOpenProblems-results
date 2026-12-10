import FormalConjecturesUtil

/-!
# The distinct-prime finite-field lower-bound construction

This file is independent of the target theorem in `Submission/Spec.lean`. It proves both the
polynomial-CRT power-vector basis argument over an arbitrary base field and the
full distinct-prime binary-field AP-avoidance construction. The finite fields,
multiplicative generators, and nonzero functionals are also instantiated below.
No assertion of the unresolved main conjecture is made here.
-/

open scoped BigOperators
open Polynomial

namespace Erdos138CRT

section Evaluation

variable {K : Type*} [Field K]
variable {ι : Type*}
variable {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra K (F i)]

/-- Evaluation in all components, restricted to polynomials of degree less than `D`. -/
noncomputable def lowDegreeEval (β : ∀ i, F i) (D : ℕ) :
    Polynomial.degreeLT K D →ₗ[K] (∀ i, F i) :=
  (LinearMap.pi fun i => (Polynomial.aeval (β i)).toLinearMap).comp
    (Polynomial.degreeLT K D).subtype

@[simp] theorem lowDegreeEval_apply (β : ∀ i, F i) (D : ℕ)
    (P : Polynomial.degreeLT K D) (i : ι) :
    lowDegreeEval (K := K) β D P i = Polynomial.aeval (β i) (P : K[X]) := rfl

variable [Fintype ι] [∀ i, FiniteDimensional K (F i)]

/-- The kernel step of polynomial CRT: a common zero of sufficiently small degree is zero. -/
theorem polynomial_eq_zero_of_aeval_eq_zero (β : ∀ i, F i)
    (hcop : Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j)))
    (P : K[X]) (hdeg : P.degree < (∑ i, (minpoly K (β i)).natDegree : ℕ))
    (hzero : ∀ i, Polynomial.aeval (β i) P = 0) : P = 0 := by
  classical
  by_contra hP
  have hdiv : (∏ i, minpoly K (β i)) ∣ P :=
    Fintype.prod_dvd_of_coprime hcop fun i => minpoly.dvd K (β i) (hzero i)
  have hprod : (∏ i, minpoly K (β i)).natDegree =
      ∑ i, (minpoly K (β i)).natDegree :=
    Polynomial.natDegree_prod_of_monic _ _ fun i _ =>
      minpoly.monic (IsIntegral.of_finite K (β i))
  have hle := Polynomial.natDegree_le_of_dvd hdiv hP
  rw [hprod] at hle
  exact (not_lt_of_ge hle) ((Polynomial.natDegree_lt_iff_degree_lt hP).mpr hdeg)

/-- Low-degree simultaneous evaluation is injective when the minimal polynomials
are pairwise coprime. -/
theorem lowDegreeEval_injective (β : ∀ i, F i)
    (hcop : Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j))) :
    Function.Injective (lowDegreeEval (K := K) β (∑ i, (minpoly K (β i)).natDegree)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro P hP
  apply Subtype.ext
  apply polynomial_eq_zero_of_aeval_eq_zero β hcop (P : K[X])
  · exact Polynomial.mem_degreeLT.mp P.property
  · intro i
    exact congr_fun hP i

/-- The polynomial CRT isomorphism, in a form ready to instantiate with finite fields.
The degree hypothesis says that each chosen element generates its whole component. -/
theorem lowDegreeEval_bijective (β : ∀ i, F i)
    (hcop : Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j)))
    (hfull : ∀ i, (minpoly K (β i)).natDegree = Module.finrank K (F i)) :
    Function.Bijective (lowDegreeEval (K := K) β (∑ i, (minpoly K (β i)).natDegree)) := by
  have hdim : Module.finrank K
        (Polynomial.degreeLT K (∑ i, (minpoly K (β i)).natDegree)) =
      Module.finrank K (∀ i, F i) := by
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K _),
      Fintype.card_fin, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => hfull i
  exact ⟨lowDegreeEval_injective β hcop,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (lowDegreeEval_injective β hcop)⟩

/-- The first `D` simultaneous power vectors form a basis, where `D` is the sum
of the minimal-polynomial degrees. -/
noncomputable def powerVectorBasis (β : ∀ i, F i)
    (hcop : Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j)))
    (hfull : ∀ i, (minpoly K (β i)).natDegree = Module.finrank K (F i)) :
    Module.Basis (Fin (∑ i, (minpoly K (β i)).natDegree)) K (∀ i, F i) :=
  (Polynomial.degreeLT.basis K _).map
    (LinearEquiv.ofBijective _ (lowDegreeEval_bijective β hcop hfull))

@[simp] theorem powerVectorBasis_apply (β : ∀ i, F i)
    (hcop : Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j)))
    (hfull : ∀ i, (minpoly K (β i)).natDegree = Module.finrank K (F i))
    (j : Fin (∑ i, (minpoly K (β i)).natDegree)) (i : ι) :
    powerVectorBasis β hcop hfull j i = β i ^ (j : ℕ) := by
  simp [powerVectorBasis, lowDegreeEval, Polynomial.degreeLT.basis_val]

/-- A functional vanishing on the first `D` simultaneous powers is zero.
This is the cancellation-free part of the coloring argument. -/
theorem functional_eq_zero_of_powers (β : ∀ i, F i)
    (hcop : Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j)))
    (hfull : ∀ i, (minpoly K (β i)).natDegree = Module.finrank K (F i))
    (Λ : (∀ i, F i) →ₗ[K] K)
    (hzero : ∀ j < ∑ i, (minpoly K (β i)).natDegree,
      Λ (fun i => β i ^ j) = 0) : Λ = 0 := by
  apply (powerVectorBasis β hcop hfull).ext
  intro j
  have hb : powerVectorBasis β hcop hfull j = (fun i => β i ^ (j : ℕ)) :=
    funext fun i => powerVectorBasis_apply β hcop hfull j i
  rw [hb]
  exact hzero j j.is_lt

end Evaluation

section Functionals

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra K (F i)]

/-- A sum of component functionals with componentwise multipliers. -/
noncomputable def weightedSum (L : ∀ i, F i →ₗ[K] K) (w : ∀ i, F i) :
    (∀ i, F i) →ₗ[K] K where
  toFun x := ∑ i, L i (w i * x i)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

@[simp] theorem weightedSum_apply (L : ∀ i, F i →ₗ[K] K) (w x : ∀ i, F i) :
    weightedSum L w x = ∑ i, L i (w i * x i) := rfl

/-- Testing on a single coordinate rules out cancellation of component functionals. -/
theorem weightedSum_ne_zero (L : ∀ i, F i →ₗ[K] K) (w : ∀ i, F i)
    (h : ∃ i, L i ≠ 0 ∧ w i ≠ 0) : weightedSum L w ≠ 0 := by
  classical
  obtain ⟨i, hL, hw⟩ := h
  intro hz
  apply hL
  ext x
  have ht := LinearMap.congr_fun hz (Pi.single i ((w i)⁻¹ * x))
  have hs : weightedSum L w (Pi.single i ((w i)⁻¹ * x)) = L i x := by
    rw [weightedSum_apply, Finset.sum_eq_single i]
    · simp [hw]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  simpa only [hs, LinearMap.zero_apply] using ht

variable [∀ i, FiniteDimensional K (F i)]

/-- Cancellation-free weighted power sums cannot have `D` initial zeros. -/
theorem exists_weighted_power_ne_zero (β : ∀ i, F i)
    (hcop : Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j)))
    (hfull : ∀ i, (minpoly K (β i)).natDegree = Module.finrank K (F i))
    (L : ∀ i, F i →ₗ[K] K) (w : ∀ i, F i)
    (hnz : ∃ i, L i ≠ 0 ∧ w i ≠ 0) :
    ∃ j < ∑ i, (minpoly K (β i)).natDegree, ∑ i, L i (w i * β i ^ j) ≠ 0 := by
  by_contra! h
  exact weightedSum_ne_zero L w hnz
    (functional_eq_zero_of_powers β hcop hfull (weightedSum L w) h)

omit [∀ i, FiniteDimensional K (F i)] in
/-- The consecutive-color difference is the weighted power sum used in the proof.
This identity is valid in arbitrary characteristic. -/
theorem color_difference (L : ∀ i, F i →ₗ[K] K) (α β : ∀ i, F i) (j : ℕ) :
    (∑ i, L i (α i * β i ^ (j + 1))) - (∑ i, L i (α i * β i ^ j)) =
      ∑ i, L i ((α i * (β i - 1)) * β i ^ j) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_sub]
  congr 1
  ring

/-- For a family with coprime full-degree minimal polynomials, `D+1` consecutive
observations cannot be constant as soon as one differentiated component is nonzero. -/
theorem not_constant_of_coprime (β : ∀ i, F i)
    (hcop : Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j)))
    (hfull : ∀ i, (minpoly K (β i)).natDegree = Module.finrank K (F i))
    (L : ∀ i, F i →ₗ[K] K) (α : ∀ i, F i)
    (hnz : ∃ i, L i ≠ 0 ∧ α i ≠ 0 ∧ β i ≠ 1) :
    ¬ ∃ b : K, ∀ j ≤ ∑ i, (minpoly K (β i)).natDegree,
      (∑ i, L i (α i * β i ^ j)) = b := by
  rintro ⟨b, hb⟩
  obtain ⟨j, hj, hne⟩ := exists_weighted_power_ne_zero β hcop hfull L
    (fun i => α i * (β i - 1)) (by
      obtain ⟨i, hL, hα, hβ⟩ := hnz
      exact ⟨i, hL, mul_ne_zero hα (sub_ne_zero.mpr hβ)⟩)
  apply hne
  rw [← color_difference, hb (j + 1) (by omega), hb j (by omega), sub_self]

end Functionals

section DistinctDegrees

variable {K : Type*} [Field K]
variable {ι : Type*} {F : ι → Type*}
variable [∀ i, Field (F i)] [∀ i, Algebra K (F i)]
variable [∀ i, FiniteDimensional K (F i)]

/-- Distinct degrees make the irreducible minimal polynomials coprime. -/
theorem minpoly_pairwise_coprime_of_distinct_degrees (β : ∀ i, F i)
    (hdeg : Function.Injective fun i => (minpoly K (β i)).natDegree) :
    Pairwise fun i j => IsCoprime (minpoly K (β i)) (minpoly K (β j)) := by
  intro i j hij
  have hi := minpoly.irreducible (IsIntegral.of_finite K (β i))
  have hj := minpoly.irreducible (IsIntegral.of_finite K (β j))
  apply hi.coprime_iff_not_dvd.mpr
  intro hdiv
  apply hij
  apply hdeg
  exact congrArg Polynomial.natDegree (Polynomial.eq_of_monic_of_associated
    (minpoly.monic (IsIntegral.of_finite K (β i)))
    (minpoly.monic (IsIntegral.of_finite K (β j))) (hi.associated_of_dvd hj hdiv))

end DistinctDegrees

/-- Removing terms known to be zero does not change a finite sum. -/
theorem sum_subtype_eq_of_zero {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (p : ι → Prop) [DecidablePred p] (f : ι → A)
    (hz : ∀ i, ¬ p i → f i = 0) : (∑ i : {i // p i}, f i) = ∑ i, f i := by
  have hzero : (∑ i : {i // ¬ p i}, f i) = 0 :=
    Finset.sum_eq_zero fun i _ => hz i i.property
  simpa only [hzero, add_zero] using Fintype.sum_subtype_add_sum_subtype p f

section ActiveComponents

variable {K : Type*} [Field K]
variable {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra K (F i)]
variable [∀ i, FiniteDimensional K (F i)]

/-- The full algebraic avoidance theorem, allowing inactive components (`βᵢ = 1`).
Only the active components need full degree and pairwise coprime minimal polynomials. -/
theorem not_constant_of_active_coprime (β : ∀ i, F i)
    (hcop : ∀ i j, i ≠ j → β i ≠ 1 → β j ≠ 1 →
      IsCoprime (minpoly K (β i)) (minpoly K (β j)))
    (hfull : ∀ i, β i ≠ 1 → (minpoly K (β i)).natDegree = Module.finrank K (F i))
    (L : ∀ i, F i →ₗ[K] K) (α : ∀ i, F i)
    (hnz : ∃ i, L i ≠ 0 ∧ α i ≠ 0 ∧ β i ≠ 1) :
    ¬ ∃ b : K, ∀ j ≤ ∑ i, Module.finrank K (F i),
      (∑ i, L i (α i * β i ^ j)) = b := by
  classical
  rintro ⟨b, hb⟩
  let A := {i : ι // β i ≠ 1}
  have hcop' : Pairwise fun i j : A =>
      IsCoprime (minpoly K (β i)) (minpoly K (β j)) := by
    intro i j hij
    exact hcop i j (fun h => hij (Subtype.ext h)) i.property j.property
  have hfull' : ∀ i : A, (minpoly K (β i)).natDegree = Module.finrank K (F i) :=
    fun i => hfull i i.property
  have hD : (∑ i : A, (minpoly K (β i)).natDegree) ≤
      ∑ i, Module.finrank K (F i) := by
    rw [Finset.sum_congr rfl (fun i _ => hfull' i)]
    calc
      (∑ i : A, Module.finrank K (F i)) ≤
          (∑ i : A, Module.finrank K (F i)) +
          (∑ i : {i : ι // ¬ β i ≠ 1}, Module.finrank K (F i)) := Nat.le_add_right _ _
      _ = _ := Fintype.sum_subtype_add_sum_subtype (fun i => β i ≠ 1)
        (fun i => Module.finrank K (F i))
  obtain ⟨j, hj, hne⟩ := exists_weighted_power_ne_zero
    (fun i : A => β i) hcop' hfull' (fun i : A => L i)
    (fun i : A => α i * (β i - 1)) (by
      obtain ⟨i, hL, hα, hβ⟩ := hnz
      exact ⟨⟨i, hβ⟩, hL, mul_ne_zero hα (sub_ne_zero.mpr hβ)⟩)
  apply hne
  have hsum : (∑ i : A, L i ((α i * (β i - 1)) * β i ^ j)) =
      ∑ i, L i ((α i * (β i - 1)) * β i ^ j) :=
    sum_subtype_eq_of_zero (fun i => β i ≠ 1)
      (fun i => L i ((α i * (β i - 1)) * β i ^ j)) (by
      intro i hi
      have hi' : β i = 1 := not_ne_iff.mp hi
      simp [hi'])
  rw [hsum, ← color_difference, hb (j + 1) (by omega), hb j (by omega), sub_self]

end ActiveComponents

section BinaryPrimeDegree

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]
variable [FiniteDimensional (ZMod 2) E]

/-- In a prime-degree binary extension every element other than `0` and `1`
has minimal-polynomial degree equal to the whole extension degree. -/
theorem minpoly_natDegree_eq_of_prime_finrank
    (hp : Nat.Prime (Module.finrank (ZMod 2) E)) {β : E}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    (minpoly (ZMod 2) β).natDegree = Module.finrank (ZMod 2) E := by
  have hi : IsIntegral (ZMod 2) β := IsIntegral.of_finite _ _
  rcases hp.eq_one_or_self_of_dvd _ (minpoly.degree_dvd hi) with h | h
  · obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp h
    have hr01 : r = 0 ∨ r = 1 :=
      (show ∀ r : ZMod 2, r = 0 ∨ r = 1 by decide) r
    rcases hr01 with rfl | rfl
    · exact False.elim (hβ0 (by simpa using hr.symm))
    · exact False.elim (hβ1 (by simpa using hr.symm))
  · exact h

end BinaryPrimeDegree

section PrimeDegrees

variable {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra (ZMod 2) (F i)]
variable [∀ i, FiniteDimensional (ZMod 2) (F i)]

/-- The finite-field observation theorem with the prime-degree hypotheses discharged:
only a nontrivial direction and nonzero component functionals/states are needed. -/
theorem not_constant_of_distinct_prime_degrees
    (hp : ∀ i, Nat.Prime (Module.finrank (ZMod 2) (F i)))
    (hinj : Function.Injective fun i => Module.finrank (ZMod 2) (F i))
    (β : ∀ i, F i) (hβ0 : ∀ i, β i ≠ 0)
    (L : ∀ i, F i →ₗ[ZMod 2] ZMod 2) (α : ∀ i, F i)
    (hnz : ∃ i, L i ≠ 0 ∧ α i ≠ 0 ∧ β i ≠ 1) :
    ¬ ∃ b : ZMod 2, ∀ j ≤ ∑ i, Module.finrank (ZMod 2) (F i),
      (∑ i, L i (α i * β i ^ j)) = b := by
  have hfull : ∀ i, β i ≠ 1 →
      (minpoly (ZMod 2) (β i)).natDegree = Module.finrank (ZMod 2) (F i) :=
    fun i hi => minpoly_natDegree_eq_of_prime_finrank (hp i) (hβ0 i) hi
  apply not_constant_of_active_coprime β ?_ hfull L α hnz
  intro i j hij hi hj
  have hiri := minpoly.irreducible (IsIntegral.of_finite (ZMod 2) (β i))
  have hirj := minpoly.irreducible (IsIntegral.of_finite (ZMod 2) (β j))
  apply hiri.coprime_iff_not_dvd.mpr
  intro hdvd
  have heq := Polynomial.eq_of_monic_of_associated
    (minpoly.monic (IsIntegral.of_finite (ZMod 2) (β i)))
    (minpoly.monic (IsIntegral.of_finite (ZMod 2) (β j))) (hiri.associated_of_dvd hirj hdvd)
  apply hij
  apply hinj
  exact (hfull i hi).symm.trans ((congrArg Polynomial.natDegree heq).trans (hfull j hj))

end PrimeDegrees

/-- The Mersenne periods attached to distinct primes are pairwise coprime. -/
theorem mersenne_pairwise_coprime {ι : Type*} (p : ι → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    Pairwise fun i j => Nat.Coprime (2 ^ p i - 1) (2 ^ p j - 1) := by
  intro i j hij
  change Nat.gcd _ _ = 1
  rw [Nat.pow_sub_one_gcd_pow_sub_one,
    ((Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hinj h))).gcd_eq_one]
  norm_num

/-- A positive step smaller than a product of pairwise coprime primitive-root
orders must activate at least one component. -/
theorem exists_active_of_lt_period {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, Field (F i)]
    (q : ι → ℕ) (hcop : Pairwise fun i j => Nat.Coprime (q i) (q j))
    (g : ∀ i, F i) (hg : ∀ i, IsPrimitiveRoot (g i) (q i))
    {d : ℕ} (hd : 0 < d) (hdq : d < ∏ i, q i) : ∃ i, g i ^ d ≠ 1 := by
  by_contra! h
  have hdiv : (∏ i, q i) ∣ d :=
    Fintype.prod_dvd_of_isRelPrime
      (fun i j hij => Nat.coprime_iff_isRelPrime.mp (hcop hij))
      (fun i => ((hg i).pow_eq_one_iff_dvd d).mp (h i))
  exact (not_le_of_gt hdq) (Nat.le_of_dvd hd hdiv)

section Coloring

variable {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra (ZMod 2) (F i)]

/-- The explicit binary coloring in the audited construction. -/
noncomputable def coloring (g : ∀ i, F i) (L : ∀ i, F i →ₗ[ZMod 2] ZMod 2)
    (n : ℕ) : ZMod 2 := ∑ i, L i (g i ^ n)

/-- The construction has period equal to the product of the component orders.
Coprimality is not needed just for periodicity. -/
theorem coloring_periodic (q : ι → ℕ) (g : ∀ i, F i)
    (hg : ∀ i, IsPrimitiveRoot (g i) (q i))
    (L : ∀ i, F i →ₗ[ZMod 2] ZMod 2) :
    Function.Periodic (coloring g L) (∏ i, q i) := by
  intro n
  apply Finset.sum_congr rfl
  intro i _
  have hdiv : q i ∣ ∏ i, q i := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  have hpow := ((hg i).pow_eq_one_iff_dvd _).mpr hdiv
  simp [pow_add, hpow]

variable [∀ i, Fintype (F i)]

/-- All nonzero steps strictly smaller than `Q` fail to give a constant word of
length `M+1`, uniformly in the starting point (including starting point zero). -/
theorem coloring_not_constant_of_step_lt
    (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hcard : ∀ i, Fintype.card (F i) = 2 ^ p i)
    (g : ∀ i, F i) (hg : ∀ i, IsPrimitiveRoot (g i) (2 ^ p i - 1))
    (L : ∀ i, F i →ₗ[ZMod 2] ZMod 2) (hL : ∀ i, L i ≠ 0)
    (a d : ℕ) (hd : 0 < d) (hdQ : d < ∏ i, (2 ^ p i - 1)) :
    ¬ ∃ b : ZMod 2, ∀ j ≤ ∑ i, p i, coloring g L (a + j * d) = b := by
  have hfin : ∀ i, Module.finrank (ZMod 2) (F i) = p i := by
    intro i
    exact Nat.pow_right_injective (by decide : 2 ≤ 2)
      ((FiniteField.pow_finrank_eq_card 2 (F i)).trans (hcard i))
  have hprime : ∀ i, Nat.Prime (Module.finrank (ZMod 2) (F i)) := by
    intro i
    rw [hfin]
    exact hp i
  have hdistinct : Function.Injective fun i => Module.finrank (ZMod 2) (F i) := by
    intro i j h
    apply hinj
    exact (hfin i).symm.trans (h.trans (hfin j))
  have hg0 : ∀ i, g i ≠ 0 := by
    intro i
    apply (hg i).ne_zero
    have hh := Nat.one_lt_pow (hp i).ne_zero (by decide : 1 < 2)
    omega
  obtain ⟨i, hi⟩ := exists_active_of_lt_period (fun i => 2 ^ p i - 1)
    (mersenne_pairwise_coprime p hp hinj) g hg hd hdQ
  have hnc := not_constant_of_distinct_prime_degrees hprime hdistinct
    (fun i => g i ^ d) (fun i => pow_ne_zero _ (hg0 i)) L (fun i => g i ^ a)
    ⟨i, hL i, pow_ne_zero _ (hg0 i), hi⟩
  rintro ⟨b, hb⟩
  apply hnc
  refine ⟨b, fun j hj => ?_⟩
  have hsum : (∑ i, Module.finrank (ZMod 2) (F i)) = ∑ i, p i :=
    Finset.sum_congr rfl fun i _ => hfin i
  simpa only [coloring, Nat.mul_comm j d, pow_add, pow_mul] using
    hb j (by omega)

/-- **The audited positive lower-bound construction.**
For distinct primes `pᵢ`, fields of cardinality `2^pᵢ`, multiplicative generators
`gᵢ`, and nonzero binary linear functionals `Lᵢ`, the explicit coloring
`n ↦ ∑ i, Lᵢ(gᵢ^n)` contains no monochromatic `(M+1)`-term arithmetic progression
in `[1, M*Q]`, where `M = ∑ i, pᵢ` and `Q = ∏ i, (2^pᵢ - 1)`.

`IsPrimitiveRoot gᵢ (2^pᵢ-1)` states the generator condition.  Containment of an
increasing progression is expressed by its first and last endpoints. -/
theorem coloring_no_monochromatic_AP
    (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (hcard : ∀ i, Fintype.card (F i) = 2 ^ p i)
    (g : ∀ i, F i) (hg : ∀ i, IsPrimitiveRoot (g i) (2 ^ p i - 1))
    (L : ∀ i, F i →ₗ[ZMod 2] ZMod 2) (hL : ∀ i, L i ≠ 0)
    (a d : ℕ) (ha : 1 ≤ a) (hd : 0 < d)
    (hend : a + (∑ i, p i) * d ≤ (∑ i, p i) * (∏ i, (2 ^ p i - 1))) :
    ¬ ∃ b : ZMod 2, ∀ j ≤ ∑ i, p i, coloring g L (a + j * d) = b := by
  apply coloring_not_constant_of_step_lt p hp hinj hcard g hg L hL a d hd
  by_contra hn
  have hmul := Nat.mul_le_mul_left (∑ i, p i) (Nat.le_of_not_gt hn)
  omega

end Coloring

/-- A finite field admits a multiplicative generator, expressed as a primitive
root of order one less than its cardinality. -/
theorem exists_primitiveRoot_card_sub_one (E : Type*) [Field E] [Fintype E] :
    ∃ g : E, IsPrimitiveRoot g (Fintype.card E - 1) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  refine ⟨u, ?_⟩
  have h := IsPrimitiveRoot.orderOf (u : E)
  simpa only [orderOf_units, hu, Nat.card_units, Nat.card_eq_fintype_card] using h

/-- Nonzero binary linear functionals exist on every binary field extension. -/
theorem exists_nonzero_binary_functional (E : Type*) [Field E] [Algebra (ZMod 2) E] :
    ∃ L : E →ₗ[ZMod 2] ZMod 2, L ≠ 0 := by
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (one_ne_zero : (1 : E) ≠ 0)
  exact ⟨L, fun h => hL (by simp [h])⟩

/-- The positive lower-bound construction with **only the distinct primes as input**.
All field, generator, functional, minimal-polynomial, and coprimality requirements
are discharged in Lean.  The coloring takes its values in the two-element field. -/
theorem exists_coloring_no_monochromatic_AP {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p) :
    ∃ c : ℕ → ZMod 2, ∀ a d : ℕ, 1 ≤ a → 0 < d →
      a + (∑ i, p i) * d ≤ (∑ i, p i) * (∏ i, (2 ^ p i - 1)) →
      ¬ ∃ b : ZMod 2, ∀ j ≤ ∑ i, p i, c (a + j * d) = b := by
  classical
  let F (i : ι) := GaloisField 2 (p i)
  let : ∀ i, Fintype (F i) := fun i => Fintype.ofFinite (F i)
  have hcard : ∀ i, Fintype.card (F i) = 2 ^ p i := by
    intro i
    exact (Nat.card_eq_fintype_card (α := F i)).symm.trans (GaloisField.card 2 (p i) (hp i).ne_zero)
  have hexg : ∀ i, ∃ g : F i, IsPrimitiveRoot g (2 ^ p i - 1) := by
    intro i
    rw [← hcard i]
    exact exists_primitiveRoot_card_sub_one (F i)
  choose g hg using hexg
  choose L hL using fun i => exists_nonzero_binary_functional (F i)
  exact ⟨coloring g L, fun a d ha hd hend =>
    coloring_no_monochromatic_AP p hp hinj hcard g hg L hL a d ha hd hend⟩

end Erdos138CRT
