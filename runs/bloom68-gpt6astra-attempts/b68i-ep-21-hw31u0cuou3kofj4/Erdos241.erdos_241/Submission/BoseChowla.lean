/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjecturesUtil

/-!
# The Bose--Chowla construction of strict B_h sets

A strict `B_h` set has unique sums of multisets of cardinality `h`; repetitions
are allowed.  This file constructs such sets from finite field extensions.
The construction and all statements here are independent of any extremal or
asymptotic conjecture.
-/

namespace BoseChowla

open Polynomial

/-- Uniqueness of sums of `h` elements, with repetitions allowed and order ignored. -/
def StrictB (h : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ, m₁.card = h → m₂.card = h →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- The strict B₃ property, in multiset form. -/
abbrev StrictB3 (A : Finset ℕ) : Prop := StrictB 3 A

section Polynomials

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The monic polynomial whose multiset of roots is `m`. -/
noncomputable def rootPolynomial (m : Multiset F) : F[X] :=
  (m.map fun t => X - C t).prod

/-- The degree counts roots with multiplicity. -/
theorem rootPolynomial_natDegree (m : Multiset F) :
    (rootPolynomial m).natDegree = m.card :=
  natDegree_multiset_prod_X_sub_C_eq_card m

/-- The product of the monic linear factors is monic. -/
theorem rootPolynomial_monic (m : Multiset F) : (rootPolynomial m).Monic :=
  monic_multisetProd_X_sub_C m

/-- Taking polynomial roots recovers the original multiset, including repetitions. -/
theorem rootPolynomial_roots (m : Multiset F) : (rootPolynomial m).roots = m :=
  roots_multiset_prod_X_sub_C m

/-- Equal evaluations of monic degree-`h` products at an element of degree at
least `h` imply equality of the root multisets. The leading terms cancel, so the
polynomial difference has degree strictly below the minimal polynomial. -/
theorem multiset_eq_of_aeval_rootPolynomial_eq {h : ℕ} (hh : h ≠ 0)
    {θ : K} (hθ : h ≤ (minpoly F θ).natDegree)
    {m₁ m₂ : Multiset F} (hm₁ : m₁.card = h) (hm₂ : m₂.card = h)
    (heval : aeval θ (rootPolynomial m₁) = aeval θ (rootPolynomial m₂)) :
    m₁ = m₂ := by
  have hd₁ : IsMonicOfDegree (rootPolynomial m₁) h :=
    ⟨(rootPolynomial_natDegree m₁).trans hm₁, rootPolynomial_monic m₁⟩
  have hd₂ : IsMonicOfDegree (rootPolynomial m₂) h :=
    ⟨(rootPolynomial_natDegree m₂).trans hm₂, rootPolynomial_monic m₂⟩
  have hzero : rootPolynomial m₁ - rootPolynomial m₂ = 0 := by
    by_contra hne
    have hdvd : minpoly F θ ∣ rootPolynomial m₁ - rootPolynomial m₂ :=
      minpoly.dvd F θ (by rw [map_sub, heval, sub_self])
    have hle := hθ.trans (natDegree_le_of_dvd hdvd hne)
    exact (not_lt_of_ge hle) (IsMonicOfDegree.natDegree_sub_lt hh hd₁ hd₂)
  have heq := congrArg Polynomial.roots (sub_eq_zero.mp hzero)
  simpa only [rootPolynomial_roots] using heq

/-- If `a t` is a discrete logarithm of `θ - t`, evaluation of the product of
linear factors is the power indexed by the sum of these logarithms. -/
theorem aeval_rootPolynomial_eq_pow (θ : K) (a : F → ℕ)
    (ha : ∀ t, θ ^ a t = θ - algebraMap F K t) (m : Multiset F) :
    aeval θ (rootPolynomial m) = θ ^ (m.map a).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [rootPolynomial]
  | cons t m ih =>
    simpa only [rootPolynomial, Multiset.map_cons, Multiset.prod_cons,
      Multiset.sum_cons, map_mul, map_sub, aeval_X, aeval_C, pow_add, ha] using
      congrArg (fun x => (θ - algebraMap F K t) * x) ih

/-- The discrete logarithms distinguish all multisets of the given cardinality. -/
theorem multiset_eq_of_sum_map_eq {h : ℕ} (hh : h ≠ 0)
    {θ : K} (hθ : h ≤ (minpoly F θ).natDegree) (a : F → ℕ)
    (ha : ∀ t, θ ^ a t = θ - algebraMap F K t)
    {m₁ m₂ : Multiset F} (hm₁ : m₁.card = h) (hm₂ : m₂.card = h)
    (hsum : (m₁.map a).sum = (m₂.map a).sum) : m₁ = m₂ := by
  apply multiset_eq_of_aeval_rootPolynomial_eq hh hθ hm₁ hm₂
  rw [aeval_rootPolynomial_eq_pow θ a ha, aeval_rootPolynomial_eq_pow θ a ha, hsum]

/-- Any choice of these discrete logarithms is injective. -/
theorem exponents_injective {θ : K} {a : F → ℕ}
    (ha : ∀ t, θ ^ a t = θ - algebraMap F K t) : Function.Injective a := by
  intro s t hst
  apply (algebraMap F K).injective
  have heq : θ - algebraMap F K s = θ - algebraMap F K t := by
    rw [← ha s, ← ha t, hst]
  exact sub_right_injective heq

/-- Passing from logarithms indexed by the base field to their image preserves
the uniqueness statement, even for multisets with repeated entries. -/
theorem strictB_image_of_pow_eq [Fintype F] {h : ℕ} (hh : h ≠ 0)
    {θ : K} (hθ : h ≤ (minpoly F θ).natDegree) (a : F → ℕ)
    (ha : ∀ t, θ ^ a t = θ - algebraMap F K t) :
    StrictB h (Finset.univ.image a) := by
  classical
  intro m₁ m₂ hm₁ hm₂ hmem₁ hmem₂ hsum
  have reconstruct (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ Finset.univ.image a) :
      (m.map (Function.invFun a)).map a = m := by
    calc
      (m.map (Function.invFun a)).map a = m.map id := by
        rw [Multiset.map_map]
        apply Multiset.map_congr rfl
        intro x hx
        apply Function.invFun_eq
        simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hm x hx
      _ = m := Multiset.map_id m
  have hr₁ := reconstruct m₁ hmem₁
  have hr₂ := reconstruct m₂ hmem₂
  have heq : m₁.map (Function.invFun a) = m₂.map (Function.invFun a) := by
    apply multiset_eq_of_sum_map_eq hh hθ a ha
    · simpa only [Multiset.card_map] using hm₁
    · simpa only [Multiset.card_map] using hm₂
    · simpa only [hr₁, hr₂] using hsum
  calc
    m₁ = (m₁.map (Function.invFun a)).map a := hr₁.symm
    _ = (m₂.map (Function.invFun a)).map a := congrArg (Multiset.map a) heq
    _ = m₂ := hr₂

end Polynomials

section Generators

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- A multiplicative generator also generates the field extension. -/
theorem minpoly_natDegree_of_generator [FiniteDimensional F K]
    (g : Kˣ) (hg : ∀ y : Kˣ, y ∈ Submonoid.powers g) :
    (minpoly F (g : K)).natDegree = Module.finrank F K := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq F (g : K)).mp
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact (IntermediateField.adjoin F {(g : K)}).zero_mem
  · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx)
    have hn' : (g : K) ^ n = x := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hn
    rw [← hn']
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F (g : K)) n

/-- An element of degree at least two cannot belong to the base field. -/
theorem ne_algebraMap_of_two_le_natDegree {θ : K}
    (hθ : 2 ≤ (minpoly F θ).natDegree) (t : F) : θ ≠ algebraMap F K t := by
  intro heq
  rw [heq, minpoly.eq_X_sub_C K, natDegree_X_sub_C] at hθ
  omega

/-- Choose positive discrete logarithms of all the `g - t`, in the standard
range strictly below `#K - 1`.  The logarithm zero is absent because `g - t ≠ 1`. -/
theorem exists_exponents [Finite K] (g : Kˣ)
    (hg : ∀ y : Kˣ, y ∈ Submonoid.powers g)
    (hdegree : 2 ≤ (minpoly F (g : K)).natDegree) :
    ∃ a : F → ℕ, ∀ t, 1 ≤ a t ∧ a t < Nat.card K - 1 ∧
      (g : K) ^ a t = (g : K) - algebraMap F K t := by
  have hnot := ne_algebraMap_of_two_le_natDegree hdegree
  have hex (t : F) : ∃ n : ℕ, 1 ≤ n ∧ n < Nat.card K - 1 ∧
      (g : K) ^ n = (g : K) - algebraMap F K t := by
    have hne : (g : K) - algebraMap F K t ≠ 0 := sub_ne_zero.mpr (hnot t)
    obtain ⟨n, hn⟩ := hg (Units.mk0 _ hne)
    have hpow : (g : K) ^ (n % orderOf g) = (g : K) - algebraMap F K t := by
      have heq := (pow_mod_orderOf g n).trans hn
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val heq
    have hnpos : 1 ≤ n % orderOf g := by
      by_contra h
      have hz : n % orderOf g = 0 := by omega
      rw [hz, pow_zero] at hpow
      apply hnot (t + 1)
      rw [map_add, map_one]
      exact (sub_eq_iff_eq_add.mp hpow.symm).trans (add_comm _ _)
    refine ⟨n % orderOf g, hnpos, ?_, hpow⟩
    exact (Nat.mod_lt n (orderOf_pos g)).trans_eq
      ((orderOf_eq_card_of_forall_mem_powers hg).trans (Nat.card_units K))
  exact Classical.skolem.mp hex

end Generators

section Construction

/-- **Bose--Chowla for a given extension.** An extension of degree `h ≥ 2`
of a finite field of size `q` yields `q` integers in `[1, q^h - 2]` forming a
strict B_h set. No choice of a primitive element or discrete logarithms is
required as an assumption. -/
theorem exists_strictB_of_extension (F K : Type*) [Field F] [Finite F]
    [Field K] [Algebra F K] {h : ℕ} (hh : 2 ≤ h)
    (hdim : Module.finrank F K = h) :
    ∃ A : Finset ℕ, A.card = Nat.card F ∧
      A ⊆ Finset.Icc 1 (Nat.card F ^ h - 2) ∧ StrictB h A := by
  classical
  let : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  let : Finite K := Module.finite_of_finite F
  let : Fintype F := Fintype.ofFinite F
  have hcard : Nat.card K = Nat.card F ^ h := by
    rw [Module.natCard_eq_pow_finrank (K := F), hdim]
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have hdegree : (minpoly F (g : K)).natDegree = h :=
    (minpoly_natDegree_of_generator g hg).trans hdim
  obtain ⟨a, ha⟩ := exists_exponents g hg (by rw [hdegree]; exact hh)
  have hpow : ∀ t, (g : K) ^ a t = (g : K) - algebraMap F K t :=
    fun t => (ha t).2.2
  refine ⟨Finset.univ.image a, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (exponents_injective hpow),
      Finset.card_univ, Nat.card_eq_fintype_card]
  · intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_Icc.mpr
    refine ⟨(ha t).1, ?_⟩
    have hlt := (ha t).2.1
    rw [hcard] at hlt
    omega
  · exact strictB_image_of_pow_eq (by omega) (by rw [hdegree]) a hpow

/-- **Bose--Chowla over any finite field.** The required extension is supplied
by `FiniteField.Extension`, so the only inputs are the field and `h ≥ 2`. -/
theorem exists_strictB (F : Type*) [Field F] [Finite F] {h : ℕ} (hh : 2 ≤ h) :
    ∃ A : Finset ℕ, A.card = Nat.card F ∧
      A ⊆ Finset.Icc 1 (Nat.card F ^ h - 2) ∧ StrictB h A := by
  obtain ⟨p, hp⟩ := CharP.exists F
  let : CharP F p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : NeZero h := ⟨by omega⟩
  exact exists_strictB_of_extension F (FiniteField.Extension F p h) hh
    (FiniteField.finrank_extension F p h)

/-- Explicit prime-power form, with `q = p^k`, for all `h ≥ 2`. -/
theorem exists_strictB_prime_pow {p k h : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hh : 2 ≤ h) :
    ∃ A : Finset ℕ, A.card = p ^ k ∧
      A ⊆ Finset.Icc 1 ((p ^ k) ^ h - 2) ∧ StrictB h A := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [GaloisField.card p k (by omega)] using
    exists_strictB (GaloisField p k) hh

/-- **Bose--Chowla for all prime powers.** For every prime power `q` and every
`h ≥ 2`, there is a strict B_h set of `q` integers in `[1, q^h - 2]`. -/
theorem exists_strictB_of_isPrimePow {q h : ℕ} (hq : IsPrimePow q) (hh : 2 ≤ h) :
    ∃ A : Finset ℕ, A.card = q ∧
      A ⊆ Finset.Icc 1 (q ^ h - 2) ∧ StrictB h A := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  exact exists_strictB_prime_pow hp hk hh

/-- Degree-three extension version of the strict B₃ construction. -/
theorem exists_strictB3_of_extension (F K : Type*) [Field F] [Finite F]
    [Field K] [Algebra F K] (hdim : Module.finrank F K = 3) :
    ∃ A : Finset ℕ, A.card = Nat.card F ∧
      A ⊆ Finset.Icc 1 (Nat.card F ^ 3 - 2) ∧ StrictB3 A :=
  exists_strictB_of_extension F K (by decide) hdim

/-- **Strict B₃ sets for every prime power**, with the improved endpoint `q³ - 2`.
The property allows repeated summands and asserts equality of the multisets,
not just equality of their underlying supports. -/
theorem exists_strictB3_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, A.card = q ∧
      A ⊆ Finset.Icc 1 (q ^ 3 - 2) ∧ StrictB3 A :=
  exists_strictB_of_isPrimePow hq (by decide)

/-- In particular, the construction applies to every prime `p`. -/
theorem exists_strictB3_prime {p : ℕ} (hp : p.Prime) :
    ∃ A : Finset ℕ, A.card = p ∧
      A ⊆ Finset.Icc 1 (p ^ 3 - 2) ∧ StrictB3 A :=
  exists_strictB3_of_isPrimePow hp.isPrimePow

end Construction

end BoseChowla
