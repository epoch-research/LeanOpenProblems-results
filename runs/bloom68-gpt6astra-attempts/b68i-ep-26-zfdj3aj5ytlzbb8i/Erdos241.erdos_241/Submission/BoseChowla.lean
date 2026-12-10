import FormalConjecturesUtil
import Mathlib

/-!
# The Bose–Chowla lower construction

For every prime power `q`, there is a strong `B₃` subset of `Finset.Icc 1 (q ^ 3 - 2)`
with exactly `q` elements. Strong means that sums determine three-element multisets,
including multisets with repeated elements.

The algebraic core works in any field extension `K/F`: products of `θ + t` indexed by
equally sized multisets in `F` determine those multisets when their size is at most
`(minpoly F θ).natDegree`. The leading terms of the associated monic polynomials
cancel; the difference is too small to vanish at `θ` unless it is zero.

For the finite-field construction, the cyclic group `Kˣ` supplies a primitive element
and logarithms. A cubic element is outside `F`, so none of its translates is zero or
one. Consequently the logarithms have representatives in `[1, |K| - 2]`.

## Main declarations

* `multiset_eq_of_prod_shift_eq`: multiplicative uniqueness in any degree.
* `cubic_discreteLog_unique`, `cubic_discreteLog_modEq_unique`: cubic uniqueness for
  natural-number sums and for sums modulo the order of the generator.
* `exists_strongB3_of_cubic`: the construction from a cubic element of a finite field.
* `exists_strongB3_primePower`, `exists_strongB3_prime`: the interval lower bounds.

This is a lower-bound construction, not an upper-bound estimate. This file is
independent of the other files in `Submission`.
-/

namespace BoseChowla

open Polynomial

section PolynomialCore

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The monic polynomial whose roots, with multiplicities, are the negatives of `s`. -/
noncomputable def linearProduct (s : Multiset F) : F[X] :=
  (s.map fun t ↦ X + C t).prod

lemma linearProduct_eq_prod_neg (s : Multiset F) :
    linearProduct s = ((s.map fun t ↦ -t).map fun t ↦ X - C t).prod := by
  simp [linearProduct, Multiset.map_map]

lemma linearProduct_monic (s : Multiset F) : (linearProduct s).Monic := by
  rw [linearProduct_eq_prod_neg]
  exact monic_multisetProd_X_sub_C _

@[simp] lemma linearProduct_natDegree (s : Multiset F) :
    (linearProduct s).natDegree = s.card := by
  rw [linearProduct_eq_prod_neg, natDegree_multiset_prod_X_sub_C_eq_card,
    Multiset.card_map]

@[simp] lemma linearProduct_roots (s : Multiset F) :
    (linearProduct s).roots = s.map (fun t ↦ -t) := by
  rw [linearProduct_eq_prod_neg, roots_multiset_prod_X_sub_C]

lemma linearProduct_injective : Function.Injective (linearProduct (F := F)) := by
  intro s t h
  have hr := congrArg Polynomial.roots h
  simp only [linearProduct_roots] at hr
  exact Multiset.map_injective (fun a b h ↦ neg_injective h) hr

@[simp] lemma aeval_linearProduct (θ : K) (s : Multiset F) :
    aeval θ (linearProduct s) = (s.map fun t ↦ θ + algebraMap F K t).prod := by
  simp [linearProduct, map_multiset_prod, Multiset.map_map]

/-- Equal evaluations at `θ` of monic polynomials of the same degree are equal if that
common degree is at most the degree of the minimal polynomial of `θ`. The top terms
cancel, so the difference has strictly smaller degree. -/
theorem monic_eq_of_aeval_eq {θ : K} {p q : F[X]}
    (hp : p.Monic) (hq : q.Monic) (hdeg : p.natDegree = q.natDegree)
    (hle : p.natDegree ≤ (minpoly F θ).natDegree)
    (heval : aeval θ p = aeval θ q) : p = q := by
  apply sub_eq_zero.mp
  by_contra hnz
  have hroot : aeval θ (p - q) = 0 := by
    rw [map_sub, heval, sub_self]
  have hmin : (minpoly F θ).natDegree ≤ (p - q).natDegree :=
    natDegree_le_of_dvd (minpoly.dvd F θ hroot) hnz
  have hlt : (p - q).degree < p.degree :=
    degree_sub_lt_left
      (by rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hq.ne_zero, hdeg])
      hp.ne_zero (by rw [hp.leadingCoeff, hq.leadingCoeff])
  have hnat : (p - q).natDegree < p.natDegree := natDegree_lt_natDegree hnz hlt
  exact (not_lt_of_ge (hle.trans hmin)) hnat

/-- Multiplicative Bose–Chowla uniqueness, with repetitions allowed, for any degree. -/
theorem multiset_eq_of_prod_shift_eq {θ : K} {s t : Multiset F}
    (hcard : s.card = t.card) (hdegree : s.card ≤ (minpoly F θ).natDegree)
    (hprod : (s.map fun a ↦ θ + algebraMap F K a).prod =
      (t.map fun a ↦ θ + algebraMap F K a).prod) : s = t := by
  apply linearProduct_injective
  apply monic_eq_of_aeval_eq (θ := θ) (linearProduct_monic s) (linearProduct_monic t)
  · simpa using hcard
  · simpa using hdegree
  · simpa using hprod

/-- The cubic multiplicative uniqueness theorem. -/
theorem cubic_prod_unique {θ : K} (hθ : (minpoly F θ).natDegree = 3)
    {s t : Multiset F} (hs : s.card = 3) (ht : t.card = 3)
    (hprod : (s.map fun a ↦ θ + algebraMap F K a).prod =
      (t.map fun a ↦ θ + algebraMap F K a).prod) : s = t :=
  multiset_eq_of_prod_shift_eq (hs.trans ht.symm) (by omega) hprod

end PolynomialCore

section DiscreteLogs

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Exponentiation turns a multiset sum into a multiset product. -/
lemma pow_sum_map {ι : Type*} (g : K) (a : ι → ℕ) (s : Multiset ι) :
    g ^ (s.map a).sum = (s.map fun t ↦ g ^ a t).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih => simp [pow_add, ih]

/-- Any choice of natural-number logarithms of `θ + t` is injective. -/
theorem discreteLog_injective {θ g : K} {a : F → ℕ}
    (ha : ∀ t, g ^ a t = θ + algebraMap F K t) : Function.Injective a := by
  intro s t h
  apply (algebraMap F K).injective
  apply add_left_cancel (a := θ)
  rw [← ha s, ← ha t, h]

/-- Equal sums of three discrete logarithms imply equality of the parameter multisets.
No distinctness assumptions on the three entries are imposed. -/
theorem cubic_discreteLog_unique {θ g : K} (hθ : (minpoly F θ).natDegree = 3)
    {a : F → ℕ} (ha : ∀ t, g ^ a t = θ + algebraMap F K t)
    {s t : Multiset F} (hs : s.card = 3) (ht : t.card = 3)
    (hsum : (s.map a).sum = (t.map a).sum) : s = t := by
  apply cubic_prod_unique hθ hs ht
  have hp := congrArg (fun n : ℕ ↦ g ^ n) hsum
  simpa only [pow_sum_map, ha] using hp

/-- The stronger cyclic-group form: sums need only agree modulo the order of the
chosen unit, rather than as natural numbers. -/
theorem cubic_discreteLog_modEq_unique {θ : K} (g : Kˣ)
    (hθ : (minpoly F θ).natDegree = 3)
    {a : F → ℕ} (ha : ∀ t, (g : K) ^ a t = θ + algebraMap F K t)
    {s t : Multiset F} (hs : s.card = 3) (ht : t.card = 3)
    (hsum : (s.map a).sum ≡ (t.map a).sum [MOD orderOf g]) : s = t := by
  apply cubic_prod_unique hθ hs ht
  have hp : g ^ (s.map a).sum = g ^ (t.map a).sum := pow_eq_pow_iff_modEq.mpr hsum
  have hv := congrArg (fun u : Kˣ ↦ (u : K)) hp
  simpa only [Units.val_pow_eq_pow_val, pow_sum_map, ha] using hv

end DiscreteLogs

section StrongB3

variable {A : Type*}

/-- A strong `B₃` set: sums determine all three-element multisets supported on the set.
Thus repeated summands are allowed. -/
def IsStrongB3 [AddCommMonoid A] (S : Set A) : Prop :=
  ∀ s t : Multiset A, s.card = 3 → t.card = 3 →
    (∀ x ∈ s, x ∈ S) → (∀ x ∈ t, x ∈ S) → s.sum = t.sum → s = t

/-- Lift a multiset supported in the range of a function, preserving multiplicities. -/
lemma exists_multiset_map {ι : Type*} (f : ι → A) {s : Multiset A}
    (hs : ∀ x ∈ s, x ∈ Set.range f) : ∃ u : Multiset ι, u.map f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons x s ih =>
    obtain ⟨y, hy⟩ := hs x (Multiset.mem_cons_self x s)
    obtain ⟨u, hu⟩ := ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
    exact ⟨y ::ₘ u, by simp [hy, hu]⟩

/-- Transfer uniqueness for indexed multisets to the actual range of the indexing map. -/
theorem isStrongB3_range [AddCommMonoid A] {ι : Type*} (a : ι → A)
    (ha : ∀ s t : Multiset ι, s.card = 3 → t.card = 3 →
      (s.map a).sum = (t.map a).sum → s = t) : IsStrongB3 (Set.range a) := by
  intro s t hs ht hsm htm heq
  obtain ⟨u, rfl⟩ := exists_multiset_map a hsm
  obtain ⟨v, rfl⟩ := exists_multiset_map a htm
  exact congrArg (Multiset.map a) (ha u v (by simpa using hs) (by simpa using ht) heq)

end StrongB3

/-- Abstract cubic Bose–Chowla construction as a strong `B₃` set of natural numbers. -/
theorem isStrongB3_discreteLog_range {F K : Type*} [Field F] [Field K] [Algebra F K]
    {θ g : K} (hθ : (minpoly F θ).natDegree = 3) {a : F → ℕ}
    (ha : ∀ t, g ^ a t = θ + algebraMap F K t) : IsStrongB3 (Set.range a) := by
  apply isStrongB3_range
  intro s t hs ht heq
  exact cubic_discreteLog_unique hθ ha hs ht heq

section FiniteFieldConstruction

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- A cubic element does not belong to the base field. -/
lemma cubic_not_mem_base {θ : K} (hθ : (minpoly F θ).natDegree = 3) :
    θ ∉ (algebraMap F K).range := by
  intro h
  have := minpoly.natDegree_eq_one_iff.mpr h
  omega

/-- None of the translates used in the construction is zero. -/
lemma cubic_shift_ne_zero {θ : K} (hθ : (minpoly F θ).natDegree = 3) (t : F) :
    θ + algebraMap F K t ≠ 0 := by
  intro h
  apply cubic_not_mem_base hθ
  refine ⟨-t, ?_⟩
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- None of the translates is one, so their least nonnegative logarithms are positive. -/
lemma cubic_shift_ne_one {θ : K} (hθ : (minpoly F θ).natDegree = 3) (t : F) :
    θ + algebraMap F K t ≠ 1 := by
  intro h
  apply cubic_not_mem_base hθ
  refine ⟨1 - t, ?_⟩
  rw [map_sub, map_one]
  exact (eq_sub_of_add_eq h).symm

/-- A generator of the multiplicative group of a finite field also generates it over
the base field, so its minimal polynomial has the full extension degree. -/
theorem generator_minpoly_natDegree [Finite K] (g : Kˣ)
    (hg : ∀ u : Kˣ, u ∈ Subgroup.zpowers g) :
    (minpoly F (g : K)).natDegree = Module.finrank F K := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq F (g : K)).mp
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨n, hn⟩ := Set.mem_range.mp (hg (Units.mk0 x hx))
    have hxg : x = (g : K) ^ n := by
      simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using
        (congrArg (fun u : Kˣ ↦ (u : K)) hn).symm
    rw [hxg]
    exact zpow_mem (IntermediateField.mem_adjoin_simple_self F (g : K)) n

/-- Choose logarithms of all `θ + t` in the interval `[1, |K| - 2]`.
The only excluded residue is zero: it would exponentiate to one. -/
theorem exists_bounded_discreteLog [Finite K] {θ : K}
    (hθ : (minpoly F θ).natDegree = 3) (g : Kˣ)
    (hg : ∀ u : Kˣ, u ∈ Subgroup.zpowers g) :
    ∃ a : F → ℕ, (∀ t, 1 ≤ a t ∧ a t ≤ Nat.card K - 2) ∧
      (∀ t, (g : K) ^ a t = θ + algebraMap F K t) := by
  have hex : ∀ t : F, ∃ n : ℕ, (1 ≤ n ∧ n ≤ Nat.card K - 2) ∧
      (g : K) ^ n = θ + algebraMap F K t := by
    intro t
    let u : Kˣ := Units.mk0 (θ + algebraMap F K t) (cubic_shift_ne_zero hθ t)
    have hu : u ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg u)
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff u g).mp hu
    have he : (g : K) ^ (n % orderOf g) = θ + algebraMap F K t := by
      have hp : g ^ (n % orderOf g) = u := (pow_mod_orderOf g n).trans hn
      simpa only [Units.val_pow_eq_pow_val, u, Units.val_mk0] using
        congrArg (fun v : Kˣ ↦ (v : K)) hp
    have hlt : n % orderOf g < Nat.card K - 1 := by
      have ho : orderOf g = Nat.card K - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
      rw [← ho]
      exact Nat.mod_lt _ (orderOf_pos g)
    have hpos : n % orderOf g ≠ 0 := by
      intro hz
      apply cubic_shift_ne_one hθ t
      simpa only [hz, pow_zero] using he.symm
    exact ⟨n % orderOf g, ⟨by omega, by omega⟩, he⟩
  choose a hab ha using hex
  exact ⟨a, hab, ha⟩

/-- A cubic element of a finite extension gives a strong `B₃` subset of
`[1, |K| - 2]` with exactly `|F|` elements. -/
theorem exists_strongB3_of_cubic [Finite F] [Finite K] {θ : K}
    (hθ : (minpoly F θ).natDegree = 3) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card K - 2) ∧
      A.card = Nat.card F ∧ IsStrongB3 (A : Set ℕ) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨a, hab, ha⟩ := exists_bounded_discreteLog hθ g hg
  refine ⟨Finset.univ.image a, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr (hab t)
  · rw [Finset.card_image_of_injective _ (discreteLog_injective ha),
      Finset.card_univ, Fintype.card_eq_nat_card]
  · simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      isStrongB3_discreteLog_range hθ ha

/-- The Bose–Chowla lower construction in any finite extension of degree three. -/
theorem exists_strongB3_of_finrank_three [Finite F] [Finite K]
    (hdegree : Module.finrank F K = 3) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card K - 2) ∧
      A.card = Nat.card F ∧ IsStrongB3 (A : Set ℕ) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  exact exists_strongB3_of_cubic ((generator_minpoly_natDegree (F := F) g hg).trans hdegree)

end FiniteFieldConstruction

/-- For a finite field `F` of characteristic `p`, the cubic extension gives the lower
construction with `|F|` elements in `[1, |F|³ - 2]`. -/
theorem exists_strongB3_finiteField (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card F ^ 3 - 2) ∧
      A.card = Nat.card F ∧ IsStrongB3 (A : Set ℕ) := by
  simpa only [FiniteField.natCard_extension] using
    exists_strongB3_of_finrank_three (FiniteField.finrank_extension F p 3)

/-- The prime-power Bose–Chowla lower bound, with strong multiset uniqueness. -/
theorem exists_strongB3_primePower {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (q ^ 3 - 2) ∧
      A.card = q ∧ IsStrongB3 (A : Set ℕ) := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  simpa only [GaloisField.card p n hn.ne'] using
    exists_strongB3_finiteField (GaloisField p n) p

/-- In particular, the construction works for every prime. -/
theorem exists_strongB3_prime {p : ℕ} (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 2) ∧
      A.card = p ∧ IsStrongB3 (A : Set ℕ) :=
  exists_strongB3_primePower hp.isPrimePow

end BoseChowla


-- Kernel dependency audit for the abstract core and the final lower bounds.
#print axioms BoseChowla.multiset_eq_of_prod_shift_eq
#print axioms BoseChowla.cubic_prod_unique
#print axioms BoseChowla.cubic_discreteLog_unique
#print axioms BoseChowla.cubic_discreteLog_modEq_unique
#print axioms BoseChowla.exists_strongB3_primePower
#print axioms BoseChowla.exists_strongB3_prime