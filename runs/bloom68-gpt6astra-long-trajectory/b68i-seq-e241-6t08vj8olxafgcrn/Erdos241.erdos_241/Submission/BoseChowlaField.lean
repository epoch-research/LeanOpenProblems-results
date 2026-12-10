import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic

/-!
# Finite-field and discrete-logarithm data for Bose--Chowla

This file constructs a cubic extension of any finite field and chooses a
multiplicative generator. Its minimal polynomial has degree three. Every
`θ + t` has a discrete logarithm in `[0, q ^ 3 - 2]`; the logarithms are
injective, and equality of their multiset sums implies equality of the
corresponding products in the extension field.

`CubicData` is the interface for the algebraic uniqueness argument. Its
`integerSet` has cardinality `q` and lies in `[1, q ^ 3 - 1]`. The entries
are the logarithms plus one, so equal sums of equally sized multisets still
give equal products. `cubicData` constructs the data over any finite field
of specified prime characteristic, and `primePowerData` specializes to
`q = p ^ k` with `k ≠ 0`.

This module is independent of `Submission.Spec` and `Submission.BoseChowlaCore`.
It supplies the finite-field part of the known lower construction, not the
unsolved sharp asymptotic conjecture.
-/

set_option autoImplicit false

noncomputable section

namespace BoseChowlaField

section MultiplicativeGenerator

variable (L : Type*) [Field L] [Finite L]

/-- A generator of the multiplicative group of a finite field. -/
def primitiveUnit : Lˣ :=
  (IsCyclic.exists_monoid_generator (α := Lˣ)).choose

theorem primitiveUnit_generates (u : Lˣ) : u ∈ Submonoid.powers (primitiveUnit L) :=
  (IsCyclic.exists_monoid_generator (α := Lˣ)).choose_spec u

/-- The chosen generator has the full multiplicative order. -/
theorem primitiveUnit_order : orderOf (primitiveUnit L) = Nat.card L - 1 := by
  rw [orderOf_eq_card_of_forall_mem_powers (primitiveUnit_generates L), Nat.card_units]

/-- Every nonzero element has a representative exponent below `#L - 1`. -/
theorem exists_bounded_power (u : Lˣ) :
    ∃ e : ℕ, e < Nat.card L - 1 ∧ primitiveUnit L ^ e = u := by
  obtain ⟨n, hn⟩ := primitiveUnit_generates L u
  refine ⟨n % orderOf (primitiveUnit L), ?_, ?_⟩
  · rw [← primitiveUnit_order L]
    exact Nat.mod_lt _ (isOfFinOrder_of_finite (primitiveUnit L)).orderOf_pos
  · exact (pow_mod_orderOf _ _).trans hn

variable (K : Type*) [Field K] [Algebra K L]

/-- A multiplicative generator also generates the entire field extension. -/
theorem primitiveUnit_adjoin_eq_top :
    IntermediateField.adjoin K {(primitiveUnit L : L)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact (IntermediateField.adjoin K {(primitiveUnit L : L)}).zero_mem
  · obtain ⟨n, hn⟩ := primitiveUnit_generates L (Units.mk0 x hx)
    have heq : (primitiveUnit L : L) ^ n = x := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hn
    rw [← heq]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self K (primitiveUnit L : L)) n

/-- Integrality of the generator over any base field. -/
theorem primitiveUnit_isIntegral : IsIntegral K (primitiveUnit L : L) := by
  let : Module.Finite K L := Module.Finite.of_finite
  exact IsIntegral.of_finite K _

/-- The minimal-polynomial degree is the full extension degree. -/
theorem primitiveUnit_minpoly_natDegree :
    (minpoly K (primitiveUnit L : L)).natDegree = Module.finrank K L := by
  let : Module.Finite K L := Module.Finite.of_finite
  exact (Field.primitive_element_iff_minpoly_natDegree_eq K _).mp
    (primitiveUnit_adjoin_eq_top L K)

/-- In a nontrivial extension no shifted parameter is zero. -/
theorem primitiveUnit_add_ne_zero (hdegree : 1 < Module.finrank K L) (t : K) :
    (primitiveUnit L : L) + algebraMap K L t ≠ 0 := by
  intro hzero
  have hmem : (primitiveUnit L : L) ∈ (algebraMap K L).range := by
    refine ⟨-t, ?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hzero).symm
  have hdeg := (minpoly.natDegree_eq_one_iff).mpr hmem
  rw [primitiveUnit_minpoly_natDegree L K] at hdeg
  omega

end MultiplicativeGenerator

/-- All field and logarithm data needed by the cubic Bose--Chowla argument.
The base field is embedded into the extension by `algebraMap K L`. -/
structure CubicData (K L : Type*) [Field K] [Field L] [Algebra K L] (q : ℕ) where
  card_base : Nat.card K = q
  card_extension : Nat.card L = q ^ 3
  theta : Lˣ
  order_theta : orderOf theta = q ^ 3 - 1
  integral_theta : IsIntegral K (theta : L)
  degree_theta : (minpoly K (theta : L)).natDegree = 3
  exponent : K → ℕ
  exponent_lt : ∀ t, exponent t < q ^ 3 - 1
  pow_exponent : ∀ t, (theta : L) ^ exponent t = (theta : L) + algebraMap K L t

namespace CubicData

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {q : ℕ}
variable (D : CubicData K L q)

/-- Primitivity expressed using Mathlib's root-of-unity predicate. -/
theorem isPrimitiveRoot_theta : IsPrimitiveRoot D.theta (q ^ 3 - 1) :=
  IsPrimitiveRoot.iff_orderOf.mpr D.order_theta

/-- Every shifted parameter lies in the multiplicative group. -/
theorem theta_add_ne_zero (t : K) : (D.theta : L) + algebraMap K L t ≠ 0 := by
  rw [← D.pow_exponent]
  exact pow_ne_zero _ D.theta.ne_zero

/-- An actual subfield of `L` representing the embedded base field. -/
def baseSubfield (_D : CubicData K L q) : Subfield L := (algebraMap K L).fieldRange

/-- The embedded base subfield has cardinality `q`. -/
theorem card_baseSubfield : Nat.card D.baseSubfield = q := by
  change Nat.card (algebraMap K L).fieldRange = q
  rw [← Nat.card_congr (algebraMap K L).rangeRestrictFieldEquiv.toEquiv]
  exact D.card_base

/-- The logarithms have the requested closed-interval bound. -/
theorem exponent_mem_Icc (t : K) : D.exponent t ∈ Finset.Icc 0 (q ^ 3 - 2) := by
  have hlt := D.exponent_lt t
  simp only [Finset.mem_Icc]
  omega

/-- Distinct parameters give distinct integer logarithms. -/
theorem exponent_injective : Function.Injective D.exponent := by
  intro a b hab
  apply (algebraMap K L).injective
  apply add_left_cancel (a := (D.theta : L))
  rw [← D.pow_exponent, ← D.pow_exponent, hab]

/-- Exponentiating a multiset sum gives the corresponding multiset product.
There is no distinctness hypothesis on the parameters. -/
theorem pow_sum_exponent (s : Multiset K) :
    (D.theta : L) ^ (s.map D.exponent).sum =
      (s.map fun t => (D.theta : L) + algebraMap K L t).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, pow_add,
      D.pow_exponent, ih]

/-- Equality of integer logarithm sums implies equality of field products. -/
theorem prod_eq_of_sum_exponent_eq {s t : Multiset K}
    (heq : (s.map D.exponent).sum = (t.map D.exponent).sum) :
    (s.map fun a => (D.theta : L) + algebraMap K L a).prod =
      (t.map fun a => (D.theta : L) + algebraMap K L a).prod := by
  rw [← D.pow_sum_exponent, ← D.pow_sum_exponent, heq]

/-- Shift the integer logarithms by one to make the interval start at one. -/
def shiftedExponent (t : K) : ℕ := D.exponent t + 1

theorem shiftedExponent_injective : Function.Injective D.shiftedExponent := by
  intro a b hab
  apply D.exponent_injective
  exact Nat.add_right_cancel hab

theorem sum_shiftedExponent (s : Multiset K) :
    (s.map D.shiftedExponent).sum = (s.map D.exponent).sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih,
      shiftedExponent]
    omega

/-- A common shift of the logarithms cancels for equally sized multisets.
In particular this applies to two multisets of cardinality three. -/
theorem prod_eq_of_sum_shiftedExponent_eq {s t : Multiset K}
    (hcard : s.card = t.card)
    (heq : (s.map D.shiftedExponent).sum = (t.map D.shiftedExponent).sum) :
    (s.map fun a => (D.theta : L) + algebraMap K L a).prod =
      (t.map fun a => (D.theta : L) + algebraMap K L a).prod := by
  apply D.prod_eq_of_sum_exponent_eq
  rw [D.sum_shiftedExponent, D.sum_shiftedExponent, hcard] at heq
  exact Nat.add_right_cancel heq

variable [Finite K]

/-- The candidate integer set in the Bose--Chowla lower construction. -/
def integerSet : Finset ℕ :=
  letI := Fintype.ofFinite K
  Finset.univ.image D.shiftedExponent

/-- The candidate set has exactly as many elements as the base field. -/
theorem card_integerSet : D.integerSet.card = q := by
  let := Fintype.ofFinite K
  rw [integerSet, Finset.card_image_of_injective _ D.shiftedExponent_injective,
    Finset.card_univ, ← Nat.card_eq_fintype_card, D.card_base]

/-- The candidate set lies in the desired integer interval. -/
theorem integerSet_subset : D.integerSet ⊆ Finset.Icc 1 (q ^ 3 - 1) := by
  let := Fintype.ofFinite K
  intro x hx
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
  have hlt := D.exponent_lt t
  simp only [Finset.mem_Icc, shiftedExponent]
  omega

/-- A multiset supported on the integer set lifts to a parameter multiset.
This preserves multiplicities and is the interface for the algebraic core. -/
theorem exists_multiset_map_eq {m : Multiset ℕ}
    (hm : ∀ x ∈ m, x ∈ D.integerSet) :
    ∃ s : Multiset K, s.map D.shiftedExponent = m := by
  let := Fintype.ofFinite K
  revert hm
  induction m using Multiset.induction_on with
  | empty =>
      intro _
      exact ⟨0, by simp⟩
  | @cons a m ih =>
      intro hm
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (hm a (Multiset.mem_cons_self _ _))
      obtain ⟨s, hs⟩ := ih (fun x hx => hm x (Multiset.mem_cons.mpr (Or.inr hx)))
      exact ⟨t ::ₘ s, by simp only [Multiset.map_cons, ht, hs]⟩

end CubicData

section Construction

variable (K : Type*) [Field K] [Finite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Mathlib's degree-three extension of the finite base field. -/
abbrev CubicExtension := FiniteField.Extension K p 3

theorem card_cubicExtension : Nat.card (CubicExtension K p) = Nat.card K ^ 3 :=
  FiniteField.natCard_extension K p 3

theorem finrank_cubicExtension : Module.finrank K (CubicExtension K p) = 3 :=
  FiniteField.finrank_extension K p 3

/-- Construct all cubic Bose--Chowla field/logarithm data over a finite field. -/
def cubicData : CubicData K (CubicExtension K p) (Nat.card K) := by
  let L := CubicExtension K p
  have hdegree : Module.finrank K L = 3 := finrank_cubicExtension K p
  have hcard : Nat.card L = Nat.card K ^ 3 := card_cubicExtension K p
  have hne (t : K) : (primitiveUnit L : L) + algebraMap K L t ≠ 0 :=
    primitiveUnit_add_ne_zero L K (by omega) t
  have hlogs (t : K) : ∃ e : ℕ, e < Nat.card K ^ 3 - 1 ∧
      (primitiveUnit L : L) ^ e = (primitiveUnit L : L) + algebraMap K L t := by
    obtain ⟨e, he, hpow⟩ := exists_bounded_power L
      (Units.mk0 ((primitiveUnit L : L) + algebraMap K L t) (hne t))
    refine ⟨e, by simpa only [hcard] using he, ?_⟩
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val hpow
  choose e he hpow using hlogs
  exact
    { card_base := rfl
      card_extension := hcard
      theta := primitiveUnit L
      order_theta := (primitiveUnit_order L).trans (congrArg (· - 1) hcard)
      integral_theta := primitiveUnit_isIntegral L K
      degree_theta := (primitiveUnit_minpoly_natDegree L K).trans hdegree
      exponent := e
      exponent_lt := he
      pow_exponent := hpow }

end Construction

/-- The construction for every positive prime-power cardinality `q = p ^ k`. -/
def primePowerData (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    CubicData (GaloisField p k) (CubicExtension (GaloisField p k) p) (p ^ k) := by
  simpa only [GaloisField.card p k hk] using cubicData (GaloisField p k) p

/-- The simpler prime-cardinality specialization with base field `ZMod p`. -/
def primeData (p : ℕ) [Fact p.Prime] :
    CubicData (ZMod p) (CubicExtension (ZMod p) p) p := by
  convert! cubicData (ZMod p) p using 1 <;>
    first | subsingleton | simp only [Nat.card_zmod]

end BoseChowlaField
