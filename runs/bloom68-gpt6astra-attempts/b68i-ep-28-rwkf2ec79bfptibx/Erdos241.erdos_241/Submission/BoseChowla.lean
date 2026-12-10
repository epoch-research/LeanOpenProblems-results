import FormalConjecturesUtil

/-!
# Finite Bose–Chowla sets of order three

A standalone finite construction, independent of `Submission.Spec` and of any
asymptotic conjecture. Repeated elements in the three-term sums are allowed.

The proof follows the Bose–Chowla argument in Section 2 of arXiv:2104.12711
(the supplied source `/corpus/src/2104.12711/2104.12711.tex`, lines 128ff).
A generator of the multiplicative group of a cubic finite-field extension
has degree three. Discrete logarithms of `θ - t` give the set. Equality of
three-term sums modulo the group order gives equal products at `θ`; the
difference of the two monic cubic polynomials has degree at most two, so it
vanishes identically, and taking roots recovers the multisets.

Main results:
* `exists_modularStrongB3_of_finrank_three`: any finite field extension of degree three;
* `exists_modularStrongB3_finiteField`: any finite field, constructing the extension;
* `exists_modularStrongB3_prime`: the modular theorem for every prime;
* `exists_strongB3_prime`: the corresponding integer three-term-sum theorem.

No asymptotic statement or assertion about `Erdos241.f` is used or proved here.
-/

namespace BoseChowla

open Polynomial

/-- Uniqueness, up to permutation, of all three-term sums from `A`.
The multisets may contain repeated elements. -/
def StrongB3 (A : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, s.card = 3 → t.card = 3 →
    (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t

/-- The stronger version in which equality of sums is only required modulo `N`. -/
def ModularStrongB3 (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, s.card = 3 → t.card = 3 →
    (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → Nat.ModEq N s.sum t.sum → s = t

theorem ModularStrongB3.strongB3 {N : ℕ} {A : Finset ℕ}
    (h : ModularStrongB3 N A) : StrongB3 A := by
  intro s t hs ht hsa hta heq
  apply h s t hs ht hsa hta
  exact heq ▸ Nat.ModEq.refl _

section Algebraic

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The algebraic heart of Bose–Chowla: at an element of degree three,
products of three linear factors determine their root multisets. -/
theorem multiset_eq_of_prod_sub_eq (θ : E)
    (hθ : (minpoly F θ).natDegree = 3)
    (s t : Multiset F) (hs : s.card = 3) (ht : t.card = 3)
    (heq : (s.map (fun x => θ - algebraMap F E x)).prod =
      (t.map (fun x => θ - algebraMap F E x)).prod) : s = t := by
  let P : Multiset F → F[X] := fun m => (m.map (fun x => X - C x)).prod
  have hm (m : Multiset F) (hc : m.card = 3) : (P m).IsMonicOfDegree 3 := by
    constructor
    · exact (natDegree_multiset_prod_X_sub_C_eq_card m).trans hc
    · exact monic_multiset_prod_of_monic m _ (fun x _ => monic_X_sub_C x)
  have heval (m : Multiset F) : aeval θ (P m) =
      (m.map (fun x => θ - algebraMap F E x)).prod := by
    simp only [P, map_multiset_prod, Multiset.map_map, Function.comp_def,
      map_sub, aeval_X, aeval_C]
  have hzero : P s - P t = 0 := by
    by_contra hn
    have hdvd : minpoly F θ ∣ P s - P t :=
      minpoly.dvd F θ (by rw [map_sub, heval, heval, heq, sub_self])
    have hle := natDegree_le_of_dvd hdvd hn
    have hlt := (hm s hs).natDegree_sub_lt (by decide : 3 ≠ 0) (hm t ht)
    rw [hθ] at hle
    omega
  have hp : P s = P t := sub_eq_zero.mp hzero
  have hr := congrArg Polynomial.roots hp
  simpa only [P, roots_multiset_prod_X_sub_C] using hr

/-- A generator of the nonzero elements of a finite field generates every
field extension structure on it. -/
theorem adjoin_generator_eq_top (g : Eˣ)
    (hg : ∀ x : Eˣ, x ∈ Subgroup.zpowers g) :
    IntermediateField.adjoin F {(g : E)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · subst x
    exact (IntermediateField.adjoin F {(g : E)}).zero_mem
  · obtain ⟨n, hn⟩ := Set.mem_range.mp (hg (Units.mk0 x hx))
    rw [show x = (g : E) ^ n by norm_cast; rw [hn, Units.val_mk0]]
    exact zpow_mem (IntermediateField.mem_adjoin_simple_self F (g : E)) n

/-- Degree three excludes every element of the base field. -/
theorem ne_algebraMap_of_degree_three (θ : E)
    (hθ : (minpoly F θ).natDegree = 3) (x : F) : θ ≠ algebraMap F E x := by
  intro h
  rw [h, minpoly.eq_X_sub_C E x, natDegree_X_sub_C] at hθ
  norm_num at hθ

end Algebraic

/-- Exponentiation turns a multiset sum of exponents into a multiset product. -/
theorem pow_sum_map {α M : Type*} [CommMonoid M] (g : M) (a : α → ℕ)
    (s : Multiset α) :
    g ^ (s.map a).sum = (s.map (fun x => g ^ a x)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [pow_add, ih]

/-- Transfer uniqueness for labelled multisets to the image set of labels. -/
theorem modularStrongB3_image {α : Type*} [Fintype α] [Nonempty α]
    {N : ℕ} (a : α → ℕ)
    (h : ∀ s t : Multiset α, s.card = 3 → t.card = 3 →
      Nat.ModEq N (s.map a).sum (t.map a).sum → s = t) :
    ModularStrongB3 N (Finset.univ.image a) := by
  classical
  intro s t hs ht hsa hta hmod
  let b : ℕ → α := Function.invFun a
  have hmap (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ Finset.univ.image a) :
      (m.map b).map a = m := by
    rw [Multiset.map_map]
    calc
      m.map (a ∘ b) = m.map id := Multiset.map_congr rfl (by
        intro x hx
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (hm x hx)
        exact Function.invFun_eq ⟨y, hy⟩)
      _ = m := Multiset.map_id m
  have heq : s.map b = t.map b := h _ _ (by simpa using hs) (by simpa using ht)
    (by simpa only [hmap s hsa, hmap t hta] using hmod)
  have := congrArg (Multiset.map a) heq
  simpa only [hmap s hsa, hmap t hta] using this

section FiniteField

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]

omit [Finite F] in
/-- The logarithms used in the finite Bose–Chowla construction, with their
positive bounds, injectivity, and uniqueness of three-term sums modulo `#E - 1`. -/
theorem exists_logarithms (hdegree : Module.finrank F E = 3) :
    ∃ a : F → ℕ, Function.Injective a ∧
      (∀ x, a x ∈ Finset.Icc 1 (Nat.card E - 2)) ∧
      (∀ s t : Multiset F, s.card = 3 → t.card = 3 →
        Nat.ModEq (Nat.card E - 1) (s.map a).sum (t.map a).sum → s = t) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hθ : (minpoly F (g : E)).natDegree = 3 :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq F (g : E)).mp
      (adjoin_generator_eq_top g hg)).trans hdegree
  have hne := ne_algebraMap_of_degree_three (g : E) hθ
  have horder : orderOf g = Nat.card E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hex (x : F) : ∃ n : ℕ, n < Nat.card E - 1 ∧
      (g : E) ^ n = (g : E) - algebraMap F E x := by
    let u : Eˣ := Units.mk0 ((g : E) - algebraMap F E x) (sub_ne_zero.mpr (hne x))
    obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp
      (mem_zpowers_iff_mem_range_orderOf.mp (hg u))
    refine ⟨n, ?_, ?_⟩
    · have hlt := Finset.mem_range.mp hn
      rwa [horder] at hlt
    · simpa only [u, Units.val_pow_eq_pow_val, Units.val_mk0] using congrArg Units.val heq
  choose a hlt ha using hex
  have hinj : Function.Injective a := by
    intro x y hxy
    apply (algebraMap F E).injective
    have heq : (g : E) - algebraMap F E x = (g : E) - algebraMap F E y := by
      rw [← ha x, ← ha y, hxy]
    simpa only [sub_right_inj] using heq
  have hpos (x : F) : 1 ≤ a x := by
    have hn : a x ≠ 0 := by
      intro hz
      have heq : (g : E) - algebraMap F E x = 1 := by rw [← ha x, hz, pow_zero]
      apply hne (x + 1)
      simpa only [map_add, map_one, add_comm] using (sub_eq_iff_eq_add.mp heq)
    omega
  refine ⟨a, hinj, ?_, ?_⟩
  · intro x
    exact Finset.mem_Icc.mpr ⟨hpos x, by have := hlt x; omega⟩
  · intro s t hs ht hmod
    have hpow : (g : E) ^ (Nat.card E - 1) = 1 := by
      have h := congrArg Units.val (pow_orderOf_eq_one g)
      simpa only [Units.val_pow_eq_pow_val, horder, Units.val_one] using h
    apply multiset_eq_of_prod_sub_eq (g : E) hθ s t hs ht
    have heq := pow_eq_pow_of_modEq hmod hpow
    simpa only [pow_sum_map, ha] using heq

/-- Bose–Chowla for an arbitrary finite field extension of degree three,
with integer representatives in the interval `1, …, #F³ - 2`. -/
theorem exists_modularStrongB3_of_finrank_three (hdegree : Module.finrank F E = 3) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card F ^ 3 - 2) ∧
      A.card = Nat.card F ∧ ModularStrongB3 (Nat.card F ^ 3 - 1) A := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨a, hinj, hbounds, hsum⟩ := exists_logarithms F E hdegree
  have hcard : Nat.card E = Nat.card F ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := F), hdegree]
  rw [hcard] at hbounds hsum
  refine ⟨Finset.univ.image a, ?_, ?_, modularStrongB3_image a hsum⟩
  · intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact hbounds x
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]

end FiniteField

/-- Every finite field supplies a Bose–Chowla set of its cardinality. -/
theorem exists_modularStrongB3_finiteField (F : Type*) [Field F] [Finite F] :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card F ^ 3 - 2) ∧
      A.card = Nat.card F ∧ ModularStrongB3 (Nat.card F ^ 3 - 1) A := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  let : CharP F p := hchar
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact exists_modularStrongB3_of_finrank_three F (FiniteField.Extension F p 3)
    (FiniteField.finrank_extension F p 3)

/-- The modular finite Bose–Chowla theorem for every prime `p`. -/
theorem exists_modularStrongB3_prime (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 2) ∧
      A.card = p ∧ ModularStrongB3 (p ^ 3 - 1) A := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.card_zmod] using
    exists_modularStrongB3_of_finrank_three (ZMod p) (GaloisField p 3)
      (GaloisField.finrank p (by decide : 3 ≠ 0))

/-- For every prime `p` there are `p` positive integers at most `p³ - 2`
whose length-three multiset sums are all distinct. -/
theorem exists_strongB3_prime (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 2) ∧
      A.card = p ∧ StrongB3 A := by
  obtain ⟨A, hsub, hcard, hmod⟩ := exists_modularStrongB3_prime p hp
  exact ⟨A, hsub, hcard, hmod.strongB3⟩

end BoseChowla
