import FormalConjecturesUtil

/-!
# The Bose–Chowla construction for three-term sums

This file is independent of the conjectural asymptotic statement.  It proves
that, for every prime power `q`, there is a `q`-element subset of `{1, …, q³}`
with unique three-term multiset sums.  Repeated summands are allowed.

The algebraic argument cancels the leading terms of two monic polynomials and
then recovers the input multisets from their roots.  A cubic finite-field
extension and a generator of its multiplicative group supply the exponents.

## Main results

* `multiset_eq_of_exponent_sum_eq`: the algebraic core for arbitrary degree;
* `cubic_multiset_eq_of_exponent_sum_eq`: its degree-three specialization;
* `exists_b3_of_cubic_extension`: construction from a supplied cubic extension;
* `exists_b3_of_finite_field`: construction for the size of any finite field;
* `exists_b3_of_prime` and `exists_b3_of_prime_power`: natural-number conclusions.

These are lower-bound constructions, not a sharp asymptotic formula for the
maximum size of a set with unique three-term sums.
-/

namespace BoseChowla

open Polynomial

section AlgebraicCore

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Two monic polynomials of the same degree, at most the degree of the
minimal polynomial of `θ`, are equal if their values at `θ` are equal. -/
theorem monic_eq_of_aeval_eq (θ : K) {p q : F[X]}
    (hp : p.Monic) (hq : q.Monic) (hdeg : p.degree = q.degree)
    (hbound : p.degree ≤ (minpoly F θ).degree)
    (heval : aeval θ p = aeval θ q) : p = q := by
  by_contra hne
  have hz : aeval θ (p - q) = 0 := by simpa using sub_eq_zero.mpr heval
  have hlo := minpoly.degree_le_of_ne_zero F θ (sub_ne_zero.mpr hne) hz
  have hhi := degree_sub_lt_left hdeg hp.ne_zero
    (hp.leadingCoeff.trans hq.leadingCoeff.symm)
  exact (hhi.trans_le hbound).not_ge hlo

/-- The algebraic Bose–Chowla argument, stated for arbitrary multiset size.
It requires no finiteness assumption on either field. -/
theorem multiset_eq_of_prod_sub_eq (θ : K) {r : ℕ}
    (hθ : (minpoly F θ).degree = (r : WithBot ℕ))
    {s t : Multiset F} (hs : s.card = r) (ht : t.card = r)
    (heq : (s.map (fun x => θ - algebraMap F K x)).prod =
      (t.map (fun x => θ - algebraMap F K x)).prod) : s = t := by
  let p : F[X] := (s.map (fun x => X - C x)).prod
  let q : F[X] := (t.map (fun x => X - C x)).prod
  have hp : p.Monic := monic_multisetProd_X_sub_C s
  have hq : q.Monic := monic_multisetProd_X_sub_C t
  have hpd : p.degree = (r : WithBot ℕ) := by
    rw [degree_eq_natDegree hp.ne_zero]
    simp [p, hs]
  have hqd : q.degree = (r : WithBot ℕ) := by
    rw [degree_eq_natDegree hq.ne_zero]
    simp [q, ht]
  have hpq : p = q := monic_eq_of_aeval_eq θ hp hq (hpd.trans hqd.symm)
    (by rw [hpd, hθ]) (by simpa [p, q, map_multiset_prod, Multiset.map_map] using heq)
  have := congrArg Polynomial.roots hpq
  simpa [p, q] using this

/-- The same algebraic argument with the usual translates `θ + x`. -/
theorem multiset_eq_of_prod_add_eq (θ : K) {r : ℕ}
    (hθ : (minpoly F θ).degree = (r : WithBot ℕ))
    {s t : Multiset F} (hs : s.card = r) (ht : t.card = r)
    (heq : (s.map (fun x => θ + algebraMap F K x)).prod =
      (t.map (fun x => θ + algebraMap F K x)).prod) : s = t := by
  apply Multiset.map_injective (neg_injective : Function.Injective (Neg.neg : F → F))
  apply multiset_eq_of_prod_sub_eq θ hθ
    (by simpa using hs) (by simpa using ht)
  simpa [Multiset.map_map, Function.comp_def] using heq

/-- Products of powers turn multiset sums of exponents into single powers. -/
theorem prod_map_pow {M : Type*} [CommMonoid M] (g : M)
    {ι : Type*} (a : ι → ℕ) (s : Multiset ι) :
    (s.map (fun x => g ^ a x)).prod = g ^ (s.map a).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih => simp [ih, pow_add]

/-- Algebraic uniqueness of exponent multisets.  Primitivity of `g` is
needed only to produce the exponents, not for this uniqueness theorem. -/
theorem multiset_eq_of_exponent_sum_eq (θ g : K) {r : ℕ}
    (hθ : (minpoly F θ).degree = (r : WithBot ℕ))
    (a : F → ℕ) (ha : ∀ x, g ^ a x = θ + algebraMap F K x)
    {s t : Multiset F} (hs : s.card = r) (ht : t.card = r)
    (heq : (s.map a).sum = (t.map a).sum) : s = t := by
  apply multiset_eq_of_prod_add_eq θ hθ hs ht
  simp_rw [← ha, prod_map_pow, heq]

/-- The degree-three specialization, with the degree hypothesis expressed
using `natDegree`. -/
theorem cubic_multiset_eq_of_exponent_sum_eq (θ g : K)
    (hθ : (minpoly F θ).natDegree = 3)
    (a : F → ℕ) (ha : ∀ x, g ^ a x = θ + algebraMap F K x)
    {s t : Multiset F} (hs : s.card = 3) (ht : t.card = 3)
    (heq : (s.map a).sum = (t.map a).sum) : s = t := by
  have hnz : minpoly F θ ≠ 0 := by
    intro hz
    simp [hz] at hθ
  apply multiset_eq_of_exponent_sum_eq θ g
    (by rw [degree_eq_natDegree hnz, hθ]) a ha hs ht heq

end AlgebraicCore

section Exponents

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Distinct translates give distinct exponents, independently of any
minimal-polynomial or primitivity assumption. -/
theorem exponent_injective (θ g : K) (a : F → ℕ)
    (ha : ∀ x, g ^ a x = θ + algebraMap F K x) : Function.Injective a := by
  intro x y hxy
  apply (algebraMap F K).injective
  apply add_left_cancel (a := θ)
  rw [← ha, ← ha, hxy]

/-- A generator of the multiplicative group of a finite field supplies
positive, bounded exponents for the translates of a degree-three element. -/
theorem exists_bounded_exponents [Finite K] (θ : K)
    (hθ : (minpoly F θ).natDegree = 3) :
    ∃ (g : K) (a : F → ℕ),
      (∀ x, 1 ≤ a x ∧ a x < Nat.card K - 1) ∧
      (∀ x, g ^ a x = θ + algebraMap F K x) := by
  classical
  have hnot : θ ∉ (algebraMap F K).range := by
    intro hm
    have h := minpoly.natDegree_eq_one_iff.mpr hm
    omega
  have hzero (x : F) : θ + algebraMap F K x ≠ 0 := by
    intro hx
    apply hnot
    refine ⟨-x, ?_⟩
    simpa only [map_neg] using (eq_neg_of_add_eq_zero_left hx).symm
  have hone (x : F) : θ + algebraMap F K x ≠ 1 := by
    intro hx
    apply hnot
    refine ⟨1 - x, ?_⟩
    simpa only [map_sub, map_one] using (eq_sub_of_add_eq hx).symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have horder : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hex (x : F) : ∃ n : ℕ, 1 ≤ n ∧ n < Nat.card K - 1 ∧
      (g : K) ^ n = θ + algebraMap F K x := by
    let u : Kˣ := Units.mk0 (θ + algebraMap F K x) (hzero x)
    have hu : u ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg u)
    obtain ⟨n, hn⟩ := hu
    have hp : (g : K) ^ (n % orderOf g) = θ + algebraMap F K x := by
      simpa only [Units.val_pow_eq_pow_val, u, Units.val_mk0] using
        congrArg Units.val ((pow_mod_orderOf g n).trans hn)
    have hnz : n % orderOf g ≠ 0 := by
      intro hz
      rw [hz, pow_zero] at hp
      exact hone x hp.symm
    refine ⟨n % orderOf g, Nat.one_le_iff_ne_zero.mpr hnz, ?_, hp⟩
    rw [← horder]
    exact Nat.mod_lt n (orderOf_pos g)
  choose a hapos halt hapow using hex
  exact ⟨g, a, fun x => ⟨hapos x, halt x⟩, hapow⟩

/-- The image of the exponent map has the explicit supported-multiset
uniqueness property for three-term sums. -/
theorem exponent_image_unique_sums [Fintype F] (θ g : K)
    (hθ : (minpoly F θ).natDegree = 3)
    (a : F → ℕ) (ha : ∀ x, g ^ a x = θ + algebraMap F K x) :
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = 3 → m₂.card = 3 →
      (∀ x ∈ m₁, x ∈ Finset.univ.image a) →
      (∀ x ∈ m₂, x ∈ Finset.univ.image a) →
      m₁.sum = m₂.sum → m₁ = m₂ := by
  classical
  intro m₁ m₂ hm₁ hm₂ hs₁ hs₂ heq
  let b : ℕ → F := Function.invFun a
  have hback (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ Finset.univ.image a) :
      (m.map b).map a = m := by
    rw [Multiset.map_map]
    calc
      m.map (a ∘ b) = m.map id := by
        apply Multiset.map_congr rfl
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hm x hx)
        exact Function.apply_invFun_apply
      _ = m := Multiset.map_id m
  have h₁ := hback m₁ hs₁
  have h₂ := hback m₂ hs₂
  have hfields : m₁.map b = m₂.map b :=
    cubic_multiset_eq_of_exponent_sum_eq θ g hθ a ha
      (by simpa using hm₁) (by simpa using hm₂) (by rwa [h₁, h₂])
  exact h₁.symm.trans ((congrArg (Multiset.map a) hfields).trans h₂)

end Exponents

section FiniteFields

/-- Bose–Chowla from a finite cubic field extension.  This conclusion uses
the explicit multiset predicate, including repetitions among the summands. -/
theorem exists_b3_of_cubic_extension (F K : Type*) [Field F] [Field K]
    [Algebra F K] [Fintype F] [Finite K] [FiniteDimensional F K]
    (hdim : Module.finrank F K = 3) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (Fintype.card F ^ 3) ∧
      A.card = Fintype.card F ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top F K
  have hdegree : (minpoly F θ).natDegree = 3 :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq F θ).mp hθ).trans hdim
  obtain ⟨g, a, hb, ha⟩ := exists_bounded_exponents θ hdegree
  have hc : Nat.card K = Fintype.card F ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := K), hdim, Nat.card_eq_fintype_card]
  refine ⟨Finset.univ.image a, ?_, ?_, exponent_image_unique_sums θ g hdegree a ha⟩
  · intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_Icc.mpr
    have hx := hb x
    rw [hc] at hx
    exact ⟨hx.1, by omega⟩
  · rw [Finset.card_image_of_injective _ (exponent_injective θ g a ha), Finset.card_univ]

/-- The construction over an arbitrary finite field, with a cubic extension
provided by `FiniteField.Extension`. -/
theorem exists_b3_of_finite_field (F : Type*) [Field F] [Fintype F] :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (Fintype.card F ^ 3) ∧
      A.card = Fintype.card F ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  let p := ringChar F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact exists_b3_of_cubic_extension F (FiniteField.Extension F p 3)
    (FiniteField.finrank_extension F p 3)

/-- For every prime `p`, there is a `p`-element subset of `{1, …, p³}`
whose three-term multiset sums are unique. -/
theorem exists_b3_of_prime (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (p ^ 3) ∧ A.card = p ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [ZMod.card] using exists_b3_of_cubic_extension (ZMod p) (GaloisField p 3)
    (GaloisField.finrank p (by decide))

/-- The classical Bose–Chowla `B₃` lower-bound construction for every prime
power `q`.  No conjectural asymptotic statement is used. -/
theorem exists_b3_of_prime_power (q : ℕ) (hq : IsPrimePow q) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (q ^ 3) ∧ A.card = q ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  simpa only [hc] using exists_b3_of_finite_field (GaloisField p n)

end FiniteFields

end BoseChowla
