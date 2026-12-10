module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.NormNum

/-!
# Strong B₃ sets from finite fields

The Bose–Chowla construction gives a set of `q` positive integers in
`Finset.Icc 1 (q ^ 3 - 2)` whose sums of three terms, with repetitions allowed,
determine the multiset of summands.  The construction uses a generator of the
multiplicative group of a degree-three extension of a finite field of size `q`.

## Main results

* `exists_strongB3_of_finrank`: the construction for a given degree-three extension.
* `exists_strongB3`: the construction for any finite field, constructing the extension.
* `exists_strongB3_prime_pow`: cardinality `p ^ k` for every prime `p` and `k > 0`.
* `exists_strongB3_two_pow`: cardinality `2 ^ k` for every `k > 0`.
* `exists_strongB3_prime`: cardinality `p` for every prime `p`.
* `exists_strongB3_of_isPrimePow`: the fully expanded statement for a prime power `q`.
-/

@[expose] public section

namespace Erdos241.BoseChowla

/-- Uniqueness of three-term sums, allowing repeated summands. -/
def StrongB3 (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- The algebraic rigidity underlying the Bose–Chowla construction. -/
theorem bose_chowla_product_rigidity
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (θ : L) (hdeg : (minpoly K θ).natDegree = 3)
    (s t : Multiset K) (hs : s.card = 3) (ht : t.card = 3)
    (heval : (s.map (fun a => θ - algebraMap K L a)).prod =
      (t.map (fun a => θ - algebraMap K L a)).prod) : s = t := by
  classical
  let p : Polynomial K := (s.map fun a => Polynomial.X - Polynomial.C a).prod
  let q : Polynomial K := (t.map fun a => Polynomial.X - Polynomial.C a).prod
  have hp : p.Monic := Polynomial.monic_multisetProd_X_sub_C s
  have hq : q.Monic := Polynomial.monic_multisetProd_X_sub_C t
  have hpd : p.degree = (3 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero]
    simp [p, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hs]
  have hqd : q.degree = (3 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq.ne_zero]
    simp [q, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, ht]
  have hm0 : minpoly K θ ≠ 0 := by
    intro h0
    simp [h0] at hdeg
  have hmd : (minpoly K θ).degree = (3 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hm0, hdeg]
    norm_num
  have hp_eval : Polynomial.aeval θ p =
      (s.map fun a => θ - algebraMap K L a).prod := by
    simp [p, map_multiset_prod, Multiset.map_map]
  have hq_eval : Polynomial.aeval θ q =
      (t.map fun a => θ - algebraMap K L a).prod := by
    simp [q, map_multiset_prod, Multiset.map_map]
  have hroot : Polynomial.aeval θ (p - q) = 0 := by
    rw [map_sub, hp_eval, hq_eval, heval, sub_self]
  have hpq : p = q := by
    apply sub_eq_zero.mp
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero K θ hne hroot
    have hlt := Polynomial.degree_sub_lt_left
      (p := p) (q := q) (hpd.trans hqd.symm) hp.ne_zero
      (hp.leadingCoeff.trans hq.leadingCoeff.symm)
    rw [hmd] at hle
    rw [hpd] at hlt
    exact (not_lt_of_ge hle) hlt
  have hroots := congrArg Polynomial.roots hpq
  simpa [p, q, Polynomial.roots_multiset_prod_X_sub_C] using hroots

/-- A generator of the unit group is also a primitive element of the field extension. -/
theorem minpoly_natDegree_of_generator
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (g : Lˣ) (hg : ∀ u : Lˣ, u ∈ Submonoid.powers g) :
    (minpoly K (g : L)).natDegree = Module.finrank K L := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq K (g : L)).mp
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · subst x
    exact zero_mem _
  · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx)
    have heq : (g : L) ^ n = x := congrArg Units.val hn
    rw [← heq]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self K (g : L)) n

/-- The nonzero elements `g - a` have logarithms strictly between zero and
`Nat.card L - 1`.  The endpoints are excluded by the degree of the minimal polynomial. -/
theorem exists_bounded_exponent
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Finite L]
    (g : Lˣ) (hg : ∀ u : Lˣ, u ∈ Submonoid.powers g)
    (hdeg : (minpoly K (g : L)).natDegree = 3) (a : K) :
    ∃ n ∈ Finset.Icc 1 (Nat.card L - 2),
      (g : L) ^ n = (g : L) - algebraMap K L a := by
  have hnot (b : K) : (g : L) ≠ algebraMap K L b := by
    intro heq
    rw [heq, minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C] at hdeg
    norm_num at hdeg
  let u : Lˣ := Units.mk0 ((g : L) - algebraMap K L a) (sub_ne_zero.mpr (hnot a))
  obtain ⟨m, hm⟩ := hg u
  let n := m % Nat.card Lˣ
  have hnlt : n < Nat.card L - 1 := by
    simpa only [n, Nat.card_units] using Nat.mod_lt m (Nat.card_pos (α := Lˣ))
  have hnpow : (g : L) ^ n = (g : L) - algebraMap K L a := by
    have heq : g ^ n = u := (pow_mod_natCard g m).trans hm
    exact congrArg Units.val heq
  have hnpos : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    have heq : (g : L) - algebraMap K L a = 1 := by
      simpa only [hn0, pow_zero] using hnpow.symm
    apply hnot (a + 1)
    rw [map_add, map_one]
    exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)
  exact ⟨n, Finset.mem_Icc.mpr ⟨hnpos, by omega⟩, hnpow⟩

private theorem prod_map_pow_eq_pow_sum
    {M : Type*} [CommMonoid M] (x : M) (m : Multiset ℕ) :
    (m.map (fun n => x ^ n)).prod = x ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons n m ih => simp [ih, pow_add]

/-- Any choice of logarithms of `θ - a`, for a degree-three element `θ`,
produces a strong B₃ set. -/
theorem strongB3_image_of_pow_eq
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    (θ : L) (hdeg : (minpoly K θ).natDegree = 3)
    (f : K → ℕ) (hf : ∀ a, θ ^ f a = θ - algebraMap K L a) :
    StrongB3 (Finset.univ.image f) := by
  classical
  intro m₁ m₂ hc₁ hc₂ hm₁ hm₂ hsum
  let d : ℕ → K := Function.invFun f
  have hfd : ∀ n ∈ Finset.univ.image f, f (d n) = n := by
    intro n hn
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hn
    exact Function.invFun_eq ⟨a, ha⟩
  have hmap (m : Multiset ℕ) (hm : ∀ n ∈ m, n ∈ Finset.univ.image f) :
      (m.map d).map f = m := by
    rw [Multiset.map_map]
    calc
      m.map (f ∘ d) = m.map id :=
        Multiset.map_congr rfl fun n hn => hfd n (hm n hn)
      _ = m := Multiset.map_id _
  have heval (m : Multiset ℕ) (hm : ∀ n ∈ m, n ∈ Finset.univ.image f) :
      ((m.map d).map (fun a => θ - algebraMap K L a)).prod = θ ^ m.sum := by
    rw [Multiset.map_map]
    calc
      (m.map ((fun a => θ - algebraMap K L a) ∘ d)).prod =
          (m.map (fun n => θ ^ n)).prod := by
        congr 1
        apply Multiset.map_congr rfl
        intro n hn
        change θ - algebraMap K L (d n) = θ ^ n
        rw [← hf, hfd n (hm n hn)]
      _ = θ ^ m.sum := prod_map_pow_eq_pow_sum θ m
  have heq : m₁.map d = m₂.map d :=
    bose_chowla_product_rigidity θ hdeg (m₁.map d) (m₂.map d)
      (by simpa using hc₁) (by simpa using hc₂)
      (by rw [heval m₁ hm₁, heval m₂ hm₂, hsum])
  calc
    m₁ = (m₁.map d).map f := (hmap m₁ hm₁).symm
    _ = (m₂.map d).map f := congrArg (Multiset.map f) heq
    _ = m₂ := hmap m₂ hm₂

/-- Bose–Chowla for any finite field and any degree-three extension.
No finiteness assumption on `L` is needed: it follows from the stated finrank. -/
theorem exists_strongB3_of_finrank
    (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    (hdim : Module.finrank K L = 3) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((Nat.card K) ^ 3 - 2) ∧
      A.card = Nat.card K ∧ StrongB3 A := by
  classical
  let : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  let : Finite L := Module.finite_of_finite K
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Lˣ)
  have hdeg : (minpoly K (g : L)).natDegree = 3 :=
    (minpoly_natDegree_of_generator g hg).trans hdim
  choose f hbound hf using exists_bounded_exponent g hg hdeg
  have hinj : Function.Injective f := by
    intro a b hab
    apply (algebraMap K L).injective
    apply sub_right_injective (b := (g : L))
    change (g : L) - algebraMap K L a = (g : L) - algebraMap K L b
    rw [← hf a, ← hf b, hab]
  refine ⟨Finset.univ.image f, ?_, ?_, strongB3_image_of_pow_eq (g : L) hdeg f hf⟩
  · intro n hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
    have hcard : Nat.card L = (Nat.card K) ^ 3 := by
      rw [Module.natCard_eq_pow_finrank (K := K), hdim]
    simpa only [hcard] using hbound a
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_eq_nat_card]

/-- Bose–Chowla for every finite field, using an extension of degree three. -/
theorem exists_strongB3
    (K : Type*) [Field K] [Finite K] :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((Nat.card K) ^ 3 - 2) ∧
      A.card = Nat.card K ∧ StrongB3 A := by
  obtain ⟨p, hp⟩ := CharP.exists K
  let : CharP K p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  exact exists_strongB3_of_finrank K (FiniteField.Extension K p 3)
    (FiniteField.finrank_extension K p 3)

/-- The construction at an arbitrary prime power `q = p ^ k`, with `k > 0`. -/
theorem exists_strongB3_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((p ^ k) ^ 3 - 2) ∧
      A.card = p ^ k ∧ StrongB3 A := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [GaloisField.card p k (Nat.ne_of_gt hk)] using
    exists_strongB3 (GaloisField p k)

/-- In particular, a strong B₃ set of cardinality `2 ^ k` exists for every `k > 0`. -/
theorem exists_strongB3_two_pow (k : ℕ) (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((2 ^ k) ^ 3 - 2) ∧
      A.card = 2 ^ k ∧ StrongB3 A :=
  exists_strongB3_prime_pow 2 k Nat.prime_two hk

/-- The prime case, with the bound `p ^ 3 - 2`. -/
theorem exists_strongB3_prime (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 2) ∧
      A.card = p ∧ StrongB3 A := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using exists_strongB3 (ZMod p)

/-- The strong B₃ existence theorem for any prime power, with the multiset
uniqueness condition written out explicitly. -/
theorem exists_strongB3_of_isPrimePow (q : ℕ) (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (q ^ 3 - 2) ∧ A.card = q ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  exact exists_strongB3_prime_pow p k hp hk

end Erdos241.BoseChowla
