import FormalConjecturesUtil

/-!
# The finite Bose–Chowla construction

This file concerns finite strong `B_r` sets only. Repetitions of summands are
allowed, and uniqueness means equality of multisets, not just of their supports.
It is independent of `Submission.Spec` and makes no asymptotic assertion.

The construction is proved for all `r ≥ 2`, since the monic-polynomial argument
is unchanged. Main results:

* `exists_B3_prime`: the requested ordinary strong `B₃` set for every prime.
* `exists_strongB3_prime`: also records uniqueness modulo `p^3 - 1`.
* `exists_strongB_prime`: the analogous prime-field result for every `r ≥ 2`.
* `exists_strongB_of_finiteField`: the result for an arbitrary finite field.
* `construction_of_extension`: the modular construction in a given extension.

Only the intermediate `construction_of_exponents` and
`construction_of_primitiveRoot` take exponent or primitive-root hypotheses;
the final existence theorems discharge these using finite-field theory.
-/

open Polynomial

namespace BoseChowla

/-- Strong `B_r`: equal sums of `r` elements of `A`, with repetitions allowed,
have equal multisets of summands. -/
def StrongB (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, s.card = r → t.card = r →
    (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t

/-- The stronger modular form of `StrongB`. -/
def StrongBMod (r N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ s t : Multiset ℕ, s.card = r → t.card = r →
    (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) →
    Nat.ModEq N s.sum t.sum → s = t

/-- Modular uniqueness implies ordinary integer-sum uniqueness. -/
theorem StrongBMod.strongB {r N : ℕ} {A : Finset ℕ}
    (h : StrongBMod r N A) : StrongB r A := by
  intro s t hs ht hsA htA heq
  exact h s t hs ht hsA htA (heq ▸ Nat.ModEq.refl _)

section PolynomialArgument

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The algebraic core: products of `r` linear factors evaluated at an element
of degree at least `r` determine the multiset of their roots. The leading terms
cancel, so their difference has degree strictly less than `r`. -/
theorem multiset_eq_of_prod_sub_eq {r : ℕ} (hr : r ≠ 0) (θ : K)
    (hdegree : r ≤ (minpoly F θ).natDegree) {s t : Multiset F}
    (hs : s.card = r) (ht : t.card = r)
    (heq : (s.map (fun x ↦ θ - algebraMap F K x)).prod =
      (t.map (fun x ↦ θ - algebraMap F K x)).prod) : s = t := by
  let P : F[X] := (s.map (fun x ↦ X - C x)).prod
  let Q : F[X] := (t.map (fun x ↦ X - C x)).prod
  have hP : IsMonicOfDegree P r :=
    ⟨(natDegree_multiset_prod_X_sub_C_eq_card s).trans hs,
      monic_multisetProd_X_sub_C s⟩
  have hQ : IsMonicOfDegree Q r :=
    ⟨(natDegree_multiset_prod_X_sub_C_eq_card t).trans ht,
      monic_multisetProd_X_sub_C t⟩
  have heval : aeval θ (P - Q) = 0 := by
    simpa only [P, Q, map_sub, map_multiset_prod, Multiset.map_map,
      Function.comp_def, aeval_X, aeval_C, sub_eq_zero] using heq
  have hzero : P - Q = 0 := by
    by_contra hn
    have hle := natDegree_le_of_dvd (minpoly.dvd F θ heval) hn
    have hlt := hP.natDegree_sub_lt hr hQ
    omega
  have hroots := congrArg Polynomial.roots (sub_eq_zero.mp hzero)
  simpa only [P, Q, roots_multiset_prod_X_sub_C] using hroots

/-- Powers convert multiset sums into products, with all multiplicities retained. -/
lemma pow_multiset_sum (θ : K) (s : Multiset ℕ) :
    θ ^ s.sum = (s.map (fun n ↦ θ ^ n)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [pow_add, ih]

/-- Any choice of exponents for the translates `θ - t` has unique `r`-term
sums modulo a period of `θ`, provided the minimal-polynomial degree is at least `r`. -/
theorem multiset_map_eq_of_sum_modEq {r N : ℕ} (hr : r ≠ 0) (θ : K)
    (hdegree : r ≤ (minpoly F θ).natDegree) (hperiod : θ ^ N = 1)
    (a : F → ℕ) (ha : ∀ t, θ ^ a t = θ - algebraMap F K t)
    {s t : Multiset F} (hs : s.card = r) (ht : t.card = r)
    (heq : Nat.ModEq N (s.map a).sum (t.map a).sum) : s = t := by
  apply multiset_eq_of_prod_sub_eq hr θ hdegree hs ht
  have hpow : θ ^ (s.map a).sum = θ ^ (t.map a).sum := by
    rw [pow_eq_pow_mod _ hperiod, pow_eq_pow_mod (t.map a).sum hperiod, heq]
  simpa only [pow_multiset_sum, Multiset.map_map, Function.comp_def, ha] using hpow

/-- Exponents representing distinct translates are distinct. -/
theorem exponents_injective (θ : K) (a : F → ℕ)
    (ha : ∀ t, θ ^ a t = θ - algebraMap F K t) : Function.Injective a := by
  intro s t hst
  apply (algebraMap F K).injective
  exact sub_right_injective (b := θ) (by dsimp; rw [← ha s, ← ha t, hst])

end PolynomialArgument

/-- Lift a multiset along a map when each of its elements is in the range.
No distinctness assumption is made. -/
lemma exists_multiset_map {α β : Type*} (f : α → β) (s : Multiset β)
    (hs : ∀ b ∈ s, ∃ a, f a = b) : ∃ t : Multiset α, t.map f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons b s ih =>
    obtain ⟨a, ha⟩ := hs b (by simp)
    obtain ⟨t, ht⟩ := ih (fun b hb ↦ hs b (by simp [hb]))
    exact ⟨a ::ₘ t, by simp [ha, ht]⟩

section ExponentConstruction

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Conditional, explicit-exponent version of the finite Bose–Chowla construction.
The conclusion includes the stronger modular uniqueness property. -/
theorem construction_of_exponents {r N : ℕ} (hr : r ≠ 0) (θ : K)
    (hdegree : r ≤ (minpoly F θ).natDegree) (hperiod : θ ^ N = 1)
    (a : F → ℕ) (ha : ∀ t, θ ^ a t = θ - algebraMap F K t)
    (hbound : ∀ t, a t ∈ Finset.Icc 1 N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = Fintype.card F ∧
      StrongBMod r N A ∧ StrongB r A := by
  classical
  let A := Finset.univ.image a
  have hA : StrongBMod r N A := by
    intro s t hs ht hsA htA heq
    obtain ⟨u, rfl⟩ := exists_multiset_map a s (fun x hx ↦ by
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (hsA x hx)
      exact ⟨y, hy⟩)
    obtain ⟨v, rfl⟩ := exists_multiset_map a t (fun x hx ↦ by
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (htA x hx)
      exact ⟨y, hy⟩)
    have huv : u = v := multiset_map_eq_of_sum_modEq hr θ hdegree hperiod a ha
      (by simpa using hs) (by simpa using ht) heq
    rw [huv]
  refine ⟨A, ?_, ?_, hA, hA.strongB⟩
  · intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact hbound t
  · exact (Finset.card_image_of_injective _ (exponents_injective θ a ha)).trans
      (Finset.card_univ)

end ExponentConstruction

section FiniteFields

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Fintype K]

/-- A multiplicative generator of a finite extension also generates it as a
field. Consequently its minimal-polynomial degree is the extension degree. -/
theorem exists_primitiveRoot_full_degree :
    ∃ θ : K, IsPrimitiveRoot θ (Fintype.card K - 1) ∧
      (minpoly F θ).natDegree = Module.finrank F K := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨(g : K), ?_, ?_⟩
  · apply IsPrimitiveRoot.coe_units_iff.mpr
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      Nat.card_eq_fintype_card]
  · apply (Field.primitive_element_iff_minpoly_natDegree_eq F (g : K)).mp
    apply top_unique
    intro x _
    by_cases hx : x = 0
    · simpa only [hx] using (IntermediateField.adjoin F {(g : K)}).zero_mem
    · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx)
      have hn' : (g : K) ^ n = x := by
        simpa using congrArg (fun u : Kˣ ↦ (u : K)) hn
      rw [← hn']
      exact IntermediateField.pow_mem _ (IntermediateField.mem_adjoin_simple_self F (g : K)) n

/-- Choose positive discrete logarithms of all translates `θ - t`. Degree at
least two excludes both zero and one among those translates. -/
theorem exists_positive_exponents (θ : K) (hdegree : 2 ≤ (minpoly F θ).natDegree)
    (hprim : IsPrimitiveRoot θ (Fintype.card K - 1)) :
    ∃ a : F → ℕ, (∀ t, θ ^ a t = θ - algebraMap F K t) ∧
      (∀ t, a t ∈ Finset.Icc 1 (Fintype.card K - 1)) := by
  classical
  have hnot : ∀ t : F, θ ≠ algebraMap F K t := by
    intro t ht
    have hd : (minpoly F θ).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨t, ht.symm⟩
    omega
  have hN : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  let : NeZero (Fintype.card K - 1) := ⟨hN.ne'⟩
  have hex : ∀ t : F, ∃ n : ℕ, θ ^ n = θ - algebraMap F K t ∧
      n ∈ Finset.Icc 1 (Fintype.card K - 1) := by
    intro t
    have hzero : θ - algebraMap F K t ≠ 0 := sub_ne_zero.mpr (hnot t)
    have hone : θ - algebraMap F K t ≠ 1 := by
      intro heq
      apply hnot (t + 1)
      rw [map_add, map_one]
      linear_combination heq
    obtain ⟨n, hn, hpow⟩ := hprim.eq_pow_of_pow_eq_one
      (FiniteField.pow_card_sub_one_eq_one _ hzero)
    refine ⟨n, hpow, Finset.mem_Icc.mpr ⟨?_, hn.le⟩⟩
    exact Nat.pos_of_ne_zero (fun hz ↦ hone (by simpa [hz] using hpow.symm))
  choose a ha hb using hex
  exact ⟨a, ha, hb⟩

/-- The finite construction from a specified primitive root of sufficiently
large minimal-polynomial degree. This theorem has explicit algebraic hypotheses. -/
theorem construction_of_primitiveRoot [Fintype F] {r : ℕ} (hr : 2 ≤ r) (θ : K)
    (hdegree : r ≤ (minpoly F θ).natDegree)
    (hprim : IsPrimitiveRoot θ (Fintype.card K - 1)) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Fintype.card K - 1) ∧
      A.card = Fintype.card F ∧ StrongBMod r (Fintype.card K - 1) A ∧ StrongB r A := by
  obtain ⟨a, ha, hb⟩ := exists_positive_exponents θ (hr.trans hdegree) hprim
  exact construction_of_exponents (by omega) θ hdegree hprim.pow_eq_one a ha hb

/-- Bose–Chowla for any given finite extension of degree `r ≥ 2`.
The primitive root and all exponent representatives are constructed, not assumed. -/
theorem construction_of_extension [Fintype F] {r : ℕ} (hr : 2 ≤ r)
    (hdegree : Module.finrank F K = r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Fintype.card F ^ r - 1) ∧
      A.card = Fintype.card F ∧ StrongBMod r (Fintype.card F ^ r - 1) A ∧
      StrongB r A := by
  obtain ⟨θ, hprim, hθ⟩ := exists_primitiveRoot_full_degree (F := F) (K := K)
  have hcard : Fintype.card K = Fintype.card F ^ r := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K), hdegree]
  simpa only [hcard] using
    construction_of_primitiveRoot hr θ (by omega) hprim

end FiniteFields

/-- Unconditional finite-field form: for every finite field of size `q` and every
`r ≥ 2`, there is a strong `B_r` set of size `q` in `[1, q^r - 1]`, even modulo
`q^r - 1`. The extension is supplied by `FiniteField.Extension`. -/
theorem exists_strongB_of_finiteField (F : Type*) [Field F] [Fintype F]
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Fintype.card F ^ r - 1) ∧
      A.card = Fintype.card F ∧ StrongBMod r (Fintype.card F ^ r - 1) A ∧
      StrongB r A := by
  obtain ⟨p, hp⟩ := CharP.exists F
  let : CharP F p := hp
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : NeZero r := ⟨by omega⟩
  let K := FiniteField.Extension F p r
  let : Fintype K := Fintype.ofFinite K
  exact construction_of_extension (F := F) (K := K) hr
    (FiniteField.finrank_extension F p r)

/-- Prime specialization, with the extension explicitly realized as `GaloisField p r`.
No primitive-root or extension-existence hypotheses remain. -/
theorem exists_strongB_prime (p r : ℕ) (hp : p.Prime) (hr : 2 ≤ r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ r - 1) ∧ A.card = p ∧
      StrongBMod r (p ^ r - 1) A ∧ StrongB r A := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p r) := Fintype.ofFinite _
  simpa only [ZMod.card] using
    construction_of_extension (F := ZMod p) (K := GaloisField p r) hr
      (GaloisField.finrank p (by omega))

/-- The finite Bose–Chowla `B₃` theorem for every prime, including uniqueness
of three-term multiset sums modulo `p^3 - 1`. -/
theorem exists_strongB3_prime (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 1) ∧ A.card = p ∧
      StrongBMod 3 (p ^ 3 - 1) A ∧ StrongB 3 A :=
  exists_strongB_prime p 3 hp (by decide)

/-- The ordinary strong `B₃` conclusion, stated with the full multiset predicate. -/
theorem exists_B3_prime (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 1) ∧ A.card = p ∧
      ∀ s t : Multiset ℕ, s.card = 3 → t.card = 3 →
        (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t := by
  obtain ⟨A, hbound, hcard, _, hB⟩ := exists_strongB3_prime p hp
  exact ⟨A, hbound, hcard, hB⟩

end BoseChowla

-- Transitive axiom audit: only Lean's standard classical foundations are used.
#print axioms BoseChowla.multiset_eq_of_prod_sub_eq
#print axioms BoseChowla.multiset_map_eq_of_sum_modEq
#print axioms BoseChowla.construction_of_exponents
#print axioms BoseChowla.exists_primitiveRoot_full_degree
#print axioms BoseChowla.exists_positive_exponents
#print axioms BoseChowla.construction_of_primitiveRoot
#print axioms BoseChowla.construction_of_extension
#print axioms BoseChowla.exists_strongB_of_finiteField
#print axioms BoseChowla.exists_strongB_prime
#print axioms BoseChowla.exists_strongB3_prime
#print axioms BoseChowla.exists_B3_prime
