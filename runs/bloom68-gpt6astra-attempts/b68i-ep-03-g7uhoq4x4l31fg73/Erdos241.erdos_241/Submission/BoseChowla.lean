import FormalConjecturesUtil

/-!
# A finite Bose–Chowla construction for three-term sums

For every prime `p`, there is a set of `p` positive integers at most `p^3 - 1`
whose three-term sums are unique up to permutation, allowing repetitions.

The proof uses a degree-three element of a finite field extension. Equality of
products of three factors `θ - t` gives a polynomial of degree less than three
vanishing at `θ`; that polynomial is zero. Discrete logarithms in the cyclic
multiplicative group turn this multiplicative uniqueness into additive uniqueness.
This is a finite construction, not an assertion of an asymptotic formula.
-/

namespace BoseChowla

open Polynomial

section PolynomialConstruction

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Products of `h` factors `θ - t` determine the multiset of parameters whenever
`θ` has minimal polynomial of degree at least `h`. -/
theorem multiset_eq_of_prod_sub_eq
    (θ : E) {h : ℕ} (hh : h ≠ 0) (hθ : h ≤ (minpoly K θ).natDegree)
    (s t : Multiset K) (hs : s.card = h) (ht : t.card = h)
    (heq : (s.map (fun a ↦ θ - algebraMap K E a)).prod =
      (t.map (fun a ↦ θ - algebraMap K E a)).prod) :
    s = t := by
  classical
  let P : K[X] := (s.map (fun a ↦ X - C a)).prod
  let Q : K[X] := (t.map (fun a ↦ X - C a)).prod
  have hP : P.IsMonicOfDegree h :=
    ⟨by simpa [P] using hs,
      monic_multiset_prod_of_monic s _ (fun a _ ↦ monic_X_sub_C a)⟩
  have hQ : Q.IsMonicOfDegree h :=
    ⟨by simpa [Q] using ht,
      monic_multiset_prod_of_monic t _ (fun a _ ↦ monic_X_sub_C a)⟩
  have hdeg : (P - Q).natDegree < h := hP.natDegree_sub_lt hh hQ
  have hroot : aeval θ (P - Q) = 0 := by
    simpa [P, Q, map_multiset_prod, Multiset.map_map, Function.comp_def,
      sub_eq_zero] using heq
  have hPQ : P = Q := by
    apply sub_eq_zero.mp
    by_contra hn
    have hle := natDegree_le_of_dvd (minpoly.dvd K θ hroot) hn
    exact (hθ.trans hle).not_gt hdeg
  have hroots := congrArg Polynomial.roots hPQ
  simpa [P, Q, roots_multiset_prod_X_sub_C] using hroots

/-- A degree at least two element cannot be a scalar from the base field. -/
theorem ne_algebraMap_of_two_le_degree (θ : E)
    (hθ : 2 ≤ (minpoly K θ).natDegree) (a : K) :
    θ ≠ algebraMap K E a := by
  intro heq
  have hdeg : (minpoly K θ).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨a, heq.symm⟩
  omega

end PolynomialConstruction

section MultisetHelpers

variable {α β : Type*}

/-- A multiset supported in the range of a function has a multiset preimage. -/
theorem exists_multiset_preimage (f : α → β) (s : Multiset β)
    (hs : ∀ b ∈ s, b ∈ Set.range f) :
    ∃ t : Multiset α, t.map f = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons b s ih =>
    obtain ⟨a, rfl⟩ := hs b (by simp)
    obtain ⟨t, ht⟩ := ih (fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
    exact ⟨a ::ₘ t, by simp [ht]⟩

/-- A product of powers is the power indexed by the sum, for multisets. -/
theorem prod_map_pow_eq_pow_sum {M : Type*} [CommMonoid M]
    (g : M) (s : Multiset ℕ) :
    (s.map (fun n ↦ g ^ n)).prod = g ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

end MultisetHelpers

section FiniteFieldConstruction

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- A nonzero element other than one has a positive discrete logarithm bounded
by the size of the multiplicative group of a finite field. -/
theorem exists_bounded_exponent [Finite E] (γ : Eˣ)
    (hγ : ∀ u : Eˣ, u ∈ Submonoid.powers γ)
    (x : E) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ Nat.card E - 1 ∧ (γ : E) ^ n = x := by
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (hγ (Units.mk0 x hx0))
  let n := k % Nat.card Eˣ
  have hpow : (γ : E) ^ n = x := by
    have hu : γ ^ n = Units.mk0 x hx0 := (pow_mod_natCard γ k).trans hk
    simpa using congrArg (fun u : Eˣ ↦ (u : E)) hu
  have hnlt : n < Nat.card Eˣ := Nat.mod_lt k Nat.card_pos
  have hn0 : n ≠ 0 := by
    intro hn
    exact hx1 (by simpa [hn] using hpow.symm)
  refine ⟨n, by omega, ?_, hpow⟩
  rw [← Nat.card_units E]
  exact hnlt.le

/-- The abstract finite-field Bose–Chowla construction for three-term sums. -/
theorem exists_b3_of_minpoly_degree [Fintype K] [Finite E]
    (θ : E) (hθ : 3 ≤ (minpoly K θ).natDegree) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (Nat.card E - 1) ∧
      A.card = Fintype.card K ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  classical
  have hnot (a : K) : θ ≠ algebraMap K E a :=
    ne_algebraMap_of_two_le_degree θ (by omega) a
  have hzero (a : K) : θ - algebraMap K E a ≠ 0 :=
    sub_ne_zero.mpr (hnot a)
  have hone (a : K) : θ - algebraMap K E a ≠ 1 := by
    intro ha
    apply hnot (1 + a)
    rw [map_add, map_one]
    exact sub_eq_iff_eq_add.mp ha
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
  have hexp (a : K) := exists_bounded_exponent γ hγ
    (θ - algebraMap K E a) (hzero a) (hone a)
  choose log hlog_pos hlog_le hlog_pow using hexp
  have hlog_inj : Function.Injective log := by
    intro a b hab
    apply (algebraMap K E).injective
    apply sub_right_injective (b := θ)
    change θ - algebraMap K E a = θ - algebraMap K E b
    rw [← hlog_pow a, ← hlog_pow b, hab]
  let A : Finset ℕ := Finset.univ.image log
  refine ⟨A, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨hlog_pos a, hlog_le a⟩
  · simpa [A] using Finset.card_image_of_injective Finset.univ hlog_inj
  · intro m₁ m₂ hm₁ hm₂ hmem₁ hmem₂ hsum
    have hpre (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ A) :
        ∃ s : Multiset K, s.map log = m := by
      apply exists_multiset_preimage
      intro x hx
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hm x hx)
      exact ⟨a, ha⟩
    obtain ⟨s, rfl⟩ := hpre m₁ hmem₁
    obtain ⟨t, rfl⟩ := hpre m₂ hmem₂
    have hs : s.card = 3 := by simpa using hm₁
    have ht : t.card = 3 := by simpa using hm₂
    have hprod (s : Multiset K) :
        (s.map (fun a ↦ θ - algebraMap K E a)).prod =
          (γ : E) ^ (s.map log).sum := by
      rw [← prod_map_pow_eq_pow_sum, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl (fun a _ ↦ (hlog_pow a).symm)
    have hst : s = t := multiset_eq_of_prod_sub_eq θ (by decide) hθ s t hs ht
      (by rw [hprod, hprod, hsum])
    rw [hst]

end FiniteFieldConstruction

/-- **Finite Bose–Chowla B₃ bound.** For every prime `p`, there is a subset
of `{1, …, p^3 - 1}` of cardinality `p` whose three-term multiset sums are unique.
The support condition is written in precisely the elementwise form used by
`Spec.lean`'s extremal function; this file does not import that file. -/
theorem exists_b3_prime (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (p ^ 3 - 1) ∧
      A.card = p ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top
    (ZMod p) (GaloisField p 3)
  have hdeg : (minpoly (ZMod p) θ).natDegree = 3 :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod p) θ).mp hθ).trans
      (GaloisField.finrank p (by decide))
  simpa only [GaloisField.card p 3 (by decide), ZMod.card] using
    exists_b3_of_minpoly_degree θ hdeg.ge

/-- The same finite construction, with multiset support expressed using `toFinset`. -/
theorem exists_b3_prime_support (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.Icc 1 (p ^ 3 - 1) ∧
      A.card = p ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        m₁.toFinset ⊆ A → m₂.toFinset ⊆ A →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  obtain ⟨A, hA, hcard, huniq⟩ := exists_b3_prime p hp
  refine ⟨A, hA, hcard, ?_⟩
  intro m₁ m₂ hm₁ hm₂ hs₁ hs₂ hsum
  exact huniq m₁ m₂ hm₁ hm₂
    (fun x hx ↦ hs₁ (Multiset.mem_toFinset.mpr hx))
    (fun x hx ↦ hs₂ (Multiset.mem_toFinset.mpr hx)) hsum

end BoseChowla

#print axioms BoseChowla.multiset_eq_of_prod_sub_eq
#print axioms BoseChowla.exists_b3_of_minpoly_degree
#print axioms BoseChowla.exists_b3_prime
#print axioms BoseChowla.exists_b3_prime_support

