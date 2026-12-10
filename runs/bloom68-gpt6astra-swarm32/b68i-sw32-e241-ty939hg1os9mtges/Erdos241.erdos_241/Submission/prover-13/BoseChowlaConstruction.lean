import FormalConjecturesUtil

/-! # Bose--Chowla finite-field construction

Finite extensions of degree `r` yield `B_r` sets with one element for each
element of the base field. In particular there are `p` elements in `[1,p^r-1]`.
-/

open scoped Polynomial

namespace BoseChowla

open Polynomial

/-- The product of the monic linear polynomials with the specified roots. -/
noncomputable def linearProduct {F : Type*} [CommRing F] (m : Multiset F) : F[X] :=
  (m.map fun x => X - C x).prod

@[simp] theorem linearProduct_roots {F : Type*} [CommRing F] [IsDomain F]
    (m : Multiset F) : (linearProduct m).roots = m :=
  Polynomial.roots_multiset_prod_X_sub_C m

@[simp] theorem linearProduct_natDegree {F : Type*} [CommRing F] [Nontrivial F]
    (m : Multiset F) : (linearProduct m).natDegree = m.card :=
  Polynomial.natDegree_multiset_prod_X_sub_C_eq_card m

theorem linearProduct_monic {F : Type*} [CommRing F] (m : Multiset F) :
    (linearProduct m).Monic :=
  Polynomial.monic_multisetProd_X_sub_C m

theorem linearProduct_aeval {F K : Type*} [Field F] [Field K] [Algebra F K]
    (θ : K) (m : Multiset F) :
    aeval θ (linearProduct m) = (m.map fun x => θ - algebraMap F K x).prod := by
  simp [linearProduct, map_multiset_prod, Multiset.map_map]

/-- The Bose--Chowla uniqueness lemma, formulated without discrete logarithms. -/
theorem roots_eq_of_prod_eq {F K : Type*} [Field F] [Field K] [Algebra F K]
    (θ : K) (r : ℕ) (hr : r ≠ 0) (hdeg : (minpoly F θ).natDegree = r)
    (m₁ m₂ : Multiset F) (h₁ : m₁.card = r) (h₂ : m₂.card = r)
    (heq : (m₁.map fun x => θ - algebraMap F K x).prod =
      (m₂.map fun x => θ - algebraMap F K x).prod) : m₁ = m₂ := by
  have hmono₁ : (linearProduct m₁).IsMonicOfDegree r :=
    ⟨by simp [h₁], linearProduct_monic _⟩
  have hmono₂ : (linearProduct m₂).IsMonicOfDegree r :=
    ⟨by simp [h₂], linearProduct_monic _⟩
  have hsmall : (linearProduct m₁ - linearProduct m₂).natDegree < r :=
    hmono₁.natDegree_sub_lt hr hmono₂
  have hzero : aeval θ (linearProduct m₁ - linearProduct m₂) = 0 := by
    rw [map_sub, linearProduct_aeval, linearProduct_aeval, heq, sub_self]
  have hp : linearProduct m₁ - linearProduct m₂ = 0 := by
    by_contra hn
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F θ hzero) hn
    rw [hdeg] at hle
    exact (not_le_of_gt hsmall) hle
  have := congrArg Polynomial.roots (sub_eq_zero.mp hp)
  simpa using this

/-- A finite set is a `B_r` set when its sums of `r` terms determine the multisets. -/
def IsBh (A : Finset ℕ) (r : ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = r → m₂.card = r →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

theorem isBh_image {ι : Type*} [Fintype ι] [Nonempty ι]
    (b : ι → ℕ) (r : ℕ)
    (h : ∀ m₁ m₂ : Multiset ι, m₁.card = r → m₂.card = r →
      (m₁.map b).sum = (m₂.map b).sum → m₁ = m₂) :
    IsBh (Finset.univ.image b) r := by
  classical
  intro m₁ m₂ h₁ h₂ hm₁ hm₂ heq
  let inv := Function.invFun b
  have hmap (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ Finset.univ.image b) :
      (m.map inv).map b = m := by
    rw [Multiset.map_map]
    calc
      _ = m.map (fun x => x) := by
        apply Multiset.map_congr rfl
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hm x hx)
        exact Function.apply_invFun_apply
      _ = m := Multiset.map_id' m
  have hm₁' := hmap m₁ hm₁
  have hm₂' := hmap m₂ hm₂
  have hh := h (m₁.map inv) (m₂.map inv) (by simpa using h₁) (by simpa using h₂)
    (by simpa [hm₁', hm₂'] using heq)
  simpa [hm₁', hm₂'] using congrArg (Multiset.map b) hh

theorem prod_map_pow_eq {ι M : Type*} [CommMonoid M] (g : M) (e : ι → ℕ)
    (m : Multiset ι) : (m.map fun x => g ^ e x).prod = g ^ (m.map e).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, pow_add]

/-- Bose--Chowla construction from an extension of degree `r`. -/
theorem exists_bh_set_of_extension
    (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Fintype F] [Finite K] [FiniteDimensional F K]
    (r : ℕ) (hr : 2 ≤ r) (hdim : Module.finrank F K = r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card K - 1) ∧
      A.card = Fintype.card F ∧ IsBh A r := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element_of_finite_top F K
  have hdeg : (minpoly F θ).natDegree = r :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq F θ).mp hθ).trans hdim
  have hnot : θ ∉ (algebraMap F K).range :=
    (minpoly.two_le_natDegree_iff (IsIntegral.of_finite F θ)).mp (by omega)
  have hne (x : F) : θ - algebraMap F K x ≠ 0 := by
    intro hzero
    exact hnot ⟨x, (sub_eq_zero.mp hzero).symm⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hexp (x : F) : ∃ e : ℕ, e < Nat.card K - 1 ∧
      (g : K) ^ e = θ - algebraMap F K x := by
    have hmem := (mem_powers_iff_mem_zpowers).mpr (hg (Units.mk0 _ (hne x)))
    rw [mem_powers_iff_mem_range_orderOf] at hmem
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
    refine ⟨e, ?_, ?_⟩
    · simpa [Finset.mem_range, hord] using he
    · exact congrArg (fun u : Kˣ => (u : K)) heq
  choose e he heval using hexp
  let b : F → ℕ := fun x => e x + 1
  have hb : Function.Injective b := by
    intro x y hxy
    have heq : e x = e y := Nat.add_right_cancel hxy
    have hv : θ - algebraMap F K x = θ - algebraMap F K y := by
      rw [← heval x, ← heval y, heq]
    exact (algebraMap F K).injective (sub_right_injective hv)
  refine ⟨Finset.univ.image b, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by dsimp [b]; omega, by dsimp [b]; exact he x⟩
  · simp [Finset.card_image_of_injective _ hb]
  · apply isBh_image b r
    intro m₁ m₂ h₁ h₂ heq
    have hsum (m : Multiset F) : (m.map b).sum = (m.map e).sum + m.card := by
      simp [b, Multiset.sum_map_add]
    have hexps : (m₁.map e).sum = (m₂.map e).sum := by
      rw [hsum, hsum, h₁, h₂] at heq
      exact Nat.add_right_cancel heq
    apply roots_eq_of_prod_eq θ r (by omega) hdeg m₁ m₂ h₁ h₂
    simp_rw [← heval, prod_map_pow_eq, hexps]

/-- For every prime `p` and every `r ≥ 2`, a `B_r` subset of `[1,p^r-1]`
contains `p` elements. -/
theorem exists_bh_set_prime (p r : ℕ) [Fact p.Prime] (hr : 2 ≤ r) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ r - 1) ∧ A.card = p ∧ IsBh A r := by
  simpa [GaloisField.card p r (by omega), ZMod.card] using
    exists_bh_set_of_extension (ZMod p) (GaloisField p r) r hr
      (GaloisField.finrank p (by omega))

end BoseChowla
