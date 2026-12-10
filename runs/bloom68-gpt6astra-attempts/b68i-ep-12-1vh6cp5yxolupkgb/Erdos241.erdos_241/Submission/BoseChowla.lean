import FormalConjecturesUtil

/-!
# The finite Bose–Chowla construction

For a prime `p`, we construct a set of `p` natural numbers in `[1, p^3 - 2]`
whose sums of three elements are unique up to permutation, with repetitions allowed.
The construction is proved more generally for finite field extensions of degree at least two.
This is a finite construction only; no asymptotic conjecture is asserted here.
-/

namespace Erdos241.BoseChowla

open Polynomial

/-- A degree `h` element distinguishes products of `h` monic linear factors over the base field. -/
lemma multiset_eq_of_prod_sub_eq
    {F K : Type*} [Field F] [Field K] [Algebra F K]
    {θ : K} {h : ℕ} (hdegree : (minpoly F θ).natDegree = h) (hpos : 0 < h)
    {s t : Multiset F} (hs : s.card = h) (ht : t.card = h)
    (heq : (s.map (fun x ↦ θ - algebraMap F K x)).prod =
      (t.map (fun x ↦ θ - algebraMap F K x)).prod) : s = t := by
  let P : F[X] := (s.map (fun x ↦ X - C x)).prod
  let Q : F[X] := (t.map (fun x ↦ X - C x)).prod
  have hP : IsMonicOfDegree P h :=
    ⟨by simpa [P] using hs, monic_multisetProd_X_sub_C s⟩
  have hQ : IsMonicOfDegree Q h :=
    ⟨by simpa [Q] using ht, monic_multisetProd_X_sub_C t⟩
  have heval : aeval θ (P - Q) = 0 := by
    simpa only [P, Q, map_sub, map_multiset_prod, Multiset.map_map, Function.comp_def,
      aeval_X, aeval_C] using sub_eq_zero.mpr heq
  have hz : P - Q = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd (minpoly.dvd F θ heval) hne
    rw [hdegree] at hle
    exact (Nat.not_le_of_lt (hP.natDegree_sub_lt hpos.ne' hQ)) hle
  have := congrArg Polynomial.roots (sub_eq_zero.mp hz)
  simpa only [P, Q, roots_multiset_prod_X_sub_C] using this

/-- A generator of the multiplicative group also generates the field extension. -/
lemma generator_minpoly_natDegree
    {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (g : Kˣ) (hg : ∀ u : Kˣ, u ∈ Submonoid.powers g) :
    (minpoly F (g : K)).natDegree = Module.finrank F K := by
  apply (Field.primitive_element_iff_minpoly_natDegree_eq F (g : K)).mp
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx)
    have hpow : (g : K) ^ n = x := by
      simpa using congrArg (fun u : Kˣ ↦ (u : K)) hn
    rw [← hpow]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F (g : K)) n

/-- Discrete logarithms of the translates of a generator avoid both endpoints of the period. -/
lemma exists_translate_exponent
    {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite K]
    (g : Kˣ) (hg : ∀ u : Kˣ, u ∈ Submonoid.powers g)
    (hout : (g : K) ∉ (algebraMap F K).range) (t : F) :
    ∃ a : ℕ, a ∈ Finset.Icc 1 (Nat.card K - 2) ∧
      (g : K) ^ a = (g : K) - algebraMap F K t := by
  have hzero : (g : K) - algebraMap F K t ≠ 0 := by
    intro h
    exact hout ⟨t, (sub_eq_zero.mp h).symm⟩
  have hone : (g : K) - algebraMap F K t ≠ 1 := by
    intro h
    apply hout
    refine ⟨t + 1, ?_⟩
    rw [map_add, map_one]
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm
  obtain ⟨n, hn⟩ := hg (Units.mk0 ((g : K) - algebraMap F K t) hzero)
  have hord : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hg, Nat.card_units]
  have hlt : n % orderOf g < orderOf g := Nat.mod_lt _ (orderOf_pos g)
  have hpow : (g : K) ^ (n % orderOf g) = (g : K) - algebraMap F K t := by
    have hu : g ^ (n % orderOf g) = Units.mk0 ((g : K) - algebraMap F K t) hzero :=
      (pow_mod_orderOf g n).trans hn
    exact congrArg (fun u : Kˣ ↦ (u : K)) hu
  refine ⟨n % orderOf g, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpow⟩
  · have hne : n % orderOf g ≠ 0 := by
      intro h
      apply hone
      simpa [h] using hpow.symm
    omega
  · omega

lemma exists_multiset_map_of_mem_range {α β : Type*} (f : α → β) (m : Multiset β)
    (hm : ∀ x ∈ m, x ∈ Set.range f) : ∃ s : Multiset α, s.map f = m := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons x m ih =>
    obtain ⟨a, rfl⟩ := hm x (Multiset.mem_cons_self _ _)
    obtain ⟨s, hs⟩ := ih (fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy))
    exact ⟨a ::ₘ s, by simp only [Multiset.map_cons, hs]⟩

lemma prod_map_pow_eq_pow_sum {M : Type*} [CommMonoid M] (θ : M) (m : Multiset ℕ) :
    (m.map (fun n ↦ θ ^ n)).prod = θ ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih, pow_add]

/-- The Bose–Chowla construction for an arbitrary finite field extension of degree `h ≥ 2`.
Repeated summands are allowed: uniqueness is stated for multisets, not just finite sets. -/
theorem exists_bh_of_finite_field
    (F K : Type*) [Field F] [Field K] [Algebra F K]
    [Finite F] [Finite K] [FiniteDimensional F K]
    (h : ℕ) (hdegree : Module.finrank F K = h) (hge : 2 ≤ h) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (Nat.card K - 2) ∧ A.card = Nat.card F ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = h → m₂.card = h →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have hd : (minpoly F (g : K)).natDegree = h :=
    (generator_minpoly_natDegree (F := F) g hg).trans hdegree
  have hout : (g : K) ∉ (algebraMap F K).range := by
    apply (minpoly.two_le_natDegree_iff (IsIntegral.of_finite F (g : K))).mp
    rwa [hd]
  choose a ha hpow using exists_translate_exponent (F := F) g hg hout
  have hinj : Function.Injective a := by
    intro s t hast
    apply (algebraMap F K).injective
    have heq : (g : K) - algebraMap F K s = (g : K) - algebraMap F K t := by
      rw [← hpow s, ← hpow t, hast]
    exact sub_right_inj.mp heq
  have hprod (s : Multiset F) :
      (s.map (fun t ↦ (g : K) - algebraMap F K t)).prod =
        (g : K) ^ (s.map a).sum := by
    simp_rw [← hpow]
    simpa only [Multiset.map_map, Function.comp_def] using
      prod_map_pow_eq_pow_sum (g : K) (s.map a)
  refine ⟨Finset.univ.image a, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact ha t
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]
  · intro m₁ m₂ h₁ h₂ hm₁ hm₂ heq
    obtain ⟨s, rfl⟩ := exists_multiset_map_of_mem_range a m₁ (fun x hx ↦ by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (hm₁ x hx)
      exact ⟨t, ht⟩)
    obtain ⟨t, rfl⟩ := exists_multiset_map_of_mem_range a m₂ (fun x hx ↦ by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (hm₂ x hx)
      exact ⟨t, ht⟩)
    apply congrArg (Multiset.map a)
    apply multiset_eq_of_prod_sub_eq hd (by omega)
      (by simpa only [Multiset.card_map] using h₁)
      (by simpa only [Multiset.card_map] using h₂)
    rw [hprod, hprod, heq]

/-- The finite Bose–Chowla `B₃` construction, with the sharp endpoint `p^3 - 2`.
This theorem does not assert the asymptotic conjecture in `Submission/Spec.lean`. -/
theorem exists_b3 (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 3 - 2) ∧ A.card = p ∧
      ∀ m₁ m₂ : Multiset ℕ,
        m₁.card = 3 → m₂.card = 3 →
        (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
        m₁.sum = m₂.sum → m₁ = m₂ := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [GaloisField.card p 3 (by decide), Nat.card_eq_fintype_card, ZMod.card] using
    exists_bh_of_finite_field (ZMod p) (GaloisField p 3) 3
      (GaloisField.finrank p (by decide)) (by decide)

end Erdos241.BoseChowla

