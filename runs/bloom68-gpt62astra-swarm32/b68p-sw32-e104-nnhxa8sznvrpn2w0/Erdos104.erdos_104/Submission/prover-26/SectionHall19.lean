import Mathlib

/-!
# Three Galois orbits with the distinct-primary pair rule

Here `w i` is a primary value, and `a i` is attached to the *lift*, not a priori to the
primary. `PairRule` allows independent lifts in every pair of distinct slots. No triple lift
or transitivity on pairs is assumed.

* `hall_alternative`: repeated singleton or three copies of the same two-sheet orbit.
* `TwoSheets.common_linear_polynomial`: one `P : K[X]` works for all slots and lifts.
* `PairRule.singleton_descent`: in the singleton/other case the coefficients are `c,c,-c`.
* `algebraicClosure_alternative`: packages the forks in an algebraically closed algebraic
  extension. The individual descents work in any Galois extension, even infinite.

This file treats only the orbit and coefficient descent step, not the geometry excluding a
common singleton or the final section obstruction.
-/

namespace Erdos104.SectionHall19

open Polynomial

variable (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The primary orbit, i.e. the set of values `σ x` for all `K`-automorphisms. -/
abbrev wOrbit (x : Ω) : Set Ω := MulAction.orbit Gal(Ω/K) x

/-- All comparisons are between *independently* chosen lifts. -/
def PairRule (w a : Fin 3 → Ω) : Prop :=
  ∀ (i j : Fin 3), i ≠ j → ∀ σ τ : Gal(Ω/K),
    σ (w i) ≠ τ (w j) → σ (a i) + τ (a j) = 0

/-- Two different slots have the same singleton primary orbit. -/
def RepeatedSingleton (w : Fin 3 → Ω) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ w j = w i ∧ wOrbit K (w i) = {w i}

/-- All three primary orbits are one and the same two-element set. -/
def TwoSheets (w : Fin 3 → Ω) : Prop :=
  ∃ p q : Ω, p ≠ q ∧ ∀ i, wOrbit K (w i) = {p, q}

/-- All three singleton orbits coincide. The pair rule alone cannot exclude this. -/
def CommonSingleton (w : Fin 3 → Ω) : Prop :=
  ∃ p : Ω, ∀ i, wOrbit K (w i) = {p}

variable {K} {w a : Fin 3 → Ω}

/-- Slots can be reordered without changing the hypothesis. -/
theorem PairRule.reindex (h : PairRule K w a) (e : Equiv.Perm (Fin 3)) :
    PairRule K (w ∘ e) (a ∘ e) :=
  fun i j hij => h (e i) (e j) (e.injective.ne hij)

/-- Representatives may even be conjugated *independently* in the three slots. -/
theorem PairRule.changeLifts (h : PairRule K w a) (γ : Fin 3 → Gal(Ω/K)) :
    PairRule K (fun i => γ i (w i)) (fun i => γ i (a i)) :=
  fun i j hij σ τ => h i j hij ((γ i).trans σ) ((γ j).trans τ)

private theorem exists_unused (i j : Fin 3) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide +revert

private theorem slots_cover {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (l : Fin 3) : l = i ∨ l = j ∨ l = k := by decide +revert

/-- There is no system of distinct representatives: three independent choices of primaries
in distinct slots must include an equality. -/
theorem PairRule.no_three_distinct [CharZero K] (h : PairRule K w a) (ha : ∀ i, a i ≠ 0)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p q r : Ω}
    (hp : p ∈ wOrbit K (w i)) (hq : q ∈ wOrbit K (w j)) (hr : r ∈ wOrbit K (w k)) :
    p = q ∨ p = r ∨ q = r := by
  obtain ⟨σ, rfl⟩ := hp
  obtain ⟨τ, rfl⟩ := hq
  obtain ⟨υ, rfl⟩ := hr
  change σ (w i) = τ (w j) ∨ σ (w i) = υ (w k) ∨ τ (w j) = υ (w k)
  by_contra! hn
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have htwo : (2 : Ω) * σ (a i) = 0 := by
    linear_combination h i j hij σ τ hn.1 + h i k hik σ υ hn.2.1 - h j k hjk τ υ hn.2.2
  exact (mul_ne_zero (by norm_num : (2 : Ω) ≠ 0) ((map_ne_zero σ).mpr (ha i))) htwo

/-- The three-orbit Hall alternative. In the second branch *every* orbit attains *both*
values, not just that their union is contained in a set of size at most two. -/
theorem hall_alternative [CharZero K] (h : PairRule K w a) (ha : ∀ i, a i ≠ 0) :
    RepeatedSingleton K w ∨ TwoSheets K w := by
  classical
  have self (t : Fin 3) : w t ∈ wOrbit K (w t) := MulAction.mem_orbit_self _
  obtain ⟨i, j, hij, hji⟩ : ∃ i j : Fin 3, i ≠ j ∧ w j = w i := by
    rcases h.no_three_distinct ha (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (by decide) (self _) (self _) (self _) with e | e | e
    · exact ⟨0, 1, by decide, e.symm⟩
    · exact ⟨0, 2, by decide, e.symm⟩
    · exact ⟨1, 2, by decide, e.symm⟩
  by_cases hs : wOrbit K (w i) = {w i}
  · exact Or.inl ⟨i, j, hij, hji, hs⟩
  obtain ⟨k, hik, hjk⟩ := exists_unused i j
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ wOrbit K (w i), q ≠ w i := by
    by_contra! hu
    exact hs (Set.eq_singleton_iff_unique_mem.mpr ⟨self i, hu⟩)
  have hqj : q ∈ wOrbit K (w j) := hji ▸ hq
  -- Comparing distinct representatives in i,j traps the third orbit inside their pair.
  have hsub : wOrbit K (w k) ⊆ {w i, q} := by
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h.no_three_distinct ha hij hik hjk (self i) hqj hr with e | e | e
    · exact (hqp e.symm).elim
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hinc : ({w i, q} : Set Ω) ⊆ wOrbit K (w i) :=
    Set.insert_subset_iff.mpr ⟨self i, Set.singleton_subset_iff.mpr hq⟩
  -- Orbits that meet are equal; this also gives the reverse inclusion for the third slot.
  have hki : wOrbit K (w k) = wOrbit K (w i) := MulAction.orbit_eq_iff.mpr (hinc (hsub (self k)))
  rw [hki] at hsub
  have hpq := hsub.antisymm hinc
  refine Or.inr ⟨w i, q, hqp.symm, fun l => ?_⟩
  rcases slots_cover hij hik hjk l with e | e | e
  · rw [e, hpq]
  · rw [e, hji, hpq]
  · rw [e, hki, hpq]

/-- Once a common singleton is excluded, one can reorder the slots so `0,1` are the
repetition and `2` is genuinely different. Its entire orbit then misses the singleton. -/
theorem RepeatedSingleton.order_other (hr : RepeatedSingleton K w) (hn : ¬ CommonSingleton K w) :
    ∃ e : Equiv.Perm (Fin 3), w (e 1) = w (e 0) ∧ wOrbit K (w (e 0)) = {w (e 0)} ∧
      w (e 2) ≠ w (e 0) := by
  obtain ⟨i, j, hij, hji, hs⟩ := hr
  have perm : ∀ i j : Fin 3, i ≠ j → ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by decide
  obtain ⟨e, he0, he1⟩ := perm i j hij
  refine ⟨e, he1 ▸ he0 ▸ hji, he0 ▸ hs, ?_⟩
  intro he2
  apply hn
  refine ⟨w i, fun l => ?_⟩
  obtain ⟨l, rfl⟩ := e.surjective l
  rcases slots_cover (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) l with
    rfl | rfl | rfl
  · rwa [he0]
  · rwa [he1, hji]
  · rwa [he2, he0]

theorem TwoSheets.orbit_eq (hs : TwoSheets K w) (i j : Fin 3) :
    wOrbit K (w i) = wOrbit K (w j) := by
  obtain ⟨p, q, hpq, horb⟩ := hs
  rw [horb i, horb j]

/-! ### Relating the explicit orbit descriptions to primary degrees -/

/-- Primary orbits agree with the root sets of the corresponding minimal polynomials. -/
theorem rootSet_minpoly_eq_wOrbit [Normal K Ω] (x : Ω) :
    (minpoly K x).rootSet Ω = wOrbit K x := by
  ext y
  exact (isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral x)).symm.trans
    (eq_comm.trans (Normal.minpoly_eq_iff_mem_orbit Ω))

theorem natDegree_minpoly_eq_wOrbit_ncard [IsGalois K Ω] (x : Ω) :
    (minpoly K x).natDegree = (wOrbit K x).ncard := by
  classical
  rw [← rootSet_minpoly_eq_wOrbit, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K x)
    (Normal.splits inferInstance x)).symm

theorem natDegree_minpoly_of_singleton [IsGalois K Ω] {x : Ω} (hs : wOrbit K x = {x}) :
    (minpoly K x).natDegree = 1 := by
  rw [natDegree_minpoly_eq_wOrbit_ncard, hs, Set.ncard_singleton]

theorem TwoSheets.minpoly_eq [Normal K Ω] (hs : TwoSheets K w) (i j : Fin 3) :
    minpoly K (w i) = minpoly K (w j) := by
  apply (Normal.minpoly_eq_iff_mem_orbit Ω).mpr
  change w i ∈ wOrbit K (w j)
  rw [← hs.orbit_eq i j]
  exact MulAction.mem_orbit_self _

theorem TwoSheets.natDegree_minpoly [IsGalois K Ω] (hs : TwoSheets K w) (i : Fin 3) :
    (minpoly K (w i)).natDegree = 2 := by
  obtain ⟨p, q, hpq, horb⟩ := hs
  rw [natDegree_minpoly_eq_wOrbit_ncard, horb i, Set.ncard_pair hpq]

/-! ### Coefficient descent -/

/-- In two sheets the coefficient depends only on the lifted primary, even when the two
lifts being compared are in the *same* slot. Use a third slot on the opposite sheet. -/
theorem TwoSheets.coeff_eq_of_lift_eq (hs : TwoSheets K w) (h : PairRule K w a)
    {i j : Fin 3} (σ τ : Gal(Ω/K)) (hw : σ (w i) = τ (w j)) : σ (a i) = τ (a j) := by
  obtain ⟨p, q, hpq, horb⟩ := hs
  obtain ⟨k, hik, hjk⟩ := exists_unused i j
  obtain ⟨r, hr, hne⟩ : ∃ r ∈ wOrbit K (w k), σ (w i) ≠ r := by
    by_cases ep : σ (w i) = p
    · exact ⟨q, by rw [horb k]; simp, ep ▸ hpq⟩
    · exact ⟨p, by rw [horb k]; simp, ep⟩
  obtain ⟨υ, hυ⟩ := hr
  change υ (w k) = r at hυ
  have hσυ : σ (w i) ≠ υ (w k) := hυ ▸ hne
  exact add_right_cancel ((h i k hik σ υ hσυ).trans (h j k hjk τ υ (hw ▸ hσυ)).symm)

/-- Stabilizer descent for any (possibly infinite) Galois field extension. If fixing `x`
forces fixing `b`, then `b` is a *polynomial* in `x` over the base field. -/
theorem exists_polynomial_of_stabilizer [IsGalois K Ω] {x b : Ω}
    (h : ∀ σ : Gal(Ω/K), σ x = x → σ b = b) : ∃ P : K[X], b = aeval x P := by
  have hb : b ∈ (IntermediateField.adjoin K {x}).toSubalgebra := by
    change b ∈ IntermediateField.adjoin K {x}
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin K {x}),
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact h σ ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x
      (IntermediateField.mem_adjoin_simple_self K x))
  rw [IntermediateField.adjoin_toSubalgebra, Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨P, hP⟩ := hb
  exact ⟨P, hP.symm⟩

/-- A single polynomial of degree at most one gives the coefficient in *all* slots on *all*
conjugate lifts. Descend in slot `0` by its stabilizer, reduce modulo its quadratic minimal
polynomial, then transport with the polynomial coefficients unchanged. -/
theorem TwoSheets.common_linear_polynomial [IsGalois K Ω] (hs : TwoSheets K w)
    (h : PairRule K w a) : ∃ P : K[X], P.natDegree < 2 ∧ ∀ (i : Fin 3) (σ : Gal(Ω/K)),
      σ (a i) = aeval (σ (w i)) P := by
  obtain ⟨P, hP⟩ := exists_polynomial_of_stabilizer (K := K) (x := w 0) (b := a 0)
    (fun σ hw => hs.coeff_eq_of_lift_eq h (i := 0) (j := 0) σ 1 hw)
  let Q := P %ₘ minpoly K (w 0)
  have hQ : a 0 = aeval (w 0) Q := hP.trans (minpoly.aeval_modByMonic_minpoly P _).symm
  refine ⟨Q, ?_, fun i σ => ?_⟩
  · rw [← hs.natDegree_minpoly 0]
    exact natDegree_modByMonic_lt P (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (minpoly.ne_one K _)
  · have hm : σ (w i) ∈ wOrbit K (w 0) := (hs.orbit_eq i 0) ▸ MulAction.mem_orbit (w i) σ
    obtain ⟨τ, hτ⟩ := hm
    change τ (w 0) = σ (w i) at hτ
    calc
      σ (a i) = τ (a 0) := hs.coeff_eq_of_lift_eq h σ τ hτ.symm
      _ = aeval (τ (w 0)) Q := by rw [hQ, aeval_algHom_apply τ]
      _ = aeval (σ (w i)) Q := by rw [hτ]

/-- Common-polynomial interface with arbitrary Galois lifts, omitting the degree bound. -/
theorem TwoSheets.common_polynomial_all_lifts [IsGalois K Ω] (hs : TwoSheets K w)
    (h : PairRule K w a) : ∃ P : K[X], ∀ (i : Fin 3) (σ : Gal(Ω/K)),
      σ (a i) = aeval (σ (w i)) P := by
  obtain ⟨P, _, hP⟩ := hs.common_linear_polynomial h
  exact ⟨P, hP⟩

/-- Identity-lift interface for the common two-sheet polynomial. -/
theorem TwoSheets.common_polynomial [IsGalois K Ω] (hs : TwoSheets K w) (h : PairRule K w a) :
    ∃ P : K[X], ∀ i, a i = aeval (w i) P := by
  obtain ⟨P, hP⟩ := hs.common_polynomial_all_lifts h
  exact ⟨P, fun i => hP i 1⟩

/-- Singleton primary orbit means that every lift fixes the primary. -/
theorem wOrbit_singleton_iff_fixed {x : Ω} :
    wOrbit K x = {x} ↔ ∀ σ : Gal(Ω/K), σ x = x := by
  constructor
  · intro h σ
    exact (Set.eq_singleton_iff_unique_mem.mp h).2 _ ⟨σ, rfl⟩
  · intro h
    exact Set.eq_singleton_iff_unique_mem.mpr ⟨MulAction.mem_orbit_self _, fun _ ⟨σ, e⟩ =>
      e ▸ h σ⟩

/-- In a Galois extension, singleton primaries are exactly the base values. -/
theorem wOrbit_singleton_iff_mem_range [IsGalois K Ω] {x : Ω} :
    wOrbit K x = {x} ↔ x ∈ Set.range (algebraMap K Ω) :=
  wOrbit_singleton_iff_fixed.trans (InfiniteGalois.mem_range_algebraMap_iff_fixed x).symm

/-- Two slots share a fixed primary and the third primary is different. All lifts of the
first two have value `c` and all lifts of the third have value `-c`, for a *base* `c`.
It suffices to assume `w k ≠ w i`: since `w i` is fixed, **every** third conjugate compares. -/
theorem PairRule.singleton_descent [IsGalois K Ω] (h : PairRule K w a) {i j k : Fin 3}
    (hji : w j = w i) (hs : wOrbit K (w i) = {w i}) (hki : w k ≠ w i) :
    ∃ c : K, ∀ σ : Gal(Ω/K), σ (a i) = algebraMap K Ω c ∧ σ (a j) = algebraMap K Ω c ∧
      σ (a k) = algebraMap K Ω (-c) := by
  have hf := wOrbit_singleton_iff_fixed.mp hs
  have cmp {t : Fin 3} (ht : w t = w i) (σ τ : Gal(Ω/K)) : σ (a t) + τ (a k) = 0 := by
    have htk : t ≠ k := by rintro rfl; exact hki ht
    apply h t k htk σ τ
    rw [ht, hf σ, ← hf τ]
    exact τ.injective.ne hki.symm
  have hfix (σ : Gal(Ω/K)) : σ (a i) = a i :=
    add_right_cancel ((cmp rfl σ 1).trans (cmp rfl 1 1).symm)
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (a i)).mpr hfix
  refine ⟨c, fun σ => ⟨(hfix σ).trans hc.symm, ?_, ?_⟩⟩
  · have e : σ (a j) = a i := add_right_cancel ((cmp hji σ 1).trans (cmp rfl 1 1).symm)
    exact e.trans hc.symm
  · rw [map_neg, hc]
    exact eq_neg_of_add_eq_zero_right (cmp rfl 1 σ)

/-- Simple-field membership version of singleton descent. -/
theorem PairRule.singleton_mem [IsGalois K Ω] (h : PairRule K w a) {i j k : Fin 3}
    (hji : w j = w i) (hs : wOrbit K (w i) = {w i}) (hki : w k ≠ w i) :
    a i = a j ∧ a i ∈ Set.range (algebraMap K Ω) ∧ a k ∈ IntermediateField.adjoin K {w k} := by
  obtain ⟨c, hc⟩ := h.singleton_descent hji hs hki
  obtain ⟨hi, hj, hk⟩ := hc 1
  change a k = algebraMap K Ω (-c) at hk
  refine ⟨hi.trans hj.symm, ⟨c, hi.symm⟩, ?_⟩
  rw [hk]
  exact (IntermediateField.adjoin K {w k}).algebraMap_mem (-c)

/-! ### Packaged fork for the section argument -/

variable (K) in
/-- After removing the geometrically impossible common singleton, either the reordered
singleton case has one nonzero base coefficient (and its negative), or the two-sheet case
has one nonzero affine polynomial over the base. Both descriptions quantify over all lifts. -/
def DescendedCases (w a : Fin 3 → Ω) : Prop :=
  (∃ (e : Equiv.Perm (Fin 3)) (c : K), w (e 1) = w (e 0) ∧ wOrbit K (w (e 0)) = {w (e 0)} ∧
    w (e 2) ≠ w (e 0) ∧ c ≠ 0 ∧ ∀ σ : Gal(Ω/K), σ (a (e 0)) = algebraMap K Ω c ∧
      σ (a (e 1)) = algebraMap K Ω c ∧ σ (a (e 2)) = algebraMap K Ω (-c)) ∨
  (TwoSheets K w ∧ ∃ P : K[X], P ≠ 0 ∧ P.natDegree < 2 ∧ ∀ (i : Fin 3) (σ : Gal(Ω/K)),
    σ (a i) = aeval (σ (w i)) P)

/-- Ready-to-use pair of branches, taking the exclusion of coinciding singleton supports
as a *separate hypothesis*. -/
theorem proper_alternative [CharZero K] [IsGalois K Ω] (h : PairRule K w a) (ha : ∀ i, a i ≠ 0)
    (hn : ¬ CommonSingleton K w) : DescendedCases K w a := by
  rcases hall_alternative h ha with hr | hs
  · obtain ⟨e, heq, hsing, hne⟩ := hr.order_other hn
    obtain ⟨c, hc⟩ := h.singleton_descent heq hsing hne
    refine Or.inl ⟨e, c, heq, hsing, hne, ?_, hc⟩
    rintro rfl
    exact ha (e 0) (by simpa using (hc 1).1)
  · obtain ⟨P, hd, hP⟩ := hs.common_linear_polynomial h
    refine Or.inr ⟨hs, P, ?_, hd, hP⟩
    rintro rfl
    exact ha 0 (by simpa using hP 0 1)

/-- Unconditional packaged classification in the stated algebraically closed algebraic
ambient field. `AlgebraicClosure K` is an instance. Only the first branch needs the external
geometric exclusion; it is not claimed to be algebraically impossible. -/
theorem algebraicClosure_alternative [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
    (h : PairRule K w a) (ha : ∀ i, a i ≠ 0) : CommonSingleton K w ∨ DescendedCases K w a := by
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  by_cases hs : CommonSingleton K w
  · exact Or.inl hs
  · exact Or.inr (proper_alternative h ha hs)

end Erdos104.SectionHall19
