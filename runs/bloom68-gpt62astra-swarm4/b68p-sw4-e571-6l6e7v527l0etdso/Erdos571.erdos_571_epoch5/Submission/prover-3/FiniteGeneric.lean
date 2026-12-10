import FormalConjecturesUtil

/-!
# Bounded-degree generic tuples over a finite field

A tuple is `Generic B D` if it avoids the zeros of every nonzero polynomial over `B`
of total degree at most `D`. A generic tuple can be extended by one coordinate outside
a finite exceptional set whose size does not depend on the extension field or the tuple.
-/

namespace Erdos571.Lower

open MvPolynomial

/-- No nonzero polynomial over `B` of total degree at most `D` vanishes at `x`. -/
def Generic {I : Type} (B : Type) [Field B] {K : Type} [Field K] [Algebra B K]
    (D : ℕ) (x : I → K) : Prop :=
  ∀ P : MvPolynomial I B, P ≠ 0 → P.totalDegree ≤ D → MvPolynomial.aeval x P ≠ 0

variable {B K : Type} [Field B] [Field K] [Algebra B K] {n D : ℕ}

/-- Evaluate all variables except the first, leaving a polynomial in the new coordinate. -/
noncomputable def specializeTail (x : Fin n → K) (P : MvPolynomial (Fin (n + 1)) B) :
    Polynomial K :=
  (finSuccEquiv B n P).map (aeval x).toRingHom

/-- Evaluating the remaining variable at `y` gives evaluation on `Fin.cons y x`. -/
theorem eval_specializeTail (x : Fin n → K) (y : K) (P : MvPolynomial (Fin (n + 1)) B) :
    (specializeTail x P).eval y = aeval (Fin.cons y x : Fin (n + 1) → K) P := by
  have h : (Polynomial.aevalTower (aeval x) y).comp (finSuccEquiv B n).toAlgHom =
      aeval (Fin.cons y x : Fin (n + 1) → K) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
  rw [specializeTail, Polynomial.eval_map]
  exact AlgHom.congr_fun h P

/-- Specialization in the tail variables does not increase the total degree. -/
theorem natDegree_specializeTail_le (x : Fin n → K) (P : MvPolynomial (Fin (n + 1)) B) :
    (specializeTail x P).natDegree ≤ P.totalDegree := calc
  _ ≤ (finSuccEquiv B n P).natDegree := Polynomial.natDegree_map_le
  _ = degreeOf 0 P := natDegree_finSuccEquiv P
  _ ≤ P.totalDegree := degreeOf_le_totalDegree P 0

/-- At a generic tail, at least one nonzero coefficient of `P` survives specialization. -/
theorem Generic.specializeTail_ne_zero {x : Fin n → K} (hx : Generic B D x)
    (P : MvPolynomial (Fin (n + 1)) B) (hP : P ≠ 0) (hD : P.totalDegree ≤ D) :
    specializeTail x P ≠ 0 := by
  obtain ⟨i, hi⟩ := nonempty_support_finSuccEquiv hP
  have hi' := Polynomial.mem_support_iff.mp hi
  have hdeg := totalDegree_coeff_finSuccEquiv_add_le P i hi'
  intro h
  apply hx _ hi' ((Nat.le_add_right _ i).trans (hdeg.trans hD))
  simpa [specializeTail, Polynomial.coeff_map] using congrArg (fun q : Polynomial K ↦ q.coeff i) h

/-- The number of degree-`≤ D` test polynomials in `n + 1` variables times the root bound `D`.
This gives a uniform exceptional-set bound when `B` is finite. -/
noncomputable def genericConsBound (B : Type) [Field B] (n D : ℕ) : ℕ :=
  Nat.card (restrictTotalDegree (Fin (n + 1)) B D) * D

/-- Over a finite base, all but uniformly boundedly many choices of a new coordinate
extend a generic tuple. The extension `K` itself need not be finite. -/
theorem Generic.exists_bad_cons [Finite B] {x : Fin n → K} (hx : Generic B D x) :
    ∃ bad : Finset K, bad.card ≤ genericConsBound B n D ∧
      ∀ y ∉ bad, Generic B D (Fin.cons y x : Fin (n + 1) → K) := by
  classical
  let S := ↥(restrictTotalDegree (Fin (n + 1)) B D)
  have : Finite S := Module.finite_of_finite B
  let : Fintype S := Fintype.ofFinite S
  let roots : S → Finset K := fun P ↦ (specializeTail x P.val).roots.toFinset
  refine ⟨Finset.univ.biUnion roots, ?_, ?_⟩
  · change _ ≤ Nat.card S * D
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    apply Finset.card_biUnion_le_card_mul
    intro P _
    calc
      (roots P).card ≤ (specializeTail x P.val).roots.card := Multiset.toFinset_card_le _
      _ ≤ (specializeTail x P.val).natDegree := Polynomial.card_roots' _
      _ ≤ P.val.totalDegree := natDegree_specializeTail_le x P.val
      _ ≤ D := (mem_restrictTotalDegree _ _ _).mp P.property
  · intro y hy P hP hD hzero
    apply hy
    let Q : S := ⟨P, (mem_restrictTotalDegree _ _ _).mpr hD⟩
    refine Finset.mem_biUnion.mpr ⟨Q, Finset.mem_univ _, Multiset.mem_toFinset.mpr ?_⟩
    exact (Polynomial.mem_roots (hx.specializeTail_ne_zero P hP hD)).mpr
      ((eval_specializeTail x y P).trans hzero)

/-- Existential form of the one-coordinate bound, with the bound chosen before `K` and `x`. -/
theorem exists_generic_cons_bound (B : Type) [Field B] [Finite B] (n D : ℕ) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra B K] (x : Fin n → K), Generic B D x →
      ∃ bad : Finset K, bad.card ≤ C ∧
        ∀ y ∉ bad, Generic B D (Fin.cons y x : Fin (n + 1) → K) :=
  ⟨genericConsBound B n D, fun _ _ _ _ hx ↦ hx.exists_bad_cons⟩

/-- A single exceptional-set bound for all stages of constructing an `m`-tuple. -/
noncomputable def genericTupleBound (B : Type) [Field B] (m D : ℕ) : ℕ :=
  (Finset.range m).sup (fun n ↦ genericConsBound B n D)

/-- A uniform version for extending tuples of varying lengths `n < m`. -/
theorem Generic.exists_bad_cons_upto [Finite B] {x : Fin n → K} (hx : Generic B D x)
    {m : ℕ} (hn : n < m) :
    ∃ bad : Finset K, bad.card ≤ genericTupleBound B m D ∧
      ∀ y ∉ bad, Generic B D (Fin.cons y x : Fin (n + 1) → K) := by
  obtain ⟨bad, hb, hext⟩ := hx.exists_bad_cons
  exact ⟨bad, hb.trans (Finset.le_sup (f := fun i ↦ genericConsBound B i D)
    (Finset.mem_range.mpr hn)), hext⟩

/-- A tuple with no coordinates is generic for every degree bound. -/
theorem generic_of_isEmpty {I : Type} [IsEmpty I] (x : I → K) : Generic B D x := by
  intro P hP _
  have h : Function.Injective (aeval x : MvPolynomial I B →ₐ[B] K) :=
    aeval_injective_iff_of_isEmpty.mpr (algebraMap B K).injective
  simpa only [map_zero] using h.ne hP

/-- A finite extension larger than the uniform exceptional-set bound admits a generic tuple. -/
theorem exists_generic_of_lt_natCard [Finite B] [Finite K] {m : ℕ}
    (hK : genericTupleBound B m D < Nat.card K) : ∃ x : Fin m → K, Generic B D x := by
  classical
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hK
  suffices ∀ n ≤ m, ∃ x : Fin n → K, Generic B D x from this m le_rfl
  intro n hn
  induction n with
  | zero => exact ⟨Fin.elim0, generic_of_isEmpty _⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨bad, hb, hext⟩ := hx.exists_bad_cons_upto hn
    have hlt : bad.card < (Finset.univ : Finset K).card := hb.trans_lt hK
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨Fin.cons y x, hext y hy⟩

/-- For each length and degree, all sufficiently large finite extensions have a generic tuple. -/
theorem exists_generic_of_large_card (B : Type) [Field B] [Finite B] (m D : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Algebra B K] [Fintype K],
      N < Fintype.card K → ∃ x : Fin m → K, Generic B D x := by
  refine ⟨genericTupleBound B m D, ?_⟩
  intro K _ _ _ hK
  apply exists_generic_of_lt_natCard
  rwa [Nat.card_eq_fintype_card]

/-- Restricting a generic tuple along an injective index map preserves genericity. -/
theorem Generic.comp_of_injective {I J : Type} {x : I → K} (hx : Generic B D x)
    {f : J → I} (hf : Function.Injective f) : Generic B D (x ∘ f) := by
  intro P hP hD
  rw [← aeval_rename]
  exact hx (rename f P) (fun h ↦ hP ((rename_eq_zero_iff_of_injective P hf).mp h))
    ((totalDegree_rename_le f P).trans hD)

/-- Genericity is unchanged by a bijective reindexing. -/
theorem generic_reindex_iff {I J : Type} (e : J ≃ I) (x : I → K) :
    Generic B D (x ∘ e) ↔ Generic B D x := by
  constructor
  · intro hx
    simpa [Function.comp_def] using hx.comp_of_injective e.symm.injective
  · exact fun hx ↦ hx.comp_of_injective e.injective

end Erdos571.Lower
