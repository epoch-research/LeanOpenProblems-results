import Mathlib

/-! Algebraic core of the finite-chart approach to random algebraic graph lower bounds.
    Uses no varieties, algebraic closures, Lang–Weil, or effective Bézout bounds. -/
namespace BCResearch
open MvPolynomial
open scoped BigOperators

/-- More polynomial outputs than independent scalar inputs forces a formal relation. -/
theorem polynomial_relation {K X Y : Type} [Field K] [Fintype X] [Fintype Y]
    (h : Fintype.card X < Fintype.card Y) (F : Y → MvPolynomial X K) :
    ∃ Q : MvPolynomial Y K, Q ≠ 0 ∧ aeval F Q = 0 := by
  by_contra! hn
  have hi : AlgebraicIndependent K F := algebraicIndependent_iff.mpr fun p hp ↦
    by_contra fun h' ↦ hn p h' hp
  have hh := hi.cardinalMk_le_trdeg
  simp [Cardinal.mk_fintype] at hh
  omega

/-- One formal relation for a *finite union* of polynomial charts, uniform in every extension. -/
theorem chart_union_relation {K I Y : Type} [Field K] [Fintype I] [Fintype Y]
    (n : I → ℕ) (hn : ∀ i, n i < Fintype.card Y) (F : ∀ i, Y → MvPolynomial (Fin (n i)) K) :
    ∃ Q : MvPolynomial Y K, Q ≠ 0 ∧ ∀ i, aeval (F i) Q = 0 := by
  classical
  choose q hq hq' using fun i ↦ polynomial_relation (K := K) (by simpa using hn i) (F i)
  refine ⟨∏ i, q i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hq i), fun i ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hq' i)

/-- Elementary grid lemma, in its common-set variant. -/
theorem grid_card_le {E : Type} [Field E] {s : ℕ} {q : MvPolynomial (Fin s) E}
    (hq : q ≠ 0) (A : Finset E) (hz : ∀ z : Fin s → E, (∀ i, z i ∈ A) → eval z q = 0) :
    A.card ≤ q.totalDegree := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have h := schwartz_zippel_totalDegree hq A
  rw [Finset.filter_eq_self.mpr (fun x hx ↦ hz x (Fintype.mem_piFinset.mp hx))] at h
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow] at h
  have hA' : (0 : ℚ≥0) < A.card := by exact_mod_cast hA.card_pos
  rw [div_self (pow_ne_zero _ hA'.ne'), le_div_iff₀ hA', one_mul] at h
  exact_mod_cast h

/-- Specialization in the parameter variables of a polynomial in data and parameters. -/
noncomputable def specialize {K E Z C₀ : Type} [Field K] [Field E] [Algebra K E]
    (c : C₀ → E) (q : MvPolynomial (Z ⊕ C₀) K) : MvPolynomial Z E :=
  MvPolynomial.map (aeval c).toRingHom (sumAlgEquiv K Z C₀ q)

theorem eval_specialize {K E Z C₀ : Type} [Field K] [Field E] [Algebra K E]
    (z : Z → E) (c : C₀ → E) (q : MvPolynomial (Z ⊕ C₀) K) :
    eval z (specialize c q) = aeval (Sum.elim z c) q := by
  let φ : MvPolynomial (Z ⊕ C₀) K →+* E :=
    (eval z).comp ((MvPolynomial.map (aeval c).toRingHom).comp (sumAlgEquiv K Z C₀).toRingHom)
  suffices h : φ = (aeval (Sum.elim z c)).toRingHom by exact DFunLike.congr_fun h q
  apply MvPolynomial.ringHom_ext
  · intro a; simp [φ]
  · rintro (i | i) <;> simp [φ]

/-- Extract a uniformly useful coefficient of an eliminant, license to bound any scalar grid
    on which the specialization vanishes. -/
theorem relation_grid_certificate {K P : Type} [Field K] {s : ℕ}
    {q : MvPolynomial (Fin s ⊕ P) K} (hq : q ≠ 0) :
    ∃ (H : MvPolynomial P K) (D : ℕ), H ≠ 0 ∧
      ∀ (E : Type) [Field E] [Algebra K E] (c : P → E), aeval c H ≠ 0 → ∀ A : Finset E,
        (∀ z : Fin s → E, (∀ i, z i ∈ A) → aeval (Sum.elim z c) q = 0) → A.card ≤ D := by
  classical
  let w := sumAlgEquiv K (Fin s) P q
  have hw : w ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hq
  obtain ⟨d, hd⟩ := support_nonempty.mpr hw
  refine ⟨w.coeff d, w.totalDegree, mem_support_iff.mp hd, ?_⟩
  intro E _ _ c hc A hA
  have hne : specialize c q ≠ 0 := by
    intro hh
    exact hc (by simpa [specialize, coeff_map, w] using congrArg (coeff d) hh)
  apply (grid_card_le hne A ?_).trans
  · exact Finset.sup_mono (MvPolynomial.support_map_subset _ w)
  · intro z hz; rw [eval_specialize]; exact hA _ hz

/-- A bounded scalar image for each parameter outside one fixed hypersurface.
    This is useful when `A` is the set of values of a vertex coordinate in a rooted fiber.
    The dimensions, charts, equation `H`, and bound `D` do *not* depend on `E` or `c`. -/
theorem chart_grid_certificate {K I : Type} [Field K] [Fintype I] {s p : ℕ}
    (n : I → ℕ) (hn : ∀ i, n i < s+p)
    (F : ∀ i, (Fin s ⊕ Fin p) → MvPolynomial (Fin (n i)) K) :
    ∃ (H : MvPolynomial (Fin p) K) (D : ℕ), H ≠ 0 ∧
      ∀ (E : Type) [Field E] [Algebra K E] (c : Fin p → E), aeval c H ≠ 0 →
        ∀ A : Finset E,
          (∀ z : Fin s → E, (∀ i, z i ∈ A) → ∃ (i : I) (x : Fin (n i) → E),
            Sum.elim z c = fun j ↦ aeval x (F i j)) → A.card ≤ D := by
  classical
  obtain ⟨q, hq, hF⟩ := chart_union_relation n (fun i ↦ by simpa using hn i) F
  obtain ⟨H, D, hH, hb⟩ := relation_grid_certificate hq
  refine ⟨H, D, hH, ?_⟩
  intro E _ _ c hc A hA
  apply hb E c hc A; intro z hz
  obtain ⟨i, x, hx⟩ := hA z hz
  rw [hx, ← aeval_bind₁, bind₁, hF i, map_zero]

/-- The exceptional hypersurface can be avoided over every sufficiently large finite extension. -/
theorem exists_good_parameters {K : Type} [Field K] {p : ℕ} {H : MvPolynomial (Fin p) K}
    (hne : H ≠ 0) (E : Type) [Field E] [Algebra K E] [Fintype E]
    (hdeg : H.totalDegree < Fintype.card E) : ∃ c : Fin p → E, aeval c H ≠ 0 := by
  classical
  by_contra! h
  let Q := MvPolynomial.map (algebraMap K E) H
  have hQ : Q ≠ 0 := by
    intro h0; exact hne ((MvPolynomial.map_injective _ (algebraMap K E).injective) (h0.trans (map_zero _).symm))
  have hh := grid_card_le hQ Finset.univ fun z _ ↦ by
    simpa only [Q, eval_map, aeval_eq_eval₂Hom, coe_eval₂Hom] using h z
  have hd : Q.totalDegree ≤ H.totalDegree := Finset.sup_mono (support_map_subset _ H)
  simp only [Finset.card_univ] at hh
  omega

theorem eventually_good_parameters {K P : Type} [Field K] [Fintype P] {H : MvPolynomial P K}
    (hne : H ≠ 0) : ∃ q₀ : ℕ, ∀ (E : Type) [Field E] [Algebra K E] [Fintype E],
      q₀ < Fintype.card E → ∃ c : P → E, aeval c H ≠ 0 := by
  let e := Fintype.equivFin P
  have h' : rename e H ≠ 0 := by
    intro h
    exact hne ((rename_injective e e.injective) (h.trans (map_zero _).symm))
  refine ⟨(rename e H).totalDegree, fun E _ _ _ he ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_good_parameters h' E he
  exact ⟨c ∘ e, by simpa only [aeval_rename] using hc⟩

#print axioms chart_grid_certificate
#print axioms exists_good_parameters
end BCResearch
