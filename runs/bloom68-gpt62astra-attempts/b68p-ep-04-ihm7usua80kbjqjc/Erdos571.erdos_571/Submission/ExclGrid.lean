import Submission.PolySpec

/-! # Uniform bounds for a grid of distinguished coordinates

A single coefficient in the expansion in the distinguished variables certifies
that the specialized relation is nonzero. Multiplication by the pairwise
differences makes it vanish even on tuples with repeated entries. Only the
coordinate grid, not the ambient field, needs to be finite.
-/

namespace E571.Poly.ExclusionProof

open Fintype Finset MvPolynomial Function

/-- View a relation as a polynomial in `S` over the coefficient-parameter ring. -/
private noncomputable def nest {I S : Type} :
    MvPolynomial (I ⊕ S) (ZMod 2) ≃ₐ[ZMod 2] MvPolynomial S (MvPolynomial I (ZMod 2)) :=
  (renameEquiv (ZMod 2) (Equiv.sumComm I S)).trans (sumAlgEquiv (ZMod 2) S I)

private theorem eval_nest {I S L : Type} [Field L] [Algebra (ZMod 2) L]
    (c : I → L) (v : S → L) (P : MvPolynomial (I ⊕ S) (ZMod 2)) :
    eval v (MvPolynomial.map (aeval c).toRingHom (nest P)) = aeval (Sum.elim c v) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [nest]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    cases j <;> simp [nest]

open scoped Classical in
private noncomputable def collisions (S R : Type) [Fintype S] [CommRing R] : MvPolynomial S R :=
  ∏ e : {p : S × S // p.1 ≠ p.2}, (X e.val.1 - X e.val.2)

private theorem collisions_ne_zero (S R : Type) [Fintype S] [CommRing R] [IsDomain R] :
    collisions S R ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr fun e _ => sub_ne_zero.mpr (X_injective.ne e.property)

private theorem map_collisions {S R L : Type} [Fintype S] [CommRing R] [CommRing L]
    (f : R →+* L) : MvPolynomial.map f (collisions S R) = collisions S L := by
  classical
  simp [collisions]

private theorem eval_collisions {S L : Type} [Fintype S] [Field L] {v : S → L}
    (h : ¬ Injective v) : eval v (collisions S L) = 0 := by
  classical
  obtain ⟨i,j,he,hne⟩ := not_injective_iff.mp h
  rw [collisions, map_prod]
  apply Finset.prod_eq_zero (i := ⟨(i,j), hne⟩) (mem_univ _)
  simp [he]

private theorem card_le_degree {n : ℕ} {L : Type} [Field L] {p : MvPolynomial (Fin n) L}
    (hn : p ≠ 0) (U : Finset L) (hz : ∀ v : Fin n → L, (∀ j, v j ∈ U) → eval v p = 0) :
    U.card ≤ p.totalDegree := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  have hpos : (0 : ℚ≥0) < U.card := by exact_mod_cast hU.card_pos
  have hf : (piFinset (fun _ : Fin n => U)).filter (fun v => eval v p = 0) =
      piFinset (fun _ : Fin n => U) := filter_eq_self.mpr fun v hv => hz v (mem_piFinset.mp hv)
  have hsz := schwartz_zippel_totalDegree hn U
  rw [hf] at hsz
  have hone : (1 : ℚ≥0) ≤ p.totalDegree / U.card := by simpa [hpos.ne'] using hsz
  have hle := (le_div_iff₀ hpos).mp hone
  exact_mod_cast (by simpa using hle : (U.card : ℚ≥0) ≤ p.totalDegree)

/-- Outside one coefficient hypersurface, a relation vanishing on all ordered
injective tuples from `U` forces `U` to have bounded size. Both the bound
and the hypersurface are chosen before the field. -/
theorem coordinate_bound {I : Type} {n : ℕ} (P : MvPolynomial (I ⊕ Fin n) (ZMod 2)) (hP : P ≠ 0) :
    ∃ (Q : MvPolynomial I (ZMod 2)) (D : ℕ), Q ≠ 0 ∧
      ∀ {L : Type} [Field L] [Algebra (ZMod 2) L] (c : I → L), aeval c Q ≠ 0 →
        ∀ U : Finset L, (∀ v : Fin n → L, (∀ j, v j ∈ U) → Injective v →
          aeval (Sum.elim c v) P = 0) → U.card ≤ D := by
  classical
  let q := nest P
  have hq : q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hP
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hq
  let H := q * collisions (Fin n) (MvPolynomial I (ZMod 2))
  refine ⟨q.coeff d, H.totalDegree, hd, ?_⟩
  intro L _ _ c hc U hv
  let f : MvPolynomial I (ZMod 2) →+* L := (aeval c).toRingHom
  have hq' : MvPolynomial.map f q ≠ 0 := by
    intro h
    apply hc
    change f (q.coeff d) = 0
    rw [← coeff_map, h, coeff_zero]
  have hH : MvPolynomial.map f H ≠ 0 := by
    rw [show H = q * _ from rfl, map_mul, map_collisions]
    exact mul_ne_zero hq' (collisions_ne_zero _ _)
  apply (card_le_degree hH U ?_).trans (Finset.sup_mono (support_map_subset f H))
  intro v hU
  rw [show H = q * _ from rfl, map_mul, map_collisions, map_mul]
  by_cases hinj : Injective v
  · rw [show eval v (MvPolynomial.map f q) = _ from eval_nest c v P, hv v hU hinj, zero_mul]
  · rw [eval_collisions hinj, mul_zero]

end E571.Poly.ExclusionProof
