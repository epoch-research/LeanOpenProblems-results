import Mathlib

/-! Polynomial obstructions obtained by eliminating the coefficients of a linear system. -/

open Finset Fintype Matrix MvPolynomial
open scoped Matrix

namespace Erdos571.AlgebraicLower

/-- A polynomial map with more outputs than parameters satisfies a polynomial identity. -/
lemma exists_poly_relation {k U V : Type} [Field k] [Fintype U] [Fintype V]
    (hc : Fintype.card U < Fintype.card V) (f : V → MvPolynomial U k) :
    ∃ P : MvPolynomial V k, P ≠ 0 ∧ aeval f P = 0 := by
  by_contra! h
  have hi : AlgebraicIndependent k f := algebraicIndependent_iff.mpr (by
    intro P hp
    by_contra hn
    exact h P hn hp)
  have hle := hi.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
    Cardinal.mk_fintype] at hle
  exact hc.not_ge (by exact_mod_cast hle)

private lemma aeval_comp_apply {k U V K : Type} [Field k] [Field K] [Algebra k K]
    (p : U → MvPolynomial V k) (x : V → K) (P : MvPolynomial U k) :
    aeval (fun i => aeval x (p i)) P = aeval x (aeval p P) := by
  have h : (aeval (fun i => aeval x (p i)) : MvPolynomial U k →ₐ[k] K) =
      (aeval x).comp (aeval p) := by ext; simp
  exact DFunLike.congr_fun h P

private lemma solve_cramer {E k : Type} [Fintype E] [DecidableEq E] [Field k]
    (M : Matrix E E k) (v : E → k) (h : M.det ≠ 0) (j : E) :
    M.det⁻¹ * ((M.cramer (M *ᵥ v)) j) = v j := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  change M.det⁻¹ * (M.det * v j) = v j
  field_simp

private lemma map_cramer {R K E : Type} [CommRing R] [CommRing K] [Fintype E] [DecidableEq E]
    (f : R →+* K) (A : Matrix E E R) (v : E → R) (j : E) :
    f (A.cramer v j) = (f.mapMatrix A).cramer (f ∘ v) j := by
  rw [cramer_eq_adjugate_mulVec, cramer_eq_adjugate_mulVec, f.map_mulVec]
  rw [← f.map_adjugate]
  rfl

/-- Consider linear equations for unknown coefficients `c : W × T × E → K`.
The block matrices `A t` and the right hand sides `B w` depend polynomially on
`U` coordinates. If a block is nonsingular, its coefficients can all be eliminated.
When this saves more than `card U - card O` parameters (plus one inverse),
the coefficients and prescribed `O` output coordinates satisfy a universal relation. -/
lemma block_relations {k U O W T E : Type} [Field k] [Fintype U] [Fintype O]
    [Fintype W] [Fintype T] [Fintype E] [DecidableEq E]
    (A : T → Matrix E E (MvPolynomial U k)) (B : W → E → MvPolynomial U k)
    (Z : O → MvPolynomial U k)
    (hc : Fintype.card U + 1 < Fintype.card O + Fintype.card W * Fintype.card E) :
    ∃ P : MvPolynomial (O ⊕ W × T × E) k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (x : U → K) (c : W × T × E → K),
      (∀ (w : W) (i : E), (aeval x) (B w i) =
        ∑ t, ∑ j, (aeval x) (A t i j) * c (w, t, j)) →
      (∃ t, ((aeval x).toRingHom.mapMatrix (A t)).det ≠ 0) →
      (aeval (Sum.elim (fun i => aeval x (Z i)) c)) P = 0 := by
  classical
  suffices h : ∀ t : T, ∃ P : MvPolynomial (O ⊕ W × T × E) k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (x : U → K) (c : W × T × E → K),
      (∀ (w : W) (i : E), (aeval x) (B w i) =
        ∑ t, ∑ j, (aeval x) (A t i j) * c (w, t, j)) →
      ((aeval x).toRingHom.mapMatrix (A t)).det ≠ 0 →
      (aeval (Sum.elim (fun i => aeval x (Z i)) c)) P = 0 by
    choose P hP hPz using h
    refine ⟨∏ t, P t, prod_ne_zero_iff.mpr (fun t _ => hP t), ?_⟩
    intro K _ _ x c hB ⟨t, ht⟩
    rw [map_prod]
    exact prod_eq_zero (mem_univ t) (hPz t K x c hB ht)
  intro t
  let J := {j : T // j ≠ t}
  let V := U ⊕ Unit ⊕ W × J × E
  let extend : MvPolynomial U k →ₐ[k] MvPolynomial V k := rename Sum.inl
  let M : Matrix E E (MvPolynomial V k) := extend.toRingHom.mapMatrix (A t)
  let y (w : W) (i : E) : MvPolynomial V k := extend (B w i) -
      ∑ j : J, ∑ e, extend (A j.1 i e) * X (.inr (.inr (w, j, e)))
  let f (v : O ⊕ W × T × E) : MvPolynomial V k := match v with
    | .inl o => extend (Z o)
    | .inr (w, j, e) => if hj : j = t then
        X (.inr (.inl ())) * M.cramer (y w) e else X (.inr (.inr (w, ⟨j, hj⟩, e)))
  have cardJ : Fintype.card J + 1 = Fintype.card T := by
    have hcpl := Fintype.card_subtype_compl (fun j : T => j = t)
    change Fintype.card {j : T // j ≠ t} + 1 = _
    simp only [Fintype.card_subtype_eq] at hcpl
    have := Fintype.card_pos_iff.mpr (⟨t⟩ : Nonempty T)
    have hJ' : Fintype.card {j : T // j ≠ t} = Fintype.card T - 1 := hcpl
    rw [hJ']
    omega
  have hd : Fintype.card V < Fintype.card (O ⊕ W × T × E) := by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
    rw [← cardJ, Nat.add_mul, one_mul, Nat.mul_add]
    omega
  obtain ⟨P, hn, hv⟩ := exists_poly_relation hd f
  refine ⟨P, hn, ?_⟩
  intro K _ _ x c hB ht
  let m : Matrix E E K := (aeval x).toRingHom.mapMatrix (A t)
  let pars : V → K := Sum.elim x (Sum.elim (fun _ => m.det⁻¹) (fun ⟨w,j,e⟩ => c (w,j.1,e)))
  have rext (Q : MvPolynomial U k) : aeval pars (extend Q) = aeval x Q := by
    rw [show extend Q = rename Sum.inl Q from rfl, aeval_rename]
    rfl
  have hM : (aeval pars).toRingHom.mapMatrix M = m := by
    ext i j
    exact rext _
  have hy (w : W) : (aeval pars) ∘ y w = m *ᵥ (fun j => c (w,t,j)) := by
    ext i
    simp only [Function.comp_apply, y, map_sub, map_sum, map_mul, rext, aeval_X]
    change aeval x (B w i) - (∑ j : J, ∑ e, aeval x (A j.1 i e) * c (w,j.1,e)) =
      ∑ j, aeval x (A t i j) * c (w,t,j)
    rw [hB]
    have hh := Fintype.sum_subtype_add_sum_subtype (fun j => j = t)
      (fun j : T => ∑ e, aeval x (A j i e) * c (w,j,e))
    apply sub_eq_iff_eq_add.mpr
    convert hh.symm using 2
    simp
    exact congrArg (fun j : T => ∑ e, aeval x (A j i e) * c (w,j,e)) ((default : {j : T // j = t}).2.symm)
  have hs : (Sum.elim (fun o => aeval x (Z o)) c) = fun i => aeval pars (f i) := by
    funext v
    rcases v with o | ⟨w, j, e⟩
    · exact (rext _).symm
    · by_cases hj : j = t
      · subst j
        change c _ = (aeval pars) (if h : t = t then _ else _)
        rw [dif_pos rfl, map_mul, aeval_X]
        change c (w,t,e) = m.det⁻¹ * (aeval pars).toRingHom (M.cramer (y w) e)
        rw [map_cramer, hM]
        change c _ = m.det⁻¹ * m.cramer ((aeval pars) ∘ y w) e
        rw [hy]
        exact (solve_cramer m (fun j => c (w,t,j)) ht e).symm
      · change c _ = (aeval pars) (if h : j = t then _ else _)
        rw [dif_neg hj, aeval_X]
        rfl
  rw [hs, aeval_comp_apply, hv, map_zero]

end Erdos571.AlgebraicLower
