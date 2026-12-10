import Submission.Projection

/-! Elimination for finite evaluation tables. For a bounded number of distinct inputs,
use a separating linear functional and solve a Vandermonde linear system for one
block of coefficients. The reciprocal determinant is a single extra parameter,
so ordinary polynomials (rather than rational functions) parameterize each chart. -/

namespace Erdos571

open MvPolynomial
open scoped BigOperators

variable {k₀ : Type} [Field k₀] [Fintype k₀]

abbrev CoeffIndex (k₀ : Type) (a e : ℕ) := Fin a × k₀ × Fin e


/-- The separating linear function with normal vector `(1,h,h²,…)`. -/
noncomputable def chartLin {R : Type*} [CommSemiring R] [Algebra k₀ R] {n : ℕ}
    (h : k₀) (x : Fin n → R) : R := ∑ j, (algebraMap k₀ R h) ^ j.val * x j

/-- A polynomial family; each base field parameter `h` indexes a block of
coefficients that can interpolate on arbitrary rows separated by `chartLin h`. -/
noncomputable def chartPoly {R : Type*} [CommSemiring R] [Algebra k₀ R] {a e n : ℕ}
    (c : CoeffIndex k₀ a e → R) (x : Fin n → R) (i : Fin a) : R :=
  ∑ h : k₀, ∑ m : Fin e, (chartLin h x)^m.val * c (i,h,m)

omit [Fintype k₀] in
private theorem chart_relation {A B : Type} [Fintype A] [Fintype B]
    (q : B → MvPolynomial A k₀) (h : Fintype.card A < Fintype.card B) :
    ∃ P : MvPolynomial B k₀, P ≠ 0 ∧ aeval q P = 0 := by
  by_contra! hn
  have hi : AlgebraicIndependent k₀ q := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    by_contra hp'
    exact hn p hp' hp
  have hc := hi.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Cardinal.mk_fintype] at hc
  exact h.not_ge (by exact_mod_cast hc)

variable {a e n s : ℕ} {V : Type} [Fintype V]

/-- Given an alleged interpolation table with `e` rows in `n` coordinates and `a`
output columns, the coefficients plus `s` marked scalar coordinates satisfy a
nonzero polynomial relation if the row-data parameters are too few. -/
theorem exists_interpolation_relation
    (x : Fin e → Fin n → MvPolynomial V k₀)
    (y : Fin e → Fin a → MvPolynomial V k₀) (w : Fin s → MvPolynomial V k₀)
    (hbase : n*(e*e) < Fintype.card k₀) (hsmall : Fintype.card V + 1 < a*e+s) :
    ∃ Ψ : MvPolynomial (CoeffIndex k₀ a e ⊕ Fin s) k₀, Ψ ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k₀ K] (v : V → K) (c : CoeffIndex k₀ a e → K),
        Function.Injective (fun t j => aeval v (x t j)) →
        (∀ t i, aeval v (y t i) = chartPoly c (fun j => aeval v (x t j)) i) →
        aeval (Sum.elim c (fun z => aeval v (w z))) Ψ = 0 := by
  classical
  let C := CoeffIndex k₀ a e
  have chart (h : k₀) :
      ∃ P : MvPolynomial (C ⊕ Fin s) k₀, P ≠ 0 ∧
        ∀ (K : Type) [Field K] [Algebra k₀ K] (v : V → K) (c : C → K),
          (Matrix.vandermonde (fun t => chartLin h (fun j => aeval v (x t j)))).det ≠ 0 →
          (∀ t i, aeval v (y t i) = chartPoly c (fun j => aeval v (x t j)) i) →
          aeval (Sum.elim c (fun z => aeval v (w z))) P = 0 := by
    let Ch := {h' : k₀ // h' ≠ h}
    let Vars := V ⊕ ((Fin a × Ch × Fin e) ⊕ Unit)
    let R := MvPolynomial Vars k₀
    let inc : MvPolynomial V k₀ →ₐ[k₀] R := rename Sum.inl
    let col : k₀ → Fin e → R := fun h' t => chartLin h' (fun j => inc (x t j))
    let A := Matrix.vandermonde (col h)
    let z (i : Fin a) (u : Ch) (m : Fin e) : R := X (.inr (.inl (i,u,m)))
    let residue (i : Fin a) (t : Fin e) : R := inc (y t i) -
        ∑ u : Ch, ∑ m : Fin e, (col u.1 t)^m.val * z i u m
    let invdet : R := X (.inr (.inr ()))
    let out : C → R := fun ⟨i,u,m⟩ => if hu : u = h then
        invdet * (A.cramer (residue i) m) else z i ⟨u,hu⟩ m
    let marked : C ⊕ Fin s → R := Sum.elim out (fun j => inc (w j))
    have eqCard : Fintype.card Ch + 1 = Fintype.card k₀ := by
      simp [Ch, Fintype.card_subtype_compl]
      have := Fintype.card_pos (α := k₀)
      omega
    have ltCard : Fintype.card Vars < Fintype.card (C ⊕ Fin s) := by
      change Fintype.card (V ⊕ ((Fin a × Ch × Fin e) ⊕ Unit)) <
        Fintype.card ((Fin a × k₀ × Fin e) ⊕ Fin s)
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
      rw [← eqCard]
      nlinarith
    obtain ⟨P,hPn,hP⟩ := chart_relation marked ltCard
    refine ⟨P,hPn,?_⟩
    intro K _ _ v c hdet hrow
    let col' (u : k₀) (t : Fin e) := chartLin u (fun j => aeval v (x t j))
    let A' := Matrix.vandermonde (col' h)
    let σ : Vars → K := Sum.elim v (Sum.elim (fun ⟨i,u,m⟩ => c (i,u.1,m)) (fun _ => A'.det⁻¹))
    let φ : R →ₐ[k₀] K := aeval σ
    have hinc (p : MvPolynomial V k₀) : φ (inc p) = aeval v p := by
      exact MvPolynomial.aeval_rename Sum.inl σ p
    have hcol (u : k₀) (t : Fin e) : φ (col u t) = col' u t := by
      simp [col,col',chartLin,hinc]
    have hfree (i : Fin a) (u : Ch) (m : Fin e) : φ (z i u m) = c (i,u.1,m) := by
      exact MvPolynomial.aeval_X σ (.inr (.inl (i,u,m)))
    have hres (i : Fin a) (t : Fin e) : φ (residue i t) = A'.mulVec (fun m => c (i,h,m)) t := by
      simp only [residue,map_sub,map_sum,map_mul,map_pow,hinc,hcol,hfree,hrow]
      rw [chartPoly, Fintype.sum_eq_add_sum_subtype_ne _ h, add_sub_cancel_right]
      rfl
    have hmat : (A.map φ) = A' := by
      ext t m
      simp [A,A', Matrix.vandermonde_apply,hcol]
    have hcram (i : Fin a) (m : Fin e) : φ (A.cramer (residue i) m) =
        A'.det * c (i,h,m) := by
      change φ.toRingHom ((A.updateCol m (residue i)).det) = _
      rw [RingHom.map_det]
      have hmc : (A.updateCol m (residue i)).map φ.toRingHom =
          A'.updateCol m (A'.mulVec (fun m => c (i,h,m))) := by
        rw [Matrix.map_updateCol]
        change (A.map φ).updateCol m (φ ∘ residue i) = _
        rw [hmat, show φ ∘ residue i = A'.mulVec (fun m => c (i,h,m)) from funext (hres i)]
      rw [show φ.toRingHom.mapMatrix (A.updateCol m (residue i)) = _ from hmc]
      change A'.cramer (A'.mulVec (fun m => c (i,h,m))) m = _
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    have hout (u : C) : φ (out u) = c u := by
      obtain ⟨i,u,m⟩ := u
      by_cases hu : u = h
      · subst u
        simp only [out,dif_pos rfl,map_mul,hcram]
        rw [show φ invdet = A'.det⁻¹ from MvPolynomial.aeval_X σ (.inr (.inr ()))]
        exact inv_mul_cancel_left₀ (show A'.det ≠ 0 from hdet) _
      · simpa [out,hu] using hfree i ⟨u,hu⟩ m
    have hm : φ ∘ marked = Sum.elim c (fun z => aeval v (w z)) := by
      funext u
      cases u with
      | inl u => exact hout u
      | inr u => exact hinc (w u)
    rw [← hm]
    exact (MvPolynomial.aeval_bind₁ σ marked P).symm.trans ((congrArg φ hP).trans (map_zero _))
  choose P hp hP using chart
  refine ⟨∏ h, P h, Finset.prod_ne_zero_iff.mpr (fun h _ => hp h), ?_⟩
  intro K _ _ v c hinj hrow
  obtain ⟨h,hh⟩ := exists_projection_det_vandermonde_ne_zero k₀ _ hinj hbase
  rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ h) (hP h K v c hh hrow)]

end Erdos571
