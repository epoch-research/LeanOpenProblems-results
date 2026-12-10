import Mathlib

/-!
# A polynomial constraint from a full-rank linear system

For each possible nonsingular column minor, parametrize the solutions by the original
parameters, the right-hand sides, the nonpivot coordinates, and one inverse determinant.
There are fewer parameters than output coordinates, so this parametrization satisfies a
nonzero polynomial relation. Multiplication combines the relations for different minors.
-/

namespace Erdos571.Poly

open MvPolynomial
open scoped BigOperators Matrix

/-- More polynomial outputs than inputs force a relation in the kernel of substitution. -/
private theorem exists_relation {I O : Type} [Fintype I] [Fintype O]
    (q : O → MvPolynomial I (ZMod 2)) (h : Fintype.card I < Fintype.card O) :
    ∃ P : MvPolynomial O (ZMod 2), P ≠ 0 ∧ aeval q P = 0 := by
  classical
  by_contra! hno
  have hi : AlgebraicIndependent (ZMod 2) q := algebraicIndependent_iff.mpr fun p hp => by
    by_contra hne
    exact hno p hne hp
  exact h.not_ge (by simpa [Cardinal.mk_fintype] using hi.cardinalMk_le_trdeg)

section Pivot

variable {Row Col Free R : Type} (e : Row ⊕ Free ≃ Col)

/-- The columns indexed by the left summand form the square pivot matrix. -/
private def pivot (A : Matrix Row Col R) : Matrix Row Row R :=
  fun i j => A i (e (.inl j))

/-- Move the terms at the free columns to the right-hand side. -/
private def rhs [Ring R] [Fintype Free] (A : Matrix Row Col R) (c : R) (u : Free → R) : Row → R :=
  fun i => c - ∑ k, A i (e (.inr k)) * u k

variable [Fintype Row] [DecidableEq Row] [Fintype Free]

/-- Polynomial reconstruction of the pivot coordinates with `d` as the formal inverse
of the pivot determinant. On the free columns this returns the supplied coordinates `u`. -/
private noncomputable def reconstruct [CommRing R] (A : Matrix Row Col R) (c d : R)
    (u : Free → R) : Col → R :=
  Sum.elim (fun i => d * ((pivot e A).adjugate *ᵥ rhs e A c u) i) u ∘ e.symm

private theorem map_reconstruct {T : Type} [CommRing R] [CommRing T] (φ : R →+* T)
    (A : Matrix Row Col R) (c d : R) (u : Free → R) (j : Col) :
    φ (reconstruct e A c d u j) = reconstruct e (A.map φ) (φ c) (φ d) (φ ∘ u) j := by
  obtain ⟨i | k, rfl⟩ := e.surjective j
  · simp only [reconstruct, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      map_mul, RingHom.map_mulVec]
    have hM : (pivot e A).adjugate.map φ = (pivot e (A.map φ)).adjugate :=
      φ.map_adjugate (pivot e A)
    have hb : φ ∘ rhs e A c u = rhs e (A.map φ) (φ c) (φ ∘ u) := by
      funext i
      simp [rhs, map_sum]
    rw [hM, hb]
  · simp [reconstruct]

/-- Specializing the inverse determinant recovers every solution with this pivot. -/
private theorem reconstruct_eq {K : Type} [Field K] [Fintype Col] (A : Matrix Row Col K)
    (v : Col → K) (c : K) (hd : (pivot e A).det ≠ 0)
    (hv : ∀ i, ∑ j, A i j * v j = c) :
    reconstruct e A c (pivot e A).det⁻¹ (fun k => v (e (.inr k))) = v := by
  let x : Row → K := fun i => v (e (.inl i))
  have hx : pivot e A *ᵥ x = rhs e A c (fun k => v (e (.inr k))) := by
    funext i
    apply eq_sub_of_add_eq
    exact (Fintype.sum_sum_type (fun j => A i (e j) * v (e j))).symm.trans
      ((e.sum_comp (fun j => A i j * v j)).trans (hv i))
  funext j
  obtain ⟨i | k, rfl⟩ := e.surjective j
  · simp only [reconstruct, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, ← hx,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, x]
  · simp [reconstruct]

end Pivot

/-- A single chart indexed by an embedding of the rows into the columns. -/
private theorem pivot_relation {Row Col Pars Tag S : Type} [Fintype Row] [DecidableEq Row]
    [Fintype Col] [Fintype Pars] [Fintype Tag] [Fintype S]
    (A : Matrix Row Col (MvPolynomial Pars (ZMod 2))) (marker : Tag → Pars)
    (hn : Fintype.card Pars + Fintype.card S + 1 < Fintype.card S * Fintype.card Row +
      Fintype.card Tag) (f : Row ↪ Col) :
    ∃ P : MvPolynomial ((S × Col) ⊕ Tag) (ZMod 2), P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (z : Pars → K) (g : S × Col → K) (c : S → K),
        (Matrix.det (fun i j : Row => aeval z (A i (f j)))) ≠ 0 →
        (∀ s i, ∑ j, aeval z (A i j) * g (s, j) = c s) → aeval (Sum.elim g (z ∘ marker)) P = 0 := by
  classical
  let Free := {k : Col // k ∉ Set.range f}
  let e : Row ⊕ Free ≃ Col := ((Equiv.ofInjective f f.injective).sumCongr (.refl Free)).trans
    (Equiv.sumCompl (· ∈ Set.range f))
  let V := Pars ⊕ S ⊕ (S × Free) ⊕ Unit
  let zVar : Pars → V := Sum.inl
  let cVar : S → V := fun s => .inr (.inl s)
  let uVar : S × Free → V := fun x => .inr (.inr (.inl x))
  let dVar : V := .inr (.inr (.inr ()))
  let A' := A.map (rename (R := ZMod 2) zVar)
  let q : ((S × Col) ⊕ Tag) → MvPolynomial V (ZMod 2) := Sum.elim
    (fun (s, j) => reconstruct e A' (X (cVar s)) (X dVar) (fun k => X (uVar (s, k))) j)
    (fun t => X (zVar (marker t)))
  have hcol : Fintype.card Col = Fintype.card Row + Fintype.card Free := by
    simpa using (Fintype.card_congr e).symm
  obtain ⟨P, hne, hP⟩ := exists_relation q (by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, hcol, Nat.mul_add]
    omega)
  refine ⟨P, hne, ?_⟩
  intro K _ _ z g c hd hg
  let B := A.map (aeval z)
  have hd' : (pivot e B).det ≠ 0 := hd
  let val : V → K := Sum.elim z (Sum.elim c (Sum.elim
    (fun (s, k) => g (s, e (.inr k))) (fun _ => (pivot e B).det⁻¹)))
  let ev := aeval (R := ZMod 2) val
  have hA : A'.map ev.toRingHom = B := by
    ext i j
    exact aeval_rename zVar val (A i j)
  have hX (i : V) : ev.toRingHom (X i) = val i := aeval_X val i
  have hq : (fun i => ev (q i)) = Sum.elim g (z ∘ marker) := by
    funext i
    rcases i with ⟨s, j⟩ | t
    · change ev.toRingHom (reconstruct e A' _ _ _ j) = g (s, j)
      rw [map_reconstruct, hA]
      simp only [hX, Function.comp_def]
      exact congrFun (reconstruct_eq e B (fun j => g (s, j)) (c s) hd' (hg s)) j
    · exact aeval_X val (zVar (marker t))
  simpa only [comp_aeval_apply, hq, map_zero] using congrArg ev hP

/-- Under the parameter-count inequality, a nonzero polynomial in the entries of `g` and
the marked coordinates of `z` vanishes on all solutions with a full-row-rank specialization
of `A`, over every extension field of `ZMod 2`. -/
theorem constraint_relation {Row Col Pars Tag S : Type}
    [Fintype Row] [Fintype Col] [Fintype Pars] [Fintype Tag] [Fintype S]
    [DecidableEq Row] [DecidableEq Col] [DecidableEq Pars] [DecidableEq Tag] [DecidableEq S]
    (A : Matrix Row Col (MvPolynomial Pars (ZMod 2))) (marker : Tag → Pars)
    (hn : Fintype.card Pars + Fintype.card S + 1 < Fintype.card S * Fintype.card Row +
      Fintype.card Tag) :
    ∃ P : MvPolynomial ((S × Col) ⊕ Tag) (ZMod 2), P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (z : Pars → K) (g : S × Col → K) (c : S → K),
        (∃ f : Row ↪ Col, (Matrix.det (fun i j : Row => aeval z (A i (f j)))) ≠ 0) →
        (∀ s i, ∑ j, aeval z (A i j) * g (s, j) = c s) → aeval (Sum.elim g (z ∘ marker)) P = 0 := by
  classical
  choose p hne hrel using pivot_relation A marker hn
  refine ⟨∏ f, p f, Finset.prod_ne_zero_iff.mpr (fun f _ => hne f), ?_⟩
  intro K _ _ z g c ⟨f, hf⟩ hg
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ f) (hrel f K z g c hf hg)

end Erdos571.Poly
