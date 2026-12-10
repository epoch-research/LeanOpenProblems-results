import Mathlib

/-!
# Rectangular multivariate interpolation

Evaluation columns of the monomials with exponents in `Fin m` span all functions
on any `M ≤ m` distinct points.  The proof works over finite fields as well: for
each *pair* of points we pick a separating coordinate, without projecting all
points along one common direction.
-/

namespace Erdos571.Work.Dimension

open Finset

variable {K : Type*} [Field K] {I : Type*} [Fintype I] {a m M : ℕ}

/-- Evaluation of one polynomial from a family with individual degrees `< m`. -/
noncomputable def Ev (c : Fin a × (I → Fin m) → K) (i : Fin a) (x : I → K) : K := by
  classical
  exact ∑ h : I → Fin m, c (i, h) * ∏ j, x j ^ (h j).val

/-- Unfold `Ev` using the caller's finite enumeration of monomials (which need
not be definitionally equal to the classical one in `Ev`). -/
theorem Ev_eq_sum [Fintype (I → Fin m)] (c : Fin a × (I → Fin m) → K) (i : Fin a) (x : I → K) :
    Ev c i x = ∑ h : I → Fin m, c (i, h) * ∏ j, x j ^ (h j).val := by
  unfold Ev
  apply sum_congr
  · ext; simp
  · intro _ _; rfl

/-- The evaluation column of a single rectangular monomial. -/
def column (x : Fin M → I → K) (h : I → Fin m) (r : Fin M) : K :=
  ∏ j, x r j ^ (h j).val

/-- All evaluations of a polynomial of total degree `< m` lie, as a vector,
in the span of the rectangular columns. -/
private theorem eval_mem_span (x : Fin M → I → K) (p : MvPolynomial I K)
    (hp : p.totalDegree < m) :
    (fun r => MvPolynomial.eval (x r) p) ∈ Submodule.span K (Set.range (column (m := m) x)) := by
  classical
  let v (d : I →₀ ℕ) : Fin M → K := fun r => ∏ j, x r j ^ d j
  have heq : (fun r => MvPolynomial.eval (x r) p) = ∑ d ∈ p.support, p.coeff d • v d := by
    funext r
    simp [MvPolynomial.eval_eq', v, Finset.sum_apply]
  rw [heq]
  apply Submodule.sum_mem
  intro d hd
  apply Submodule.smul_mem
  let h (j : I) : Fin m := ⟨d j, (MvPolynomial.monomial_le_degreeOf j hd).trans_lt
    ((p.degreeOf_le_totalDegree j).trans_lt hp)⟩
  exact Submodule.subset_span ⟨h, rfl⟩

/-- A product of `M-1` affine factors gives a delta function at a selected point. -/
theorem exists_separator (x : Fin M → I → K) (hd : Function.Injective x) (r : Fin M) :
    ∃ p : MvPolynomial I K, p.totalDegree < M ∧
      ∀ q, MvPolynomial.eval (x q) p = if q = r then 1 else 0 := by
  classical
  let T := (univ : Finset (Fin M)).erase r
  have hdiff (q : T) : ∃ j : I, x r j ≠ x q j := by
    by_contra! h
    exact (mem_erase.mp q.property).1 (hd (funext h)).symm
  choose j hj using hdiff
  let L (q : T) : MvPolynomial I K :=
    MvPolynomial.C ((x r (j q) - x q (j q))⁻¹) * (MvPolynomial.X (j q) - MvPolynomial.C (x q (j q)))
  have hL (q : T) : (L q).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa using MvPolynomial.totalDegree_sub_C_le (MvPolynomial.X (j q)) (x q (j q))
  refine ⟨∏ q, L q, (MvPolynomial.totalDegree_finsetProd _ L).trans_lt ?_, ?_⟩
  · calc
      ∑ q, (L q).totalDegree ≤ ∑ _q : T, 1 := sum_le_sum fun q _ => hL q
      _ < M := by
        simpa [T] using (card_erase_lt_of_mem (mem_univ r))
  · intro q
    rw [map_prod]
    split_ifs with hqr
    · subst q
      apply prod_eq_one
      intro q _
      simp [L, inv_mul_cancel₀ (sub_ne_zero.mpr (hj q))]
    · apply prod_eq_zero (mem_univ (⟨q, mem_erase.mpr ⟨hqr, mem_univ _⟩⟩ : T))
      simp [L]

/-- Full column span (equivalently, full row rank) of the multivariate evaluation matrix. -/
theorem span_column_eq_top (x : Fin M → I → K) (hm : M ≤ m) (hd : Function.Injective x) :
    Submodule.span K (Set.range (column (m := m) x)) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun K (Fin M)).span_eq, Submodule.span_le, Set.range_subset_iff]
  intro r
  obtain ⟨p, hp, he⟩ := exists_separator x hd r
  have eq : (Pi.basisFun K (Fin M)) r = (fun q => MvPolynomial.eval (x q) p) := by
    funext q
    simp [Pi.basisFun_apply, Pi.single_apply, he, eq_comm]
  rw [eq]
  exact eval_mem_span x p (hp.trans_le hm)

/-- Matrix-rank version of `span_column_eq_top`; the field can itself be an
intermediate field containing all the coordinates of the points. -/
theorem evaluation_rank [Fintype (I → Fin m)] (x : Fin M → I → K) (hm : M ≤ m) (hd : Function.Injective x) :
    (Matrix.of fun r (h : I → Fin m) => column x h r).rank = M := by
  rw [Matrix.rank_eq_finrank_span_cols]
  change Module.finrank K (Submodule.span K (Set.range (column (m := m) x))) = M
  rw [span_column_eq_top x hm hd]
  simp

/-- Some of the monomial columns form a basis, without taking linear
combinations to change the monomial index set. -/
theorem exists_column_basis (x : Fin M → I → K) (hm : M ≤ m) (hd : Function.Injective x) :
    ∃ (P : Set (I → Fin m)) (b : Module.Basis P K (Fin M → K)),
      ∀ p : P, b p = column x p.val := by
  classical
  let V := column (m := m) x
  obtain ⟨P, _, _, hsp, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K V) (Set.empty_subset (Set.univ : Set (I → Fin m)))
  rw [Set.image_univ, Set.image_eq_range] at hsp
  have ht : ⊤ ≤ Submodule.span K (Set.range fun p : P => V p.val) := by
    rw [← span_column_eq_top x hm hd]
    exact Submodule.span_le.mpr hsp
  exact ⟨P, Module.Basis.mk hli ht, Module.Basis.mk_apply hli ht⟩

end Erdos571.Work.Dimension
