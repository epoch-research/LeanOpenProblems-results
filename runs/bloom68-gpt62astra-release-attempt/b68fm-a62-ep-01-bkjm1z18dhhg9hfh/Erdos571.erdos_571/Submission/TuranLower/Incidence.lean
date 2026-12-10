import Submission.TuranLower.Cover
import Submission.TuranLower.Pivot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Coefficients in the kernel of a full-row-rank polynomial matrix.
Construct the rational chart on a pivot minor, eliminating one block of
coefficients for each polynomial simultaneously. -/

namespace TuranLower
open MvPolynomial Matrix Finset

/-- `V` indexes the layout variables, `I` the polynomials, `Row` the edge
constraints, `Col` the monomials, and `Free` the nonpivot monomials. This
chart outputs the observed layout coordinates and *all* the coefficients. -/
theorem exists_kernel_chart {k V I Row Col Free : Type} [Field k] [Fintype Row]
    [DecidableEq Row] [Fintype Col] [Fintype Free] {t : ℕ}
    (A : Matrix Row Col (MvPolynomial V k)) (obs : Fin t → MvPolynomial V k)
    (e : Row ⊕ Free ≃ Col) :
    ∃ ch : Chart k (V ⊕ I × Free) (Fin t ⊕ I × Col),
      ∀ {E : Type} [Field E] [Algebra k E] (x : V → E) (c : I × Col → E),
        ((A.map (aeval x)).submatrix id (fun j ↦ e (.inl j))).det ≠ 0 →
        (∀ i j, ∑ m, aeval x (A j m) * c (i, m) = 0) →
        ch.Hits (Sum.elim (fun l ↦ aeval x (obs l)) c) := by
  classical
  let R := MvPolynomial (V ⊕ I × Free) k
  let inc : MvPolynomial V k →ₐ[k] R := rename Sum.inl
  let B : Matrix Row Row R := fun j p ↦ inc (A j (e (.inl p)))
  let rhs (i : I) (j : Row) : R := -∑ l : Free, inc (A j (e (.inr l))) * X (.inr (i, l))
  let coeffNum (i : I) : Row ⊕ Free → R := Sum.elim
    (fun p ↦ (B.updateCol p (rhs i)).det) (fun l ↦ X (.inr (i,l)) * B.det)
  refine ⟨⟨B.det, Sum.elim (fun l ↦ inc (obs l) * B.det)
    (fun m ↦ coeffNum m.1 (e.symm m.2))⟩, ?_⟩
  intro E _ _ x c hdet hker
  let y : V ⊕ I × Free → E := Sum.elim x (fun v ↦ c (v.1, e (.inr v.2)))
  have hinc (f : MvPolynomial V k) : aeval y (inc f) = aeval x f := aeval_rename ..
  let B' := B.map (aeval y)
  have hB (j p) : B' j p = aeval x (A j (e (.inl p))) := hinc _
  have hB' : B' = (A.map (aeval x)).submatrix id (fun j ↦ e (.inl j)) := by ext; apply hB
  have hdet' : aeval y B.det = B'.det := (aeval y).map_det B
  refine ⟨y, ?_, ?_⟩
  · change aeval y B.det ≠ 0
    rwa [hdet', hB']
  have hrhs (i : I) : (aeval y) ∘ rhs i = fun j ↦ ∑ p : Row, c (i, e (.inl p)) • B' j p := by
    funext j
    have hz := hker i j
    rw [← e.sum_comp (fun m ↦ aeval x (A j m) * c (i, m)), Fintype.sum_sum_type] at hz
    simpa only [Function.comp_apply, rhs, map_neg, map_sum, map_mul, hinc, aeval_X, y,
      Sum.elim_inr, hB, smul_eq_mul, mul_comm] using (eq_neg_of_add_eq_zero_left hz).symm
  intro v
  cases v with
  | inl l => exact (congrArg₂ (· * ·) (hinc (obs l)).symm rfl).trans (map_mul ..).symm
  | inr m =>
    obtain ⟨i,m⟩ := m
    obtain ⟨j, rfl⟩ := e.surjective m
    cases j with
    | inl p =>
      change c (i, e (.inl p)) * aeval y B.det = aeval y (coeffNum i (e.symm (e (.inl p))))
      rw [e.symm_apply_apply]
      change c _ * aeval y B.det = aeval y (B.updateCol p (rhs i)).det
      rw [hdet', (aeval y).map_det]
      change c _ * B'.det = ((B.updateCol p (rhs i)).map (aeval y)).det
      rw [Matrix.map_updateCol, hrhs]
      exact (Matrix.det_updateCol_sum B' p (fun q ↦ c (i, e (.inl q)))).symm
    | inr l =>
      change c (i, e (.inr l)) * aeval y B.det = aeval y (coeffNum i (e.symm (e (.inr l))))
      simp [coeffNum, y]

/-- Uniform projection bound for finitely many systems of kernel incidences.
At each lifted layout one only has to establish surjectivity at the specialized
matrix, not exhibit a minor that works at every layout. -/
theorem incidence_projection_bound {k V I Row Col Case : Type} [Field k]
    [Fintype V] [Fintype I] [Fintype Row] [DecidableEq Row] [Fintype Col] [Fintype Case]
    {t : ℕ} (A : Case → Matrix Row Col (MvPolynomial V k))
    (obs : Case → Fin t → MvPolynomial V k)
    (hdim : Fintype.card V + Fintype.card I * (Fintype.card Col - Fintype.card Row) <
      t + Fintype.card I * Fintype.card Col) :
    ∃ (g : MvPolynomial (I × Col) k) (B : ℕ), g ≠ 0 ∧
      ∀ {E : Type} [Field E] [Algebra k E] (c : I × Col → E), aeval c g ≠ 0 →
        ∀ S : Finset E, (∀ z : Fin t → E, (∀ j, z j ∈ S) → Function.Injective z →
          ∃ (u : Case) (x : V → E), Function.Surjective (((A u).map (aeval x)).mulVec) ∧
            (∀ i j, ∑ m, aeval x (A u j m) * c (i, m) = 0) ∧ z = fun j ↦ aeval x (obs u j)) →
          S.card ≤ B := by
  classical
  let Free := Fin (Fintype.card Col - Fintype.card Row)
  let Key := Case × (Row ⊕ Free ≃ Col)
  choose ch hch using fun j : Key ↦ exists_kernel_chart (I := I) (A j.1) (obs j.1) j.2
  obtain ⟨g, B, hg, hB⟩ := cover_projection_bound ch (by simpa [Free] using hdim)
  refine ⟨g, B, hg, ?_⟩
  intro E _ _ c hc S hS
  apply hB c hc S
  intro z hz hi
  obtain ⟨u, x, hs, hk, rfl⟩ := hS z hz hi
  obtain ⟨e, he⟩ := exists_pivot ((A u).map (aeval x)) hs
  exact ⟨(u,e), hch (u,e) x c he hk⟩

end TuranLower
