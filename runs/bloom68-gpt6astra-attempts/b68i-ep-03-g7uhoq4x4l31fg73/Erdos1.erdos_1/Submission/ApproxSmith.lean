import Submission.Core

/-!
Private infrastructure for the approximation bridge: square Smith coordinates
and a unimodular completion of an affine perturbation of a balanced matrix.
-/

open Matrix Module
open scoped BigOperators

namespace DSSCounterexample.Approx

lemma augment_mul {d : ℕ} (S M : Matrix (Fin d) (Fin d) ℤ) :
    augment (S * M) = S * augment M := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [augment, Fin.cons_zero, Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  · simp [augment, Matrix.mul_apply]

lemma augment_balanced {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (i : Fin d) :
    ∑ j, augment M i j = 0 := by
  simp [augment, Fin.sum_univ_succ]

lemma basis_det_isUnit {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℤ V]
    (b c : Basis (Fin d) ℤ V) : IsUnit (b.toMatrix c).det := by
  let := b.invertibleToMatrix c
  exact Matrix.isUnit_det_of_invertible (b.toMatrix c)

/-- The square Smith decomposition, extracted from the PID theorem on submodules.
Only unimodularity and diagonality are used, not divisibility of the diagonal.
-/
lemma smith_square {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0) :
    ∃ (S P : Matrix (Fin d) (Fin d) ℤ) (s : Fin d → ℤ),
      IsUnit S.det ∧ IsUnit P.det ∧ S * M = Matrix.diagonal s * P := by
  classical
  have hi : Function.Injective M.vecMulLinear :=
    Matrix.vecMul_injective_iff.mpr
      ((Matrix.nonsingular_iff_det_ne_zero.mpr hdet).linearIndependent_row)
  let e := LinearEquiv.ofInjective M.vecMulLinear hi
  let b₀ : Basis (Fin d) ℤ M.vecMulLinear.range := (Pi.basisFun ℤ (Fin d)).map e
  have hr : Module.finrank ℤ M.vecMulLinear.range = Module.finrank ℤ (Fin d → ℤ) := by
    rw [Module.finrank_eq_card_basis b₀, Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin d))]
  obtain ⟨b, s, c, hc⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    (Pi.basisFun ℤ (Fin d)) hr
  let S := (b₀.toMatrix c).transpose
  let P : Matrix (Fin d) (Fin d) ℤ := fun i => b i
  have hP : P = ((Pi.basisFun ℤ (Fin d)).toMatrix b).transpose := by
    ext i j
    rfl
  refine ⟨S, P, s, ?_, ?_, ?_⟩
  · simpa [S] using basis_det_isUnit b₀ c
  · rw [hP, Matrix.det_transpose]
    exact basis_det_isUnit _ _
  · ext i j
    have h := congrArg (fun x : M.vecMulLinear.range => (x : Fin d → ℤ) j) (b₀.sum_repr (c i))
    have hb₀ (k : Fin d) : (b₀ k : Fin d → ℤ) = M k := by
      simp [b₀, e, Pi.basisFun_apply, Matrix.row_def]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hb₀] at h
    rw [hc] at h
    rw [Matrix.diagonal_mul]
    simpa [Matrix.mul_apply, S, P, Basis.toMatrix_apply] using h

lemma noSmallRow_mul {d : ℕ} (M S : Matrix (Fin d) (Fin d) ℤ)
    (hS : IsUnit S.det) (h : NoSmallRow (augment M)) : NoSmallRow (augment (S * M)) := by
  intro v hv
  rw [augment_mul, ← Matrix.vecMul_vecMul] at hv
  have hz := h (Matrix.vecMul v S) hv
  exact Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det S).mpr hS)
    (by simpa using hz)

lemma abs_det_mul {d : ℕ} (S M : Matrix (Fin d) (Fin d) ℤ) (hS : IsUnit S.det) :
    |(S * M).det| = |M.det| := by
  rw [Matrix.det_mul, abs_mul]
  rcases Int.isUnit_iff.mp hS with h | h <;> simp [h]

/-- A balanced row basis has an affine perturbation that admits an integral
unimodular completion for every integer parameter. -/
lemma primitive_perturbation {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (hdet : M.det ≠ 0) :
    ∃ (S : Matrix (Fin d) (Fin d) ℤ) (F : Matrix (Fin d) (Fin (d+1)) ℤ)
      (r : Fin (d+1) → ℤ), IsUnit S.det ∧
      ∀ t : ℤ, IsUnit (Matrix.det (Fin.cons r (t • augment (S * M) + F))) := by
  classical
  obtain ⟨S, P, s, hS, hP, hSM⟩ := smith_square M hdet
  let H : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
    Fin.snoc (fun i => augment P i) (Pi.single (M := fun _ : Fin (d+1) => ℤ) 0 1)
  have hHcast (i : Fin d) : H i.castSucc = augment P i := by simp [H]
  have hHlast : H (Fin.last d) = Pi.single (M := fun _ : Fin (d+1) => ℤ) 0 1 := by simp [H]
  have hH : IsUnit H.det := by
    rw [Matrix.det_eq_sum_row_mul_submatrix_succAbove_succAbove_det H (Fin.last d) 0 ?_]
    · have hsub : H.submatrix (Fin.last d).succAbove (Fin.succAbove 0) = P := by
        ext i j
        simp only [Fin.succAbove_last, Fin.succAbove_zero, Matrix.submatrix_apply]
        rw [hHcast]
        rfl
      rw [hsub, hHlast]
      simpa using (isUnit_neg_one : IsUnit (-1 : ℤ)).pow d |>.mul hP
    · intro i hi
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      rw [hHcast]
      exact augment_balanced P i
  let F : Matrix (Fin d) (Fin (d+1)) ℤ := fun i => H i.succ
  refine ⟨S, F, H 0, hS, fun t => ?_⟩
  let L : Matrix (Fin (d+1)) (Fin (d+1)) ℤ :=
    Fin.cons (Pi.single (M := fun _ : Fin (d+1) => ℤ) 0 1)
      (fun i => (t * s i) • Pi.single (M := fun _ : Fin (d+1) => ℤ) i.castSucc 1 + Pi.single (M := fun _ : Fin (d+1) => ℤ) i.succ 1)
  have hLtri : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hij
      change Pi.single (M := fun _ : Fin (d+1) => ℤ) 0 (1 : ℤ) j = 0
      exact Pi.single_eq_of_ne (ne_of_gt hij) _
    · intro hij
      have h₁ : j ≠ i.castSucc := by
        intro h
        subst j
        have := i.isLt
        have := Fin.lt_def.mp hij
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        omega
      have h₂ : j ≠ i.succ := ne_of_gt hij
      change (t * s i) * Pi.single (M := fun _ : Fin (d+1) => ℤ) i.castSucc (1 : ℤ) j + Pi.single (M := fun _ : Fin (d+1) => ℤ) i.succ 1 j = 0
      rw [Pi.single_eq_of_ne h₁, Pi.single_eq_of_ne h₂]
      ring
  have hLdiag (i : Fin (d+1)) : L i i = 1 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · change Pi.single (M := fun _ : Fin (d+1) => ℤ) 0 (1 : ℤ) 0 = 1
      simp
    · have hn : i.succ ≠ i.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        omega
      change (t * s i) * Pi.single (M := fun _ : Fin (d+1) => ℤ) i.castSucc (1 : ℤ) i.succ + Pi.single (M := fun _ : Fin (d+1) => ℤ) i.succ 1 i.succ = 1
      rw [Pi.single_eq_of_ne hn]
      simp
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hLtri]
    simp [hLdiag]
  have hprod : Fin.cons (H 0) (t • augment (S * M) + F) = L * H := by
    apply funext
    intro i
    apply funext
    intro j
    refine Fin.cases ?_ (fun i => ?_) i
    · change H 0 j = ∑ k, Pi.single (M := fun _ : Fin (d+1) => ℤ) 0 (1 : ℤ) k * H k j
      simp [Pi.single_apply]
    · change t * augment (S * M) i j + H i.succ j =
        ∑ k, ((t * s i) * Pi.single (M := fun _ : Fin (d+1) => ℤ) i.castSucc (1 : ℤ) k + Pi.single (M := fun _ : Fin (d+1) => ℤ) i.succ 1 k) * H k j
      rw [hSM]
      have haug : augment (Matrix.diagonal s * P) i j = s i * augment P i j := by
        rw [augment_mul]
        exact Matrix.diagonal_mul _ _ _ _
      rw [haug]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, hHcast]
  rw [hprod, Matrix.det_mul, hLdet, one_mul]
  exact hH

end DSSCounterexample.Approx
