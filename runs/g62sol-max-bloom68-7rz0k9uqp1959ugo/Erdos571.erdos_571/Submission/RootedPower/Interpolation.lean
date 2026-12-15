import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Multivariate interpolation in the total-degree space used for incidence charts. -/

namespace Erdos571Rooted

open MvPolynomial

variable {𝕜 σ ι : Type*} [Field 𝕜] [Fintype ι]

/-- Distinct points have separator polynomials of total degree at most one less
than the number of points. -/
theorem exists_separator [DecidableEq ι] (x : ι → σ → 𝕜) (hx : Function.Injective x) (i : ι) :
    ∃ p : MvPolynomial σ 𝕜,
      p.totalDegree ≤ Fintype.card ι - 1 ∧
        ∀ j, p.eval (x j) = if j = i then 1 else 0 := by
  classical
  have hcoord : ∀ j, j ≠ i → ∃ t, x i t ≠ x j t := by
    intro j hji
    by_contra! h
    exact hji (hx (funext h).symm)
  let t (j : ι) (hj : j ≠ i) : σ := Classical.choose (hcoord j hj)
  have ht (j : ι) (hj : j ≠ i) : x i (t j hj) ≠ x j (t j hj) :=
    Classical.choose_spec (hcoord j hj)
  let lin (j : ι) : MvPolynomial σ 𝕜 := if hj : j ≠ i then
    (X (t j hj) - C (x j (t j hj))) * C ((x i (t j hj) - x j (t j hj))⁻¹) else 1
  have hlin (j : ι) : (lin j).totalDegree ≤ 1 := by
    by_cases hj : j ≠ i
    · simp only [lin, dif_pos hj]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, add_zero, sub_eq_add_neg]
      refine (totalDegree_add _ _).trans ?_
      rw [totalDegree_X, ← map_neg C, totalDegree_C]
      simp
    · simp [lin, show j = i by simpa using hj]
  refine ⟨∏ j ∈ Finset.univ.erase i, lin j, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, (lin j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum (fun j _ ↦ hlin j)
      _ = Fintype.card ι - 1 := by simp
  · intro j
    change (eval (x j)) (∏ k ∈ Finset.univ.erase i, lin k) = _
    rw [map_prod]
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro k hk
      have hk' := Finset.ne_of_mem_erase hk
      simp [lin, hk', sub_ne_zero.mpr (ht k hk')]
    · rw [if_neg hji]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      simp [lin, hji]

/-- The linear evaluation map from the degree-≤d coefficient space is onto. -/
theorem surjective_bounded_eval (x : ι → σ → 𝕜) (hx : Function.Injective x)
    (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (fun p : restrictTotalDegree σ 𝕜 d ↦ fun j ↦ p.val.eval (x j)) := by
  classical
  intro y
  choose p hdeg heval using exists_separator x hx
  have hp (i : ι) : p i ∈ restrictTotalDegree σ 𝕜 d :=
    (mem_restrictTotalDegree σ d (p i)).2 ((hdeg i).trans hd)
  refine ⟨⟨∑ i, y i • p i, Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (hp i))⟩, ?_⟩
  funext j
  change eval (x j) (∑ i, y i • p i) = y j
  simp [map_sum, heval, smul_eq_C_mul]

end Erdos571Rooted
