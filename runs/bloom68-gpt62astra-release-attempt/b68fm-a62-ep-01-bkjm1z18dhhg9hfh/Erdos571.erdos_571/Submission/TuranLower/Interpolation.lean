import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FieldSimp

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Total-degree bounded interpolation at an arbitrary injective list of
multivariate points, including over a finite field. -/

namespace TuranLower
open MvPolynomial Finset

/-- Evaluation at `m` distinct points is onto, already in degree `m-1`. -/
theorem interpolate {k σ : Type*} [Field k] {m : ℕ} {w : Fin m → σ → k}
    (hw : Function.Injective w) (y : Fin m → k) :
    ∃ p : MvPolynomial σ k, p.totalDegree ≤ m - 1 ∧ ∀ i, eval (w i) p = y i := by
  classical
  have sep (i j : Fin m) (hij : j ≠ i) : ∃ k', w i k' ≠ w j k' := by
    by_contra! h
    exact hij (hw (funext h)).symm
  let fac (i j : Fin m) : MvPolynomial σ k := if h : j ≠ i then
    let k' := (sep i j h).choose
    C ((w i k' - w j k')⁻¹) * (X k' - C (w j k')) else 1
  have fac_self (i j : Fin m) (hij : j ≠ i) : eval (w i) (fac i j) = 1 := by
    simp [fac, hij, sub_ne_zero.mpr (sep i j hij).choose_spec]
  have fac_other (i j : Fin m) (hij : j ≠ i) : eval (w j) (fac i j) = 0 := by
    simp [fac, hij]
  have fac_deg (i j : Fin m) (hij : j ≠ i) : (fac i j).totalDegree ≤ 1 := by
    simp only [fac, dif_pos hij]
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add, sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (by simp)
  let basis (i : Fin m) := ∏ j ∈ univ.erase i, fac i j
  have basis_deg (i : Fin m) : (basis i).totalDegree ≤ m - 1 := calc
    _ ≤ ∑ j ∈ univ.erase i, (fac i j).totalDegree := totalDegree_finsetProd ..
    _ ≤ ∑ _j ∈ (univ.erase i), 1 := sum_le_sum fun j hj ↦ fac_deg i j (ne_of_mem_erase hj)
    _ = _ := by simp
  have basis_eval (i j : Fin m) : eval (w j) (basis i) = if i = j then 1 else 0 := by
    simp only [basis, map_prod]
    split_ifs with hij
    · subst j
      exact prod_eq_one fun l hl ↦ fac_self i l (ne_of_mem_erase hl)
    · exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hij, mem_univ _⟩) (fac_other i j (Ne.symm hij))
  refine ⟨∑ i, C (y i) * basis i, totalDegree_finsetSum_le fun i _ ↦ ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans (by simpa using basis_deg i)
  · intro j
    simp [map_sum, basis_eval]

end TuranLower
