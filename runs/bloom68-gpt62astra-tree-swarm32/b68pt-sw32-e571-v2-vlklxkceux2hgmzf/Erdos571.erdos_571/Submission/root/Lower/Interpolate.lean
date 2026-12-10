import Mathlib

/-! Finite sets of distinct points impose independent linear conditions on
polynomials of sufficiently large degree in each coordinate. -/

namespace Erdos571.Lower

noncomputable section
open scoped Classical BigOperators
open Finset

/-- A monomial with bounded individual exponents evaluated at `x`. -/
def atom {K I : Type*} [Field K] [Fintype I] {D : ℕ}
    (x : I → K) (u : I → Fin (D + 1)) : K :=
  ∏ i, x i ^ (u i : ℕ)

/-- A Kronecker-delta evaluation vector represented by bounded monomials. -/
theorem exists_monomial_delta {K I E : Type*} [Field K] [Fintype I] [Fintype E]
    {D : ℕ} (hm : Fintype.card E ≤ D + 1) (v : E → I → K) (hv : Function.Injective v)
    (e₀ : E) : ∃ c : (I → Fin (D + 1)) → K,
      ∀ e, (∑ u, atom (v e) u * c u) = if e = e₀ then 1 else 0 := by
  classical
  let s (i : I) : Finset K := univ.image fun e ↦ v e i
  have hmem (e : E) (i : I) : v e i ∈ s i := mem_image.mpr ⟨e, mem_univ _, rfl⟩
  have hcard (i : I) : (s i).card ≤ Fintype.card E := card_image_le
  let p (i : I) : Polynomial K := Lagrange.basis (s i) id (v e₀ i)
  have hd (i : I) : (p i).natDegree < D + 1 := by
    rw [show (p i).natDegree = (s i).card - 1 from
      Lagrange.natDegree_basis Function.injective_id.injOn (hmem _ _)]
    have := hcard i
    omega
  refine ⟨fun u ↦ ∏ i, (p i).coeff (u i), fun e ↦ ?_⟩
  calc
    _ = ∑ u : I → Fin (D + 1), ∏ i, (v e i ^ (u i : ℕ) * (p i).coeff (u i)) := by
      simp only [atom, prod_mul_distrib]
    _ = ∏ i, ∑ j : Fin (D + 1), v e i ^ (j : ℕ) * (p i).coeff j :=
      (Fintype.prod_sum (fun i (j : Fin (D + 1)) ↦ v e i ^ (j : ℕ) * (p i).coeff j)).symm
    _ = ∏ i, (p i).eval (v e i) := by
      apply prod_congr rfl
      intro i _
      rw [Polynomial.eval_eq_sum_range' (hd i), ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = _ := by
      split_ifs with h
      · subst e
        exact prod_eq_one fun i _ ↦ Lagrange.eval_basis_self Function.injective_id.injOn (hmem _ _)
      · obtain ⟨i, hi⟩ : ∃ i, v e₀ i ≠ v e i := by
          by_contra! heq
          exact h ((hv (funext heq)).symm)
        exact prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne (v := id) hi (hmem e i))

/-- Evaluation of the rectangular array of polynomial coefficients at a list of
at most `D+1` distinct points is surjective. -/
theorem surj_monomial_evals {K I E : Type*} [Field K] [Fintype I] [Fintype E]
    {D : ℕ} (hm : Fintype.card E ≤ D + 1) (v : E → I → K) (hv : Function.Injective v) :
    Function.Surjective (fun (c : (I → Fin (D + 1)) → K) (e : E) ↦
      ∑ u, atom (v e) u * c u) := by
  classical
  choose c hc using exists_monomial_delta hm v hv
  intro y
  refine ⟨fun u ↦ ∑ f, c f u * y f, funext fun e ↦ ?_⟩
  calc
    _ = ∑ u : I → Fin (D + 1), ∑ f, (atom (v e) u * c f u) * y f := by
      simp only [mul_sum, mul_assoc]
    _ = ∑ f, (∑ u, atom (v e) u * c f u) * y f := by rw [sum_comm]; simp_rw [sum_mul]
    _ = y e := by simp [hc]

/-- The same interpolation, simultaneously and independently in any number of
coefficient blocks. -/
theorem surj_monomial_evals_blocks {K I E A : Type*} [Field K] [Fintype I] [Fintype E]
    {D : ℕ} (hm : Fintype.card E ≤ D + 1) (v : E → I → K) (hv : Function.Injective v) :
    Function.Surjective (fun (c : A → (I → Fin (D + 1)) → K) (a : A) (e : E) ↦
      ∑ u, atom (v e) u * c a u) := by
  classical
  intro y
  choose c hc using fun a ↦ surj_monomial_evals hm v hv (y a)
  exact ⟨c, funext hc⟩

end
end Erdos571.Lower
