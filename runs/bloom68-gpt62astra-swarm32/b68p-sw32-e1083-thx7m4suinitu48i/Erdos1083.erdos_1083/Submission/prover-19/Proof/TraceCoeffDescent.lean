import FormalConjecturesUtil

/-! .                                                                          
                                                                             
                                                                      -/

namespace Erdos1083.Trace
open MvPolynomial Module Submodule Finset
noncomputable section

variable {K L σ : Type*} [Field K] [Field L] [Algebra K L]

/-- .                                                                  -/
theorem exists_coeff_packets (f : MvPolynomial σ L) :
    ∃ r ≤ f.support.card, ∃ (b : Fin r → L) (g : Fin r → MvPolynomial σ K),
      LinearIndependent K b ∧ (∀ i, (g i).totalDegree ≤ f.totalDegree) ∧
      f = ∑ i, C (b i) * MvPolynomial.map (algebraMap K L) (g i) := by
  classical
  let W := span K (f.coeffs : Set L)
  let : FiniteDimensional K W := FiniteDimensional.span_finset K f.coeffs
  let b := Module.finBasis K W
  let v (i : Fin (finrank K W)) : L := b i
  have hv : LinearIndependent K v := b.linearIndependent.map' W.subtype W.ker_subtype
  let a (m : σ →₀ ℕ) : W := ⟨f.coeff m, by
    by_cases h : f.coeff m = 0
    · rw [h]; exact W.zero_mem
    · exact subset_span (coeff_mem_coeffs m h)⟩
  let g (i : Fin (finrank K W)) : MvPolynomial σ K :=
    ∑ m ∈ f.support, monomial m (b.repr (a m) i)
  have hcard : finrank K W ≤ f.coeffs.card := finrank_span_finset_le_card _
  refine ⟨_, hcard.trans (Finset.card_image_le), v, g, hv, fun i => ?_, ?_⟩
  · exact totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le ..).trans (le_totalDegree hm)
  · have hcoeff (m : σ →₀ ℕ) : ∑ i, v i * algebraMap K L (b.repr (a m) i) = f.coeff m := by
      calc
        _ = ∑ i, (b.repr (a m) i) • (v i) := by
          apply Finset.sum_congr rfl; intro i _; rw [Algebra.smul_def, mul_comm]
        _ = ((∑ i, (b.repr (a m) i) • b i : W) : L) := by
          rw [Submodule.coe_sum]; rfl
        _ = _ := congrArg (fun w : W => (w : L)) (b.sum_repr (a m))
    calc
      f = ∑ m ∈ f.support, monomial m (f.coeff m) := f.as_sum
      _ = ∑ m ∈ f.support, ∑ i, monomial m (v i * algebraMap K L (b.repr (a m) i)) := by
        simp_rw [← map_sum, hcoeff]
      _ = ∑ i, C (v i) * MvPolynomial.map (algebraMap K L) (g i) := by
        rw [Finset.sum_comm]
        simp only [g, map_sum, Finset.mul_sum, map_monomial, C_mul_monomial]

/-- .                                                                      
                                                                             -/
theorem exists_equations_descent (f : MvPolynomial σ L) :
    ∃ r ≤ f.support.card, ∃ g : Fin r → MvPolynomial σ K,
      (∀ i, (g i).totalDegree ≤ f.totalDegree) ∧
      (∀ x : σ → K, eval (algebraMap K L ∘ x) f = 0 ↔ ∀ i, eval x (g i) = 0) ∧
      (∀ z : σ → L, (∀ i, aeval z (g i) = 0) → eval z f = 0) := by
  obtain ⟨r, hr, b, g, hb, hg, he⟩ := exists_coeff_packets (K := K) f
  refine ⟨r, hr, g, hg, fun x => ?_, fun z hz => ?_⟩
  · have h (p : MvPolynomial σ K) :
        eval (algebraMap K L ∘ x) (MvPolynomial.map (algebraMap K L) p) = algebraMap K L (eval x p) := by
      exact (map_eval _ _ _).symm
    rw [he]
    simp only [map_sum, map_mul, eval_C, h]
    constructor
    · intro H
      apply Fintype.linearIndependent_iff.mp hb
      simpa only [Algebra.smul_def, mul_comm] using H
    · intro H
      simp [H]
  · rw [he]
    simp only [map_sum, map_mul, eval_C, eval_map, ← aeval_def, hz, mul_zero, sum_const_zero]

/-- .                                                                                  -/
theorem card_support_le_box [Fintype σ] (f : MvPolynomial σ L) {D : ℕ} (hf : f.totalDegree ≤ D) :
    f.support.card ≤ (D+1)^(Fintype.card σ) := by
  classical
  let F (m : f.support) (i : σ) : Fin (D+1) := ⟨m.val i, Nat.lt_succ_of_le <|
    (monomial_le_degreeOf i m.property).trans ((degreeOf_le_totalDegree f i).trans hf)⟩
  have hF : Function.Injective F := by
    intro m n h
    apply Subtype.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective F hF

/-- .                                                               -/
theorem exists_equations_descent_uniform [Fintype σ] (f : MvPolynomial σ L) {D : ℕ}
    (hf : f.totalDegree ≤ D) :
    ∃ r ≤ (D+1)^(Fintype.card σ), ∃ g : Fin r → MvPolynomial σ K,
      (∀ i, (g i).totalDegree ≤ D) ∧
      (∀ x : σ → K, eval (algebraMap K L ∘ x) f = 0 ↔ ∀ i, eval x (g i) = 0) ∧
      (∀ z : σ → L, (∀ i, aeval z (g i) = 0) → eval z f = 0) := by
  obtain ⟨r,hr,g,hg,hx,hz⟩ := exists_equations_descent (K := K) f
  exact ⟨r,hr.trans (card_support_le_box f hf),g,fun i => (hg i).trans hf,hx,hz⟩

end
end Erdos1083.Trace

#print axioms Erdos1083.Trace.exists_equations_descent_uniform
