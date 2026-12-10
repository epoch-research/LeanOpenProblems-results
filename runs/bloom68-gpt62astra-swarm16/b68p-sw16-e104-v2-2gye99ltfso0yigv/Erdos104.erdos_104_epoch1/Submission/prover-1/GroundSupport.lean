import Mathlib

/-!
# Descent of polynomial supports through extensions and split coordinates

No finite-degree or conjugation hypothesis is needed. Coefficient projection to one basis
coordinate gives a nonzero ground-field polynomial of degree no larger than the original.
-/

namespace Erdos104.GroundSupport
open Finset MvPolynomial
variable {k K σ τ : Type*} [Field k] [Field K]

/-- For coordinates in a subfield, a nonzero polynomial over the larger field has its
zero locus contained in one nonzero polynomial of no larger degree over the subfield. -/
theorem restrict_scalars (φ : k →+* K) (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ f : MvPolynomial σ k, f ≠ 0 ∧ f.totalDegree ≤ p.totalDegree ∧
      ∀ x : σ → k, eval (φ ∘ x) p = 0 → eval x f = 0 := by
  classical
  let := φ.toAlgebra
  let b := Module.Free.chooseBasis k K
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero hp
  obtain ⟨j,hj⟩ : ∃ j, b.repr (p.coeff m) j ≠ 0 := by
    by_contra! h
    apply hm
    exact b.ext_elem_iff.mpr (fun i => by simp [h])
  let l := b.coord j
  let f : MvPolynomial σ k := ∑ d ∈ p.support, monomial d (l (coeff d p))
  refine ⟨f, ne_zero_iff.mpr ⟨m,?_⟩, totalDegree_finsetSum_le (fun d hd =>
    (totalDegree_monomial_le d _).trans (le_totalDegree hd)),?_⟩
  · simpa [f,coeff_sum,coeff_monomial,(mem_support_iff.mpr hm)] using (show l (coeff m p) ≠ 0 from hj)
  · intro x hx
    change (eval x) (∑ d ∈ p.support, monomial d (l (coeff d p))) = 0
    simp only [map_sum,eval_monomial,Finsupp.prod]
    rw [eval_eq] at hx
    have hh := congrArg l hx
    simp only [map_sum, map_zero] at hh
    refine (sum_congr rfl (fun d _ => ?_)).trans hh
    have hφ (a : k) (b' : K) : l (b' * φ a) = l b' * a := by
      rw [mul_comm b' _, ← show a • b' = φ a * b' from rfl, map_smul, smul_eq_mul, mul_comm]
    rw [← hφ, map_prod]
    simp

/-- Total degree does not increase under a family of affine-linear substitutions. -/
theorem totalDegree_aeval_linear (t : σ → MvPolynomial τ k) (ht : ∀ i, (t i).totalDegree ≤ 1)
    (p : MvPolynomial σ k) : (aeval t p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [aeval_monomial]
  apply (totalDegree_mul ..).trans
  simp only [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd ..).trans <| le_trans (sum_le_sum (fun i _ =>
    (totalDegree_pow ..).trans <| show d i * (t i).totalDegree ≤ d i from by grw [ht]; simp)) (le_totalDegree hd)

noncomputable def plusMinus (u : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![X 0 + C u * X 1, X 0 - C u * X 1]
noncomputable def unSplit (u : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C (2⁻¹:K)*(X 0 + X 1), C ((2*u)⁻¹)*(X 0-X 1)]

lemma plusMinus_degree (u : K) (j : Fin 2) : (plusMinus u j).totalDegree ≤ 1 := by
  have h : (C u * (X (1 : Fin 2) : MvPolynomial (Fin 2) K)).totalDegree ≤ 1 := by
    simpa using totalDegree_mul (C u) (X (1 : Fin 2))
  fin_cases j
  · exact (totalDegree_add ..).trans (max_le (totalDegree_X _).le h)
  · exact (totalDegree_sub ..).trans (max_le (totalDegree_X _).le h)

lemma aeval_plusMinus_leftInverse (u : K) (hu : u ≠ 0) (h2 : (2:K) ≠ 0) :
    (aeval (unSplit u)).comp (aeval (plusMinus u)) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  have h2' : C (2:K) * C (2⁻¹:K) = (1 : MvPolynomial (Fin 2) K) := by rw [←map_mul]; simp [h2]
  have h : C u * C ((2*u)⁻¹) = (C (2⁻¹:K) : MvPolynomial (Fin 2) K) := by
    rw [←map_mul]; congr 1; field_simp
  have two : (2 : MvPolynomial (Fin 2) K) * C (2⁻¹:K) = 1 := h2'
  apply MvPolynomial.algHom_ext
  intro j; simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]; fin_cases j
  · change aeval (unSplit u) (X 0 + C u * X 1) = X 0
    simp only [map_add,map_mul,aeval_X,aeval_C]
    change C (2⁻¹:K)*(X 0+X 1) + C u*(C ((2*u)⁻¹)*(X 0-X 1)) = X 0
    rw [← mul_assoc (C u),h]; linear_combination (X 0)*two
  · change aeval (unSplit u) (X 0 - C u * X 1) = X 1
    simp only [map_sub,map_mul,aeval_X,aeval_C]
    change C (2⁻¹:K)*(X 0+X 1) - C u*(C ((2*u)⁻¹)*(X 0-X 1)) = X 1
    rw [← mul_assoc (C u),h]; linear_combination (X 1)*two

/-- Descent after passing to split coordinates `(x+u*y,x-u*y)`; the split factor need
not belong to the ground field. -/
theorem restrict_split (φ : k →+* K) (u : K) (hu : u ≠ 0) (h2 : (2:K) ≠ 0)
    (p : MvPolynomial (Fin 2) K) (hp : p ≠ 0) :
    ∃ f : MvPolynomial (Fin 2) k, f ≠ 0 ∧ f.totalDegree ≤ p.totalDegree ∧
      ∀ x y : k, eval ![φ x + u*φ y, φ x - u*φ y] p = 0 → eval ![x,y] f = 0 := by
  let q := aeval (plusMinus u) p
  have hq : q ≠ 0 := by
    intro h
    have hc := AlgHom.congr_fun (aeval_plusMinus_leftInverse u hu h2) p
    change aeval (unSplit u) q = p at hc
    exact hp (by simpa [h] using hc.symm)
  obtain ⟨f,hf,hd,hf'⟩ := restrict_scalars φ q hq
  refine ⟨f,hf,hd.trans (totalDegree_aeval_linear _ (plusMinus_degree u) _),fun x y h => hf' _ ?_⟩
  change (aeval (φ ∘ ![x,y])) (aeval (plusMinus u) p) = 0
  rw [comp_aeval_apply]
  have hh : (fun i => aeval (φ ∘ ![x,y]) (plusMinus u i)) = ![φ x+u*φ y,φ x-u*φ y] := by
    funext j; fin_cases j <;> simp [plusMinus]
  rwa [hh]

end Erdos104.GroundSupport
