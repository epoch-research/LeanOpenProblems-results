import Submission.NearestDet
import Submission.TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-! NearestPlace. -/


namespace Erdos101.NearestDet
open Finset Matrix TauCeti AlgebraicGeometry
open scoped BigOperators Classical WithZero
variable {k F I J : Type*} [Field k] [Field F] [Algebra k F] [Fintype I] [LinearOrder I]

theorem degree_bound (hF : IsFunctionField k F) (P : Finset (Place k F)) (D : ℕ) (word : I → Fin D → J)
    (X : I → J → F) (hh : (wordMatrix word X).det ≠ 0) (DX : I → Divisor k F)
    (hX : ∀ i j, X i j ∈ riemannRochSpace (DX i)) (cost : Place k F → I → I → ℕ)
    (hc : ∀ v ∈ P, ∀ i j, j < i → 0 < cost v i j → ∃ u : F, ∀ t, v.valuation (X i t - u * X j t) ≤
      WithZero.exp ((DX i).coeff v - (cost v i j : ℤ))) :
    (∑ v ∈ P, (v.degree:ℤ) * (∑ i, (prior (cost v) i:ℤ))) ≤ (D:ℤ)*∑ i, Divisor.degree (DX i) := by
  classical
  let dt := Units.mk0 (wordMatrix word X).det hh
  let C : Divisor k F := ∑ v ∈ P, Finsupp.single v (∑ i, (prior (cost v) i:ℤ))
  let Q : Divisor k F := D • (∑ i, DX i) + Divisor.principal hF dt
  have hm : C ≤ Q := by
    intro v
    let c : I → I → ℕ := if v ∈ P then cost v else fun _ _ ↦ 0
    have hc' (i j) (hji : j < i) (hp : 0 < c i j) := by
      by_cases hv : v ∈ P
      · exact hc v hv i j hji (by simpa [c,hv] using hp)
      · simp [c,hv] at hp
    have h := maxprior_bound v.valuation D word X (fun i ↦ (DX i).coeff v) c
      (fun i j ↦ (mem_riemannRochSpace_iff.mp (hX i j)) v) (by
        intro i j hji hp
        by_cases hv : v ∈ P
        · simpa [c,hv] using hc' i j hji hp
        · simp [c,hv] at hp)
    rw [v.valuation_eq_exp_neg_ord hh,WithZero.exp_le_exp,Finset.sum_sub_distrib,←Finset.mul_sum] at h
    change C.coeff v ≤ Q.coeff v
    dsimp only [Q]; rw [WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,Divisor.coeff_principal]
    conv_rhs => rw [WeilDivisor.coeff,Finsupp.finsetSum_apply]
    have heq : C.coeff v = if v∈P then ∑ i,(prior (cost v) i : ℤ) else 0 := by
      simp [C,WeilDivisor.coeff,Finsupp.finsetSum_apply,Finsupp.single_apply]
    rw [heq]
    change (if v∈P then ∑ i,(prior (cost v) i : ℤ) else 0) ≤ (D:ℤ)*(∑ i,(DX i).coeff v) + v.ord (wordMatrix word X).det
    have hsum : ∑ i,(prior c i : ℤ) ≤ (D:ℤ)*(∑ i,(DX i).coeff v) + v.ord (wordMatrix word X).det := by linarith
    split_ifs with hv
    · simpa only [c,if_pos hv] using hsum
    · exact (show 0 ≤ ∑ i,(prior c i : ℤ) by positivity).trans hsum
  have he := Divisor.degree_le_of_le hm
  simpa only [C,Q,map_sum,Divisor.degree_single,Divisor.degree_add,map_nsmul,nsmul_eq_mul,
    Divisor.degree_principal,add_zero,mul_comm (∑ _,_)] using he


lemma close_of_minor (v : Valuation F ℤᵐ⁰) (A B : J → F) (a b c : ℤ)
    (hp : ∃ j, v (B j)=WithZero.exp b)
    (hm : ∀ t j, v (A t*B j - A j*B t) ≤ WithZero.exp (a+b-c)) :
    ∃ u : F, ∀ t, v (A t-u*B t) ≤ WithZero.exp (a-c) := by
  obtain ⟨j,hj⟩ := hp
  have hn : B j ≠ 0 := fun h ↦ by simp [h] at hj; exact WithZero.exp_ne_zero hj.symm
  refine ⟨A j/B j,fun t ↦ ?_⟩
  rw [show A t - A j/B j*B t = (A t*B j - A j*B t)/B j by field_simp, map_div₀,hj]
  apply (div_le_iff₀ WithZero.exp_pos).mpr
  convert hm t j using 1; rw [←WithZero.exp_add]; congr 1; ring

def rectWord (d : ℕ) (j : Fin (d+1) × Fin (d+1)) : Fin (d+d) → Fin 3 :=
  Fin.addCases (fun t ↦ if t.val < j.1.val then 0 else 2) (fun t ↦ if t.val < j.2.val then 1 else 2)

lemma cutoff {a d : ℕ} (h : a ≤ d) (x : F) : ∏ t : Fin d, (if t.val < a then x else 1) = x^a := by
  have hep : (range d).filter (· < a) = range a := by ext t; simp; omega
  rw [Fin.prod_univ_eq_prod_range (fun t ↦ if t < a then x else 1) d,prod_ite,prod_const,hep]; simp

omit [Fintype I] [LinearOrder I] in
lemma rect_eval (d : ℕ) (ex : I → Fin (d+1) × Fin (d+1)) (x y : I → F) (i j : I) :
    wordMatrix (rectWord d ∘ ex) (fun i ↦ ![x i,y i,1]) i j = x i ^ (ex j).1.val * y i ^ (ex j).2.val := by
  rw [wordMatrix]; dsimp only [Matrix.of_apply,Function.comp_apply]
  rw [Fin.prod_univ_add]; simp only [rectWord,Fin.addCases_left,Fin.addCases_right]
  have h (t : Fin d) : ![x i,y i,(1:F)] (if t.val < (ex j).1.val then 0 else 2) =
    (if t.val < (ex j).1.val then x i else 1) := by split_ifs <;> rfl
  have h' (t : Fin d) : ![x i,y i,(1:F)] (if t.val < (ex j).2.val then 1 else 2) =
    (if t.val < (ex j).2.val then y i else 1) := by split_ifs <;> rfl
  simp_rw [h,h']; rw [cutoff (by omega : (ex j).1.val ≤ d),cutoff (by omega : (ex j).2.val ≤ d)]

theorem rectangular (hF : IsFunctionField k F) (P : Finset (Place k F)) (d : ℕ)
    (ex : I → Fin (d+1) × Fin (d+1)) (x y : I → F)
    (hh : (Matrix.of (fun i j ↦ x i^(ex j).1.val * y i^(ex j).2.val)).det ≠ 0)
    (DX : I → Divisor k F) (hX : ∀ i t, (![x i,y i,1] : Fin 3 → F) t ∈ riemannRochSpace (DX i))
    (cost : Place k F → I → I → ℕ)
    (hp : ∀ (v : Place k F) i, ∃ j, v.valuation ((![x i,y i,1] : Fin 3 → F) j) = WithZero.exp ((DX i).coeff v))
    (hm : ∀ (v : Place k F), v ∈ P → ∀ i j, j < i → 0 < cost v i j → ∀ t u,
      let X := fun i ↦ (![x i,y i,1] : Fin 3 → F)
      v.valuation (X i t*X j u - X i u*X j t) ≤ WithZero.exp ((DX i).coeff v + (DX j).coeff v - (cost v i j : ℤ)))
    (H : ℕ) (hH : ∀ i, Divisor.degree (DX i) ≤ H) :
    ∑ v ∈ P, v.degree * (∑ i,prior (cost v) i) ≤ 2*d*Fintype.card I*H := by
  classical
  let X := fun i ↦ ![x i,y i,(1:F)]
  have he : wordMatrix (rectWord d ∘ ex) X = Matrix.of (fun i j ↦ x i^(ex j).1.val * y i^(ex j).2.val) := by
    ext i j; exact rect_eval d ex x y i j
  have hv := degree_bound hF P (d+d) (rectWord d ∘ ex) X (he ▸ hh) DX hX cost (fun v hv i j hj hpos ↦
    close_of_minor v.valuation (X i) (X j) _ _ _ (hp v j) (hm v hv i j hj hpos))
  zify
  push_cast at *
  calc
    _ ≤ _ := hv
    _ ≤ _ := by
      have hh' : ∑ i, Divisor.degree (DX i) ≤ (Fintype.card I:ℤ)*H := by
        simpa using (Finset.sum_le_sum (s := univ) (g := fun _ ↦ (H:ℤ)) (fun i _ ↦ hH i))
      nlinarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ (d:ℤ)+(d:ℤ) by positivity)]

end Erdos101.NearestDet
