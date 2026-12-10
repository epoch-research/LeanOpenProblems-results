import Submission.PaletteLift
import Submission.PaletteFactor
/-! Exact finite palette theorem for the torus construction. -/
open Complex Polynomial
open scoped BigOperators ComplexConjugate Polynomial
namespace Erdos97Palette

theorem p0_eval_zero (e : ℝ) (v : Fin 4 → ℝ) : (p0 e v).eval 0 = 1 := by
  have h (t : ℝ) : cay t * cay (-t) = 1 := by
    unfold cay; simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [cay_dem_ne t, cay_num_ne t]
  simp only [p0, eval_prod, eval_mul, eval_sub, eval_X, eval_C, zero_sub, neg_mul_neg, h, Finset.prod_const_one]

theorem p0_monic (e : ℝ) (v : Fin 4 → ℝ) : (p0 e v).Monic :=
  monic_prod_of_monic _ _ (fun _ _ ↦ (monic_X_sub_C _).mul (monic_X_sub_C _))

theorem p0_degree (e : ℝ) (v : Fin 4 → ℝ) : (p0 e v).natDegree = 8 := by
  rw [p0, natDegree_prod_of_monic _ _ (fun _ _ ↦ (monic_X_sub_C _).mul (monic_X_sub_C _))]
  simp [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)]

theorem bump_degree (a : Fin 3 → ℂ) : (bump a).natDegree ≤ 7 := by
  have h (i : Fin 3) : (1 - C (conj (a i)) * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans; apply max_le
    · simp
    · exact (natDegree_C_mul_le ..).trans (le_of_eq natDegree_X)
  have q (i : Fin 3) : ((X-C (a i)) * (1 - C (conj (a i)) * X)).natDegree ≤ 2 := by
    apply (natDegree_mul_le ..).trans
    simpa using Nat.add_le_add_left (h i) 1
  unfold bump
  apply (natDegree_mul_le ..).trans
  simp only [natDegree_X]
  apply Nat.add_le_add_left (m := 6) _ 1
  apply (natDegree_prod_le ..).trans
  calc _ ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum fun i _ ↦ q i
       _ = 6 := by simp

theorem pl_monic_degree (e δ : ℝ) (v : Fin 4 → ℝ) (a : Fin 3 → ℂ) :
    (pl e δ v a).Monic ∧ (pl e δ v a).natDegree = 8 := by
  have d : (C (↑(δ*e^8) : ℂ) * bump a).natDegree < (p0 e v).natDegree := by
    rw [p0_degree]; exact lt_of_le_of_lt ((natDegree_C_mul_le ..).trans (bump_degree a)) (by decide)
  exact ⟨(p0_monic _ _).add_of_left (degree_lt_degree d),
    (natDegree_add_eq_left_of_natDegree_lt d).trans (p0_degree _ _)⟩

theorem pl_poles (e δ : ℝ) (v : Fin 4 → ℝ) (a : Fin 3 → ℂ) (r : Fin 3)
    (h : (p0 e v).eval (a r) = 1) : (pl e δ v a).eval (a r) = (pl e δ v a).eval 0 := by
  have hb : (bump a).eval (a r) = 0 := by
    rw [bump, eval_mul, eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ r)]; · simp
    simp
  have hb0 : (bump a).eval 0 = 0 := by simp [bump]
  simp only [pl, eval_add, eval_mul, hb, hb0, h, p0_eval_zero, mul_zero]

end Erdos97Palette
namespace Torus97
open Erdos97Palette

/-- Each prescribed strip contains an 8-entry palette whose three monodromies are trivial. -/
theorem exact_palette (a : Fin 3 → ℂ) (ha : ∀ r, ‖a r - poleApprox r‖ ≤ 1/10^245)
    (hroot : ∀ r, (p0 eps vs).eval (a r) = 1) :
    ∃ x : Fin 4 → Fin 8 → ℝ,
      (∀ l j, |x l j - x8 l j| ≤ 1/10^195) ∧
      (∀ l j, ‖cay (eps*x l j/2)‖ = 1) ∧
      (∀ (l : Fin 4) (r : Fin 3), ∏ j : Fin 8, (1 - a r / cay (eps*x l j/2)) = 1) := by
  obtain ⟨x,hx,hy⟩ := pal_roots a ha
  refine ⟨x,hy,(fun _ _ ↦ cay_norm _),?_⟩
  intro l r
  let P := pl eps (delta l) vs a
  have hd : P.Monic ∧ P.natDegree = 8 := pl_monic_degree ..
  apply ErdPoly.prod_one_sub_div _ (ErdPoly.factor hd.1 hd.2 _ (pal_inj (hy l)) ?_) (fun _ ↦ cay_ne _) (pl_poles _ _ _ _ _ (hroot r))
  intro j; rw [show P = _ from rfl, pl_eval_cay, hx l j]; simp

end Torus97
