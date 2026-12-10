import Submission.KeyProb
/-! # Chernoff upper tail for the weight of an activated matching -/
namespace Erdos66.ProductBernoulli
open Finset Real
variable {V ι : Type*} [DecidableEq V]
noncomputable def matchings (E : Finset ι) (S : ι → Finset V) : Finset (Finset ι) := by
  classical exact E.powerset.filter (fun F ↦ (F : Set ι).PairwiseDisjoint S)
lemma mem_matchings {S : ι → Finset V} {E F : Finset ι} :
    F ∈ matchings E S ↔ F ⊆ E ∧ (F : Set ι).PairwiseDisjoint S := by
  classical simp [matchings]
def matchingEvent (E : Finset ι) (S : ι → Finset V) (w : ι → ℝ) (t : ℝ) : Set (Finset V) :=
  {A | ∃ F ⊆ E, (∀ i ∈ F, S i ⊆ A) ∧ (F : Set ι).PairwiseDisjoint S ∧ t ≤ ∑ i ∈ F, w i}
noncomputable def matchingPolynomial (E : Finset ι) (S : ι → Finset V)
    (z : ι → ℝ) (A : Finset V) : ℝ :=
  ∑ F ∈ matchings E S, (∏ i ∈ F, z i) * hit (F.biUnion S) A
lemma matchingPolynomial_nonneg {E : Finset ι} {S : ι → Finset V} {z : ι → ℝ}
    (hz : ∀ i ∈ E, 0 ≤ z i) (A : Finset V) : 0 ≤ matchingPolynomial E S z A := by
  apply Finset.sum_nonneg
  intro F hF
  exact mul_nonneg (Finset.prod_nonneg (fun i hi ↦ hz i ((mem_matchings.mp hF).1 hi))) (hit_nonneg _ _)
lemma expect_matchingPolynomial_le {U : Finset V} {E : Finset ι} {p : V → ℝ} (hp : Legal p)
    (S : ι → Finset V) (hS : ∀ i ∈ E, S i ⊆ U) (z : ι → ℝ) (hz : ∀ i ∈ E, 0 ≤ z i) :
    Expect U p (matchingPolynomial E S z) ≤ exp (∑ i ∈ E, z i * coeff p (S i)) := by
  classical
  let part (F : Finset ι) := ∏ i ∈ F, z i * coeff p (S i)
  have h1 : Expect U p (matchingPolynomial E S z) = ∑ F ∈ matchings E S, part F := by
    unfold matchingPolynomial
    rw [expect_sum]
    apply Finset.sum_congr rfl
    intro F hF
    obtain ⟨hFE,hFD⟩ := mem_matchings.mp hF
    have hs : F.biUnion S ⊆ U := Finset.biUnion_subset.mpr fun i hi ↦ hS i (hFE hi)
    rw [expect_const_mul, expect_hit hs]
    simp only [part, coeff, Finset.prod_biUnion hFD, Finset.prod_mul_distrib]
  rw [h1]
  have h2 : ∑ F ∈ matchings E S, part F ≤ ∑ F ∈ E.powerset, part F := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro F hF; exact mem_powerset.mpr (mem_matchings.mp hF).1
    · intro F hF _
      exact Finset.prod_nonneg (fun i hi ↦ mul_nonneg (hz i (mem_powerset.mp hF hi)) (coeff_nonneg (fun v ↦ (hp v).1) _))
  refine h2.trans ?_
  rw [show (∑ F ∈ E.powerset, part F) = ∏ i ∈ E, (1 + z i * coeff p (S i)) from (Finset.prod_one_add _).symm]
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i hi; exact add_nonneg zero_le_one (mul_nonneg (hz i hi) (coeff_nonneg (fun v ↦ (hp v).1) _))
  · intro i hi; simpa [add_comm] using Real.add_one_le_exp (z i * coeff p (S i))
theorem matching_chernoff {U : Finset V} {E : Finset ι} {p : V → ℝ} (hp : Legal p)
    (S : ι → Finset V) (hS : ∀ i ∈ E, S i ⊆ U) (w : ι → ℝ) (hw : ∀ i ∈ E, 0 ≤ w i)
    (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    prob U p (matchingEvent E S w t) ≤
      exp ((∑ i ∈ E, (exp (a * w i) - 1) * coeff p (S i)) - a*t) := by
  classical
  let z i := exp (a*w i) - 1
  have hz (i : ι) (hi : i ∈ E) : 0 ≤ z i := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha (hw i hi)))
  apply prob_le_exp_sub_of_exp_bound hp (fun A _ ↦ matchingPolynomial_nonneg (S := S) hz A)
  · intro A hA h
    rcases h with ⟨F,hF,hSFA,hFD,hwt⟩
    calc exp (a*t) ≤ exp (a*∑ i ∈ F, w i) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwt ha)
      _ = ∑ B ∈ F.powerset, (∏ i ∈ B, z i) * hit (B.biUnion S) A := by
        rw [Finset.mul_sum, Real.exp_sum]
        have hprod : ∏ i ∈ F, exp (a * w i) = ∏ i ∈ F, (1+z i) := by
          apply Finset.prod_congr rfl
          intro i _; dsimp [z]; ring
        rw [hprod, Finset.prod_one_add]
        apply Finset.sum_congr rfl
        intro B hB
        have hbA : B.biUnion S ⊆ A := biUnion_subset.mpr (fun i hi ↦ hSFA i (mem_powerset.mp hB hi))
        rw [hit_eq_one hbA, mul_one]
      _ ≤ matchingPolynomial E S z A := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro B hB; have hh := mem_powerset.mp hB
          exact mem_matchings.mpr ⟨hh.trans hF, Set.Pairwise.mono hh hFD⟩
        · intro B hB _
          exact mul_nonneg (prod_nonneg fun i hi ↦ hz i ((mem_matchings.mp hB).1 hi)) (hit_nonneg _ _)
  · exact expect_matchingPolynomial_le hp S hS z hz
theorem matching_units_upper {U : Finset V} {E : Finset ι} {p : V → ℝ} (hp : Legal p)
    (S : ι → Finset V) (hS : ∀ i ∈ E, S i ⊆ U) {M s : ℝ} (hM : 0 < M)
    (hmean : (∑ i ∈ E, coeff p (S i)) ≤ M) (hs : 0 ≤ s) (hs' : s ≤ 2*M) :
    prob U p (matchingEvent E S (fun _ ↦ 1) (M+s)) ≤ exp (-(s^2)/(4*M)) := by
  let a := s/(2*M)
  have ha : 0 ≤ a := div_nonneg hs (by positivity)
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < 2*M)).mpr hs'
  have hab : exp a - 1 - a ≤ a^2 := by
    have := norm_exp_sub_one_sub_id_le (show ‖a‖ ≤ 1 by rwa [norm_of_nonneg ha])
    rw [norm_of_nonneg ha, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine (matching_chernoff hp S hS _ (fun i _ ↦ zero_le_one) _ ha).trans (exp_le_exp.mpr ?_)
  simp only [mul_one, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr (one_le_exp ha))
  have hu := mul_le_mul_of_nonneg_right hab hM.le
  calc (exp a-1) * (∑ i ∈ E, coeff p (S i)) - a*(M+s) ≤ a^2*M-a*s := by linarith
    _ = -(s^2)/(4*M) := by dsimp [a]; field_simp; ring

theorem matching_rare_upper {U : Finset V} {E : Finset ι} {p : V → ℝ} (hp : Legal p)
    (S : ι → Finset V) (hS : ∀ i ∈ E, S i ⊆ U) (w : ι → ℝ) {W : ℝ}
    (hw : ∀ i ∈ E, 0 ≤ w i ∧ w i ≤ W) {a t : ℝ} (ha : 0 ≤ a)
    (hmean : exp (a*W) * (∑ i ∈ E, w i * coeff p (S i)) ≤ t/2) :
    prob U p (matchingEvent E S w t) ≤ exp (-(a*t)/2) := by
  refine (matching_chernoff hp S hS w (fun i hi ↦ (hw i hi).1) t ha).trans (exp_le_exp.mpr ?_)
  have h : ∑ i ∈ E, (exp (a*w i)-1)*coeff p (S i) ≤ a*(exp (a*W) * (∑ i ∈ E, w i*coeff p (S i))) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hlog := add_one_le_exp (-(a*w i))
    have hmul := mul_le_mul_of_nonneg_right hlog (exp_pos (a*w i)).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hmul
    have h1 : exp (a*w i) - 1 ≤ (a*w i)*exp (a*w i) := by linarith
    have h2 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw i hi).2 ha))
      (mul_nonneg ha (hw i hi).1)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (coeff_nonneg (fun v ↦ (hp v).1) (S i))
    linarith
  linarith [mul_le_mul_of_nonneg_left hmean ha]
end Erdos66.ProductBernoulli
