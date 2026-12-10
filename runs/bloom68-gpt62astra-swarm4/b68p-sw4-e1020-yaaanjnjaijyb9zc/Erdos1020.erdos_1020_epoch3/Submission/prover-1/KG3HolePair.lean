import Submission.KG3HoleMoments

/-! # The two-row marginal as a Kneser mass

A disjoint ordered pair containing `i` contains it in just one row. The two
contributions to its mass are equal by row exchange.
-/
namespace K3Flags.Hole
open Finset
noncomputable section
variable {n r : ℕ}

private def term (x : Slice n r → ℝ) (A B : Slice n r) : ℝ :=
  if Disjoint A.val B.val then x A * x B else 0

private lemma term_comm (x : Slice n r → ℝ) (A B : Slice n r) : term x B A = term x A B := by
  by_cases hd : Disjoint A.val B.val
  · simp [term, hd, hd.symm, mul_comm]
  · simp [term, hd, show ¬Disjoint B.val A.val from fun h ↦ hd h.symm]

private lemma term_row (h : r ≤ n-r) (x : Slice n r → ℝ) (A : Slice n r) :
    ∑ B, term x A B = ((n-r).choose r : ℝ) * massPair x A := by
  have hD : ((n-r).choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  calc
    _ = x A * ∑ B, (if Disjoint A.val B.val then x B else 0) := by simp [term, mul_sum, mul_ite]
    _ = _ := by unfold massPair K; field_simp

lemma pairs_univ (h : r ≤ n-r) (x : Slice n r → ℝ) :
    pairs univ (fun A B ↦ x A * x B) = ((n-r).choose r : ℝ) * total (massPair x) := by
  simp only [pairs, subset_univ, true_and]
  change (∑ A, ∑ B, term x A B) = _
  simp only [term_row h, total, mul_sum]

lemma pairs_off (h : r ≤ n-r) (x : Slice n r → ℝ) (i : Fin n) :
    pairs {i}ᶜ (fun A B ↦ x A * x B) = ((n-r).choose r : ℝ) *
      (total (massPair x) - 2 * moment (massPair x) i) := by
  have he (A B : Slice n r) :
      (if A.val ⊆ {i}ᶜ ∧ B.val ⊆ {i}ᶜ ∧ Disjoint A.val B.val then x A * x B else 0) =
        term x A B - term x A B * inc i A - term x A B * inc i B := by
    by_cases hd : Disjoint A.val B.val
    · by_cases hA : i ∈ A.val <;> by_cases hB : i ∈ B.val
      · exact (disjoint_left.mp hd hA hB).elim
      all_goals simp [term, hd, inc, hA, hB]
    · simp [term, hd]
  have hfirst : (∑ A, ∑ B, term x A B * inc i A) = ((n-r).choose r : ℝ) * moment (massPair x) i := by
    simp only [← sum_mul, term_row h, moment, mul_sum, mul_assoc]
  have hsecond : (∑ A, ∑ B, term x A B * inc i B) = ((n-r).choose r : ℝ) * moment (massPair x) i := by
    rw [sum_comm]
    refine Eq.trans ?_ hfirst
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
    rw [term_comm x A B]
  simp only [pairs, he, sum_sub_distrib, hfirst, hsecond, term_row h, total, ← mul_sum]
  ring

end
end K3Flags.Hole
