import Submission.ProdSieveMass

/-!
# An orthogonal square for the upper product sieve

At each prime use the two functions `1 - g q` and `g q - x`, where `x` is a
zero-one hit variable. The second function has formal mean zero, so products
indexed by distinct subsets of primes are orthogonal. On a clean input the
product indexed by `S` has value `prob P g S`; its formal squared norm is
this same value times the full Euler product. This scaling avoids division by
any local factor, including in the case `g 2 = 1`.

We sum the products for small `S` and square. To get multilinear coefficients,
reduce the product of two local functions to its affine interpolant at 0 and 1
(i.e., use `x² = x`) *before* multiplying over the primes.
-/

set_option autoImplicit false
noncomputable section
namespace E970.ProdSieve
open Finset

private def localVal (g : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) (x : ℝ) : ℝ :=
  if q ∈ S then g q - x else 1 - g q

private def constTerm (g : ℕ → ℝ) (S T : Finset ℕ) (q : ℕ) : ℝ :=
  localVal g S q 0 * localVal g T q 0

private def slope (g : ℕ → ℝ) (S T : Finset ℕ) (q : ℕ) : ℝ :=
  localVal g S q 1 * localVal g T q 1 - constTerm g S T q

private def pairCoeff (P : Finset ℕ) (g : ℕ → ℝ) (S T U : Finset ℕ) : ℝ :=
  (∏ q ∈ U, slope g S T q) * ∏ q ∈ P \ U, constTerm g S T q

/-- Coefficient of the monomial indexed by `U` in the unnormalized square. -/
def squareCoeff (P : Finset ℕ) (D : ℕ) (g : ℕ → ℝ) (U : Finset ℕ) : ℝ :=
  ∑ S ∈ small P D, ∑ T ∈ small P D, pairCoeff P g S T U

private lemma prod_zero_input (P : Finset ℕ) (g : ℕ → ℝ) (S : Finset ℕ) (hs : S ⊆ P) :
    ∏ q ∈ P, localVal g S q 0 = prob P g S := by
  simp only [localVal, sub_zero, prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hs,
    filter_notMem_eq_sdiff, prob]

/-- Expansion of the multilinear polynomial, valid for arbitrary arguments. -/
private lemma evaluate (P : Finset ℕ) (D : ℕ) (g x : ℕ → ℝ) :
    (∑ U ∈ P.powerset, squareCoeff P D g U * ∏ q ∈ U, x q) =
      ∑ S ∈ small P D, ∑ T ∈ small P D,
        ∏ q ∈ P, (slope g S T q * x q + constTerm g S T q) := by
  simp only [squareCoeff, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [prod_add]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [pairCoeff, prod_mul_distrib, mul_right_comm]

/-- At actual hit indicators the multilinear reduction is an exact square. -/
private lemma at_hits (P : Finset ℕ) (D : ℕ) (g : ℕ → ℝ) (A : Finset ℕ) :
    (∑ U ∈ P.powerset, squareCoeff P D g U * (if U ⊆ A then 1 else 0)) =
      (∑ S ∈ small P D, ∏ q ∈ P, localVal g S q (if q ∈ A then 1 else 0)) ^ 2 := by
  have ind (U : Finset ℕ) : (if U ⊆ A then (1 : ℝ) else 0) =
      ∏ q ∈ U, if q ∈ A then 1 else 0 := by
    rw [prod_boole]
    by_cases h : U ⊆ A
    · rw [if_pos h, if_pos (fun _ hq ↦ h hq)]
    · rw [if_neg h, if_neg (fun he ↦ h (fun _ hq ↦ he _ hq))]
  simp_rw [ind]
  rw [evaluate, sq, sum_mul_sum]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun q _ ↦ ?_
  split <;> simp [slope, constTerm]

lemma square_majorant (P : Finset ℕ) (D : ℕ) (g : ℕ → ℝ) (A : Finset ℕ) :
    (if Disjoint A P then retained P D g ^ 2 else 0) ≤
      ∑ U ∈ P.powerset, squareCoeff P D g U * (if U ⊆ A then 1 else 0) := by
  rw [at_hits]
  split
  · rename_i h
    have he : (∑ S ∈ small P D, ∏ q ∈ P, localVal g S q (if q ∈ A then 1 else 0)) =
        retained P D g := by
      refine sum_congr rfl fun S hS ↦ ?_
      rw [← prod_zero_input P g S (mem_small.mp hS).1]
      exact prod_congr rfl fun q hq ↦ by rw [if_neg (disjoint_left.mp h.symm hq)]
    rw [he]
  · exact sq_nonneg _

/-- The formal mean of a cross term is zero, thanks to a prime in the
symmetric difference. On the diagonal we get the desired Euler product. -/
private lemma pair_mean {P S T : Finset ℕ} (g : ℕ → ℝ) (hs : S ⊆ P) (ht : T ⊆ P) :
    ∏ q ∈ P, (slope g S T q * g q + constTerm g S T q) =
      if S = T then prob P g S * ∏ q ∈ P, (1 - g q) else 0 := by
  by_cases he : S = T
  · subst T
    rw [if_pos rfl, ← prod_zero_input P g S hs, ← prod_mul_distrib]
    refine prod_congr rfl fun q _ ↦ ?_
    by_cases h : q ∈ S <;> simp [slope, constTerm, localVal, h]
    ring
  · rw [if_neg he]
    obtain ⟨q, hq⟩ := not_forall.mp (mt Finset.ext he)
    by_cases h : q ∈ S
    · have h' : q ∉ T := by tauto
      refine prod_eq_zero (hs h) ?_
      simp [slope, constTerm, localVal, h, h']
      ring
    · have h' : q ∈ T := by tauto
      refine prod_eq_zero (ht h') ?_
      simp [slope, constTerm, localVal, h, h']
      ring

lemma square_mean (P : Finset ℕ) (D : ℕ) (g : ℕ → ℝ) :
    (∑ U ∈ P.powerset, squareCoeff P D g U * ∏ q ∈ U, g q) =
      retained P D g * ∏ q ∈ P, (1 - g q) := by
  rw [evaluate, retained, sum_mul]
  refine sum_congr rfl fun S hs ↦ ?_
  rw [sum_eq_single_of_mem S hs]
  · rw [pair_mean g (mem_small.mp hs).1 (mem_small.mp hs).1, if_pos rfl]
  · intro T ht hne
    rw [pair_mean g (mem_small.mp hs).1 (mem_small.mp ht).1, if_neg (Ne.symm hne)]

/-! ## Support and size before normalization -/

variable {P U : Finset ℕ} {D : ℕ} {g : ℕ → ℝ}

/-- A contributing monomial comes from some `S,T` with `U ⊆ S ∪ T`. -/
lemma square_support (hP : ∀ q ∈ P, Nat.Prime q) (hc : squareCoeff P D g U ≠ 0) :
    (∏ q ∈ U, q) ≤ D ^ 2 := by
  obtain ⟨S, hS, hn⟩ := exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨T, hT, hn⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hs, hs'⟩ := mem_small.mp hS
  obtain ⟨ht, ht'⟩ := mem_small.mp hT
  have hsub : U ⊆ S ∪ T := by
    intro q hq
    by_contra h
    obtain ⟨hnS, hnT⟩ := not_or.mp (mt mem_union.mpr h)
    have hz : slope g S T q = 0 := by simp [slope, constTerm, localVal, hnS, hnT]
    exact hn (by rw [pairCoeff, prod_eq_zero hq hz, zero_mul])
  have hd : (∏ q ∈ U, q) ∣ (∏ q ∈ S, q) * ∏ q ∈ T, q := by
    rw [← prod_union_inter]
    exact dvd_mul_of_dvd_left (prod_dvd_prod_of_subset _ _ _ hsub) _
  rw [sq]
  exact (Nat.le_of_dvd (Nat.mul_pos (prod_pos fun q hq ↦ (hP q (hs hq)).pos)
    (prod_pos fun q hq ↦ (hP q (ht hq)).pos)) hd).trans (Nat.mul_le_mul hs' ht')

private lemma slope_bound (S T : Finset ℕ) (q : ℕ) (h : 0 ≤ g q ∧ g q ≤ 1) :
    |slope g S T q| ≤ 1 := by
  rw [abs_le]
  by_cases hs : q ∈ S <;> by_cases ht : q ∈ T <;>
    simp only [slope, constTerm, localVal, hs, ht, ↓reduceIte, sub_zero] <;>
    constructor <;> linarith

private lemma const_bound (S T : Finset ℕ) (q : ℕ) (h : 0 ≤ g q ∧ g q ≤ 1) :
    |constTerm g S T q| ≤ 1 := by
  have hb (V : Finset ℕ) : |localVal g V q 0| ≤ 1 := by
    rw [abs_le, localVal]
    split <;> constructor <;> linarith
  rw [constTerm, abs_mul]
  exact mul_le_one₀ (hb S) (abs_nonneg _) (hb T)

lemma square_bound (hU : U ⊆ P) (hg : ∀ q ∈ P, 0 ≤ g q ∧ g q ≤ 1) (D : ℕ) :
    |squareCoeff P D g U| ≤ ((small P D).card : ℝ) ^ 2 := by
  unfold squareCoeff
  calc
    _ ≤ ∑ S ∈ small P D, |∑ T ∈ small P D, pairCoeff P g S T U| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ small P D, ∑ _T ∈ small P D, (1 : ℝ) := by
      refine sum_le_sum fun S _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun T _ ↦ ?_
      rw [pairCoeff, abs_mul, abs_prod, abs_prod]
      exact mul_le_one₀
        (prod_le_one (fun _ _ ↦ abs_nonneg _) (fun q hq ↦ slope_bound S T q (hg q (hU hq))))
        (prod_nonneg fun _ _ ↦ abs_nonneg _)
        (prod_le_one (fun _ _ ↦ abs_nonneg _)
          (fun q hq ↦ const_bound S T q (hg q (mem_sdiff.mp hq).1)))
    _ = _ := by simp [sq]

end E970.ProdSieve
