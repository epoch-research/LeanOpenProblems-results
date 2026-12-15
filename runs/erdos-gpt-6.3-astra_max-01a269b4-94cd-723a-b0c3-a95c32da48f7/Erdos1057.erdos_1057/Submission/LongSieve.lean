import Submission.Moment

/-! A large sieve for distinct primitive characters on a long interval. -/

namespace Erdos1057

open Finset DirichletCharacter
open scoped ComplexConjugate

/-- The diagonal contributes at most `T.card` times the squared coefficient norm.
The off-diagonal terms cost at most `B` times the squared sum of coefficient norms. -/
private lemma longSieve_gram {ι : Type} (S : Finset ι) (T : Finset ℕ) (a : ι → ℕ → ℂ)
    (ha : ∀ i ∈ S, ∀ n, ‖a i n‖ ≤ 1) (B : ℕ) (hsize : S.card * B ≤ T.card)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖∑ n ∈ T, a i n * conj (a j n)‖ ≤ (B : ℝ))
    (z : ι → ℂ) :
    ∑ n ∈ T, ‖∑ i ∈ S, z i * a i n‖ ^ 2 ≤ 2 * (T.card : ℝ) * ∑ i ∈ S, ‖z i‖ ^ 2 := by
  classical
  have hbound (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      (∑ n ∈ T, z i * a i n * conj (z j * a j n)).re ≤
        (if i = j then (T.card : ℝ) * ‖z i‖ ^ 2 else 0) + B * (‖z i‖ * ‖z j‖) := by
    have he : (∑ n ∈ T, z i * a i n * conj (z j * a j n)) =
        z i * conj (z j) * ∑ n ∈ T, a i n * conj (a j n) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [map_mul]
      ring
    refine (Complex.re_le_norm _).trans ?_
    rw [he, norm_mul, norm_mul, Complex.norm_conj, mul_comm]
    by_cases h : i = j
    · rw [if_pos h, h, ← sq]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc
        _ ≤ ∑ _n ∈ T, (1 : ℝ) := norm_sum_le_of_le _ fun n _ ↦ by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_one₀ (ha j hj n) (norm_nonneg _) (ha j hj n)
        _ = (T.card : ℝ) := by simp
    · rw [if_neg h, zero_add]
      exact mul_le_mul_of_nonneg_right (hoff i hi j hj h) (by positivity)
  have hsq (x : ℂ) : ‖x‖ ^ 2 = (x * conj x).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (∑ n ∈ T, z i * a i n * conj (z j * a j n)).re := by
      simp_rw [hsq, map_sum, sum_mul_sum, Complex.re_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
        ((if i = j then (T.card : ℝ) * ‖z i‖ ^ 2 else 0) + B * (‖z i‖ * ‖z j‖)) :=
      sum_le_sum fun i hi ↦ sum_le_sum (hbound i hi)
    _ = (T.card : ℝ) * (∑ i ∈ S, ‖z i‖ ^ 2) + B * (∑ i ∈ S, ‖z i‖) ^ 2 := by
      rw [mul_sum, sq (∑ i ∈ S, ‖z i‖), sum_mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [sum_add_distrib, sum_ite_eq, if_pos hi, mul_sum]
    _ ≤ _ := by
      rw [two_mul, add_mul]
      refine add_le_add le_rfl ?_
      refine (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (Nat.cast_nonneg B)).trans ?_
      rw [← mul_assoc, mul_comm (B : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)

/-- Duality by pairing the character sums with their own conjugates. -/
private lemma longSieve_duality {ι : Type} (S : Finset ι) (T : Finset ℕ) (a : ι → ℕ → ℂ)
    (h : ∀ z : ι → ℂ, ∑ n ∈ T, ‖∑ i ∈ S, z i * a i n‖ ^ 2 ≤
      2 * (T.card : ℝ) * ∑ i ∈ S, ‖z i‖ ^ 2) (w : ℕ → ℂ) :
    ∑ i ∈ S, ‖∑ n ∈ T, w n * a i n‖ ^ 2 ≤ 2 * (T.card : ℝ) * ∑ n ∈ T, ‖w n‖ ^ 2 := by
  let b (i : ι) := ∑ n ∈ T, w n * a i n
  let F (n : ℕ) := ∑ i ∈ S, conj (b i) * a i n
  have hF : ∑ n ∈ T, ‖F n‖ ^ 2 ≤ 2 * (T.card : ℝ) * ∑ i ∈ S, ‖b i‖ ^ 2 := by
    simpa only [F, Complex.norm_conj] using h (fun i ↦ conj (b i))
  have he : (∑ i ∈ S, ‖b i‖ ^ 2) = (∑ n ∈ T, w n * F n).re := by
    simp_rw [F, mul_sum]
    rw [sum_comm, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_left_comm _ (conj (b i))]
    rw [← mul_sum, mul_comm (conj (b i))]
    change ‖b i‖ ^ 2 = (b i * conj (b i)).re
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change ∑ i ∈ S, ‖b i‖ ^ 2 ≤ _
  by_cases hp : 0 < ∑ i ∈ S, ‖b i‖ ^ 2
  · apply (mul_le_mul_iff_left₀ hp).mp
    calc
      _ = (∑ i ∈ S, ‖b i‖ ^ 2) ^ 2 := (sq _).symm
      _ ≤ (∑ n ∈ T, ‖w n‖ * ‖F n‖) ^ 2 := by
        refine pow_le_pow_left₀ hp.le ?_ 2
        rw [he]
        exact (Complex.re_le_norm _).trans (norm_sum_le_of_le _ fun n _ ↦ (norm_mul _ _).le)
      _ ≤ (∑ n ∈ T, ‖w n‖ ^ 2) * (∑ n ∈ T, ‖F n‖ ^ 2) := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ n ∈ T, ‖w n‖ ^ 2) * (2 * (T.card : ℝ) * ∑ i ∈ S, ‖b i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
      _ = _ := by ring
  · exact (not_lt.mp hp).trans (by positivity)

/-- At equal levels the quotient of distinct characters is nonprincipal. -/
private lemma longSieve_same_level {m k : ℕ} (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ k) (hm : 0 < m) (h : m = k) (hne : (h ▸ χ) ≠ ψ) (A : ℕ) :
    ‖∑ n ∈ Ico 1 (A + 1), χ n * conj (ψ n)‖ ≤ (m : ℝ) := by
  subst k
  have : NeZero m := ⟨hm.ne'⟩
  have hφ : χ * ψ⁻¹ ≠ 1 := fun he ↦ hne (mul_inv_eq_one.mp he)
  simpa only [MulChar.mul_apply, ← MulChar.star_apply', Complex.star_def] using
    moment_char_bound _ hφ A

/-- A long-interval large sieve for distinct primitive Dirichlet characters of levels
at most `D`. The length hypothesis absorbs all off-diagonal correlations. -/
theorem long_sieve {ι : Type} (S : Finset ι) (l : ι → ℕ)
    (χ : ∀ i, DirichletCharacter ℂ (l i)) (D A : ℕ) (hsize : S.card * D ^ 2 ≤ A)
    (hl : ∀ i ∈ S, 0 < l i ∧ l i ≤ D ∧ (χ i).conductor = l i)
    (hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ h : l i = l j, (h ▸ χ i) ≠ χ j)
    (w : ℕ → ℂ) :
    ∑ i ∈ S, ‖∑ n ∈ Ico 1 (A + 1), w n * χ i n‖ ^ 2 ≤
      2 * (A : ℝ) * ∑ n ∈ Ico 1 (A + 1), ‖w n‖ ^ 2 := by
  have hcard : (Ico 1 (A + 1)).card = A := by rw [Nat.card_Ico, Nat.add_sub_cancel]
  refine (longSieve_duality S (Ico 1 (A + 1)) (fun i n ↦ χ i n) ?_ w).trans_eq ?_
  · refine longSieve_gram S _ _ (fun i _ n ↦ (χ i).norm_le_one n) (D ^ 2)
      (by rwa [hcard]) ?_
    intro i hi j hj hij
    obtain ⟨hi₀, hiD, hiχ⟩ := hl i hi
    obtain ⟨hj₀, hjD, hjχ⟩ := hl j hj
    have : NeZero (l i * l j) := ⟨(Nat.mul_pos hi₀ hj₀).ne'⟩
    refine le_trans ?_ (Nat.cast_le.mpr (show l i * l j ≤ D ^ 2 by
      rw [sq]; exact Nat.mul_le_mul hiD hjD))
    by_cases he : l i = l j
    · exact (longSieve_same_level _ _ hi₀ he (hdist i hi j hj hij he) A).trans
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hj₀))
    · exact moment_corr_bound _ _ (by rwa [hiχ, hjχ]) A
  · rw [hcard]

end Erdos1057
