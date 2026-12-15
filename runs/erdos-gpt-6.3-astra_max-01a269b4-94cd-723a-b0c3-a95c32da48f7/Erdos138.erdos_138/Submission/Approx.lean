import Submission.Torus

/-!
# Uniform polynomial approximations along lines on the torus

All derivatives of sine and cosine have absolute value at most one. Along a line
with coordinate speeds at most one, each phase (including a difference of two
coordinates) has speed at most two. Thus `2 ^ r` bounds both the coefficients and
the order-`r` remainder constant for each trigonometric term.
-/

namespace E138
open Finset Real

namespace Approx
open scoped ContDiff

/-- A polynomial of degree less than `r` with a common bound on its coefficients
and its remainder constant. -/
def HasApprox (r : ℕ) (C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a : Fin r → ℝ, (∀ i, |a i| ≤ C) ∧
    ∀ t : ℝ, |f t - ∑ i, a i * t ^ i.val| ≤ C * |t| ^ r

variable {f : ℝ → ℝ} {r : ℕ}

lemma term_bound (hd : ∀ n x, |iteratedDeriv n f x| ≤ 1) (n : ℕ) (x h : ℝ) :
    |iteratedDeriv n f x * h ^ n / n.factorial| ≤ |h| ^ n := by
  have hfac : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.factorial)]
  exact (div_le_self (by positivity) hfac).trans (mul_le_of_le_one_left (by positivity) (hd n x))

lemma remainder_bound (hf : ContDiff ℝ ∞ f) (hd : ∀ n x, |iteratedDeriv n f x| ≤ 1)
    (n : ℕ) (x y : ℝ) :
    |f y - taylorWithinEval f n Set.univ x y| ≤ |y - x| ^ (n + 1) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hxy
    (contDiff_infty.mp hf (n + 1)).contDiffOn
  have hw (k : ℕ) : iteratedDerivWithin k f (Set.uIcc x y) x = iteratedDeriv k f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
      (contDiff_infty.mp hf k).contDiffAt Set.left_mem_uIcc
  simp only [taylor_within_apply, hw, iteratedDerivWithin_univ] at hz ⊢
  rw [hz]
  exact term_bound hd _ _ _

lemma affine (hr : 0 < r) (hf : ContDiff ℝ ∞ f) (hd : ∀ n x, |iteratedDeriv n f x| ≤ 1)
    (x v : ℝ) (hv : |v| ≤ 2) : HasApprox r (2 ^ r) (fun t => f (x + t * v)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  refine ⟨fun i => iteratedDeriv i.val f x * v ^ i.val / i.val.factorial, ?_, ?_⟩
  · intro i
    exact (term_bound hd _ _ _).trans <| (pow_le_pow_left₀ (abs_nonneg _) hv _).trans
      (pow_le_pow_right₀ (by norm_num) i.isLt.le)
  intro t
  calc
    _ = |f (x + t * v) - taylorWithinEval f n Set.univ x (x + t * v)| := by
      rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
      congr 2
      refine sum_congr rfl fun i _ => ?_
      rw [iteratedDerivWithin_univ, smul_eq_mul, add_sub_cancel_left, mul_pow]
      ring
    _ ≤ |x + t * v - x| ^ (n + 1) := remainder_bound hf hd n x _
    _ ≤ _ := by
      rw [add_sub_cancel_left, abs_mul, mul_comm |t|, mul_pow]
      gcongr

variable {C C' : ℝ}

lemma HasApprox.mono (hf : HasApprox r C f) (h : C ≤ C') : HasApprox r C' f := by
  obtain ⟨a, ha, he⟩ := hf
  exact ⟨a, fun k => (ha k).trans h, fun t =>
    (he t).trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

lemma HasApprox.zero (hC : 0 ≤ C) : HasApprox r C (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => by simpa using hC, fun t => ?_⟩
  simpa using mul_nonneg hC (pow_nonneg (abs_nonneg t) r)

lemma HasApprox.const_mul (c : ℝ) (hf : HasApprox r C f) :
    HasApprox r (|c| * C) (fun t => c * f t) := by
  obtain ⟨a, ha, he⟩ := hf
  refine ⟨fun k => c * a k, ?_, ?_⟩
  · intro k
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha k) (abs_nonneg c)
  intro t
  simp only [mul_assoc, ← mul_sum, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (he t) (abs_nonneg c)

lemma HasApprox.sum {ι : Type*} [Fintype ι] {g : ι → ℝ → ℝ} {B : ι → ℝ}
    (hg : ∀ i, HasApprox r (B i) (g i)) :
    HasApprox r (∑ i, B i) (fun t => ∑ i, g i t) := by
  unfold HasApprox at hg
  choose a ha he using hg
  refine ⟨fun k => ∑ i, a i k, ?_, ?_⟩
  · intro k
    exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => ha i k
  intro t
  simp only [sum_mul]
  rw [sum_comm, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => he i t

end Approx

open Approx
open scoped ContDiff

/-- Uniform polynomial approximation of the three coordinates along a line. -/
theorem torusMap_approx {D : ℕ} (d : Fin D → ℝ) (r : ℕ) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x v : Fin D → ℝ), (∀ i, |v i| ≤ 1) →
      ∃ a : Fin 3 → Fin r → ℝ, (∀ j i, |a j i| ≤ C) ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ j,
        |torusMap d (fun i => x i + t * v i) j - ∑ i, a j i * t ^ i.val| ≤ C * |t|^r := by
  let B := ∑ i, ∑ j, |d i * d j ^ 2| * (2 : ℝ) ^ r
  let A := ∑ i, |d i ^ 2| * (2 : ℝ) ^ r
  let C := max 1 (max B A)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x v hv
  have hheight : HasApprox r B (fun t => height d (fun i => x i + t * v i)) := by
    unfold B height
    apply HasApprox.sum
    intro i
    apply HasApprox.sum
    intro j
    apply HasApprox.const_mul
    by_cases hij : i < j
    · simp only [if_pos hij, add_sub_add_comm, ← mul_sub]
      apply affine hr contDiff_cos abs_iteratedDeriv_cos_le_one
      exact (abs_sub _ _).trans ((add_le_add (hv i) (hv j)).trans_eq one_add_one_eq_two)
    · simp only [if_neg hij]
      exact HasApprox.zero (by positivity)
  have hplane {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ n x, |iteratedDeriv n f x| ≤ 1) :
      HasApprox r A (fun t => ∑ i, d i ^ 2 * f (x i + t * v i)) := by
    exact HasApprox.sum fun i => (affine hr hf hd (x i) (v i)
      ((hv i).trans (by norm_num))).const_mul (d i ^ 2)
  have h (j : Fin 3) : HasApprox r C (fun t => torusMap d (fun i => x i + t * v i) j) := by
    have hB : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hA : A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    fin_cases j
    · exact hheight.mono hB
    · exact (hplane contDiff_cos abs_iteratedDeriv_cos_le_one).mono hA
    · exact (hplane contDiff_sin abs_iteratedDeriv_sin_le_one).mono hA
  unfold HasApprox at h
  choose a ha he using h
  exact ⟨a, ha, fun t _ j => he j t⟩

end E138
