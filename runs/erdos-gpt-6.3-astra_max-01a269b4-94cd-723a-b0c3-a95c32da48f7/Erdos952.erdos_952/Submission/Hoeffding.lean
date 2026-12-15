import Submission.Finite

/-! Concentration of uniform samples drawn with replacement. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators

/-- A centered summand has exponential moment at most `exp (t^2)`. The samples
factor via `expect_pow`; subtract the threshold in the exponent for Markov's bound. -/
private theorem sample_exp_bound {α : Type} {A : Finset α} (ha : A.Nonempty)
    (X : α → ℝ) (hX : ∀ a ∈ A, |X a| ≤ 1) (h0 : (𝔼 a ∈ A, X a) = 0)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (𝔼 p ∈ Fintype.piFinset (fun _ : Fin n ↦ A),
      Real.exp (t * (∑ i, X (p i)) - n * (2 * t ^ 2))) ≤ Real.exp (-(n:ℝ) * t ^ 2) := by
  have hsingle : (𝔼 a ∈ A, Real.exp (t * X a)) ≤ Real.exp (t ^ 2) := by
    calc
      _ ≤ 𝔼 a ∈ A, (t * X a + (t ^ 2 + 1)) := by
        refine expect_le_expect fun a h ↦ ?_
        have hx : |t * X a| ≤ t := by
          rw [abs_mul, abs_of_nonneg ht]
          exact mul_le_of_le_one_right ht (hX a h)
        have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx.trans ht'))).2
        linarith only [he, sq_le_sq.mpr (hx.trans (le_abs_self t))]
      _ = t ^ 2 + 1 := by
        rw [expect_add_distrib, ← mul_expect, h0, expect_const ha, mul_zero, zero_add]
      _ ≤ _ := Real.add_one_le_exp _
  calc
    _ = (𝔼 a ∈ A, Real.exp (t * X a)) ^ n / Real.exp (n * (2 * t ^ 2)) := by
      rw [expect_pow, expect_div]
      exact expect_congr rfl fun p _ ↦ by rw [mul_sum, Real.exp_sub, Real.exp_sum]
    _ ≤ Real.exp (t ^ 2) ^ n / Real.exp (n * (2 * t ^ 2)) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (expect_nonneg fun _ _ ↦ (Real.exp_pos _).le) hsingle n)
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring

private theorem sample_exp_small (n m u : ℕ) (hm : 1 ≤ m) (hu : 1 ≤ u)
    (hn : 1000*m*u^2 ≤ n) :
    Real.exp (-(n:ℝ) * (1 / (2 * (u:ℝ))) ^ 2) ≤ E (-(m:ℤ) - 1) := by
  rw [le_E_iff_log _ (Real.exp_pos _), Real.log_exp]
  push_cast
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu' : 0 < (u:ℝ) := by positivity
  have hn' : 1000 * (m:ℝ) * u ^ 2 ≤ n := by exact_mod_cast hn
  calc
    _ ≤ -(m:ℝ) - 1 := by
      field_simp
      linarith only [hn', mul_le_mul_of_nonneg_right hm' (sq_nonneg (u:ℝ)), sq_nonneg (u:ℝ)]
    _ ≤ _ := le_mul_of_le_one_right (by linarith) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

/-- Using samples from A. -/
theorem sample_concentration {α : Type} [DecidableEq α] (A : Finset α) (ha : A.Nonempty)
    (f : α → ℝ) (hf : ∀ a ∈ A, 0 ≤ f a ∧ f a ≤ 1)
    (n m u : ℕ) (hm : 1 ≤ m) (hu : 1 ≤ u) (hn : 1000*m*u^2 ≤ n) :
    let T := Fintype.piFinset (fun _ : Fin n ↦ A)
    (((T.filter (fun p ↦ (1:ℝ)/u < |(𝔼 i, f (p i)) - (𝔼 a ∈ A, f a)|)).card):ℝ) ≤
      E (-(m:ℤ)) * T.card := by
  intro T
  let μ := 𝔼 a ∈ A, f a
  let X (a : α) := f a - μ
  have h0 : (𝔼 a ∈ A, X a) = 0 := by
    dsimp only [X]
    rw [expect_sub_distrib, expect_const ha]
    exact sub_self _
  have hX (a : α) (h : a ∈ A) : |X a| ≤ 1 := by
    have hlo : 0 ≤ μ := expect_nonneg fun b hb ↦ (hf b hb).1
    have hhi : μ ≤ 1 := expect_le ha fun b hb ↦ (hf b hb).2
    rw [abs_le]
    dsimp only [X]
    constructor <;> linarith [(hf a h).1, (hf a h).2]
  have hsum (p : Fin n → α) : (∑ i, X (p i)) = (n:ℝ) * ((𝔼 i, f (p i)) - μ) := by
    simp only [X, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    congr 1
    simpa using (Fintype.card_mul_expect fun i ↦ f (p i)).symm
  let t := 1 / (2 * (u:ℝ))
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := div_le_one_of_le₀ (by linarith [show (1:ℝ) ≤ u by exact_mod_cast hu])
    (by positivity)
  let W (x : ℝ) := Real.exp (t * x - n * (2 * t ^ 2))
  have hlarge {d : ℝ} (hd : (1:ℝ) / u < d) : 1 ≤ W ((n:ℝ) * d) := by
    have hs : (1:ℝ) / u = 2 * t := by unfold t; ring
    rw [hs] at hd
    apply Real.one_le_exp_iff.mpr
    linarith only [mul_le_mul_of_nonneg_left hd.le (show 0 ≤ t * n by positivity)]
  have hT : T.Nonempty := Fintype.piFinset_nonempty.mpr fun _ ↦ ha
  rw [← sum_boole, mul_comm, ← avg_le_sum hT]
  calc
    _ ≤ 𝔼 p ∈ T, (W (∑ i, X (p i)) + W (∑ i, -X (p i))) := by
      refine expect_le_expect fun p _ ↦ ?_
      rw [sum_neg_distrib, hsum, ← mul_neg]
      split
      · rename_i h
        rcases lt_abs.mp h with h | h
        · exact le_add_of_le_of_nonneg (hlarge h) (Real.exp_pos _).le
        · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (hlarge h)
      · exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ _ := by
      rw [expect_add_distrib]
      have hs := sample_exp_small n m u hm hu hn
      have hp := (sample_exp_bound ha X hX h0 n ht ht').trans hs
      have hneg := (sample_exp_bound ha (fun a ↦ -X a)
        (fun a h ↦ by rw [abs_neg]; exact hX a h)
        (by rw [expect_neg_distrib, h0, neg_zero]) n ht ht').trans hs
      simpa only [sub_add_cancel] using E_sum_le hp hneg

end Moat
