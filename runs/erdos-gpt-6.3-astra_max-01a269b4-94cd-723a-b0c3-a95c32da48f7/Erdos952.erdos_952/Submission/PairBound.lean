import Submission.Energy

/-! Correlations of translated tests via the difference distribution. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {i : SP} {b : ℕ} {S : Finset ℕ}

private def pairAvg (S : Finset ℕ) (z : Path) (g : F i → ℝ) (x : F i) : ℝ :=
  𝔼 s ∈ S, g (x - pos z i s)

private theorem sum_corr (g : F i → ℝ) :
    ∑ d, ∑ a, g a * g (a+d) = (∑ a, g a)^2 := by
  rw [sum_comm]
  simp_rw [← mul_sum, shift_sum', ← sum_mul, sq]

/-- Expand the two independent averages and shift by the first sampled position. -/
private theorem pairAvg_sq (S : Finset ℕ) (z : Path) (g : F i → ℝ) :
    ∑ x, pairAvg S z g x ^ 2 =
      ∑ d, law (S ×ˢ S) (fun t ↦ red i (z t.1 - z t.2)) d * ∑ a, g a * g (a+d) := by
  rw [law_sum _ _ (fun d ↦ ∑ a, g a * g (a+d)), expect_product]
  simp only [pairAvg, sq, expect_mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun s _ ↦ expect_congr rfl fun t _ ↦ ?_
  rw [← shift_sum (pos z i s) (fun x ↦ g (x - pos z i s) * g (x - pos z i t))]
  simp only [pos, map_sub, add_sub_assoc, sub_self, add_zero]

/-- Cauchy-Schwarz on pairs `(d,a)`, using that `(a,a+d)` runs through all pairs. -/
private theorem pair_kernel_bound (q g : F i → ℝ) :
    (∑ d, (q d - 1/(i.p:ℝ)) * ∑ a, g a * g (a+d))^2 ≤
      variance q * (∑ a, g a ^ 2)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun t : F i × F i ↦ q t.1 - 1/(i.p:ℝ))
    (fun t ↦ g t.2 * g (t.2+t.1))
  simp only [Fintype.sum_prod_type, mul_pow, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, ← mul_sum] at h
  rw [sum_corr (fun a ↦ g a ^ 2)] at h
  exact h

private theorem pair_center_bound (g : F i → ℝ) (z : Path) (hs : S.Nonempty) :
    (∑ x, (pairAvg S z g x - (∑ a, g a)/(i.p:ℝ))^2)^2 ≤
      dvar S z i * (∑ a, g a ^ 2)^2 := by
  have hm : ∑ x, pairAvg S z g x = ∑ a, g a := by
    unfold pairAvg
    rw [← expect_sum_comm]
    simp_rw [sub_eq_add_neg, shift_sum]
    exact expect_const hs _
  unfold dvar
  refine le_trans (le_of_eq ?_) (pair_kernel_bound _ g)
  congr 1
  calc
    _ = (∑ x, pairAvg S z g x ^ 2) - 1/(i.p:ℝ) * (∑ a, g a)^2 := by
      simp_rw [sub_sq]
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hm,
        sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      have hp : (i.p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.prime.ne_zero
      field_simp
      ring
    _ = _ := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_corr, pairAvg_sq]

/-- The variance of the difference distribution controls correlation. -/
theorem pair_bound (f : Test i b) (g : F i → ℝ) (z : Path) (hs : S.Nonempty) :
    ((𝔼 s ∈ S, mix g f (pos z i s)) - (∑ a, g a) * f.mean)^4 ≤
      ((i.p:ℝ) * (∑ a, g a ^ 2))^2 * (E b)^2 * dvar S z i := by
  have hmix : (𝔼 s ∈ S, mix g f (pos z i s)) = ∑ x, pairAvg S z g x * f x := by
    simp_rw [pairAvg, expect_mul]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun s _ ↦ ?_
    rw [← shift_sum (pos z i s) (fun x ↦ g (x - pos z i s) * f x)]
    simp only [mix, add_sub_cancel_right]
  have hdiff : (𝔼 s ∈ S, mix g f (pos z i s)) - (∑ a, g a) * f.mean =
      ∑ x, (pairAvg S z g x - (∑ a, g a)/(i.p:ℝ)) * f x := by
    simp only [hmix, Test.mean, sub_mul, sum_sub_distrib, ← mul_sum]
    ring
  have hf : (∑ x, f x ^ 2) ≤ (i.p:ℝ) * E b := by
    calc
      _ ≤ ∑ x, f x * E b := sum_le_sum fun x _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_left (f.hi x) (f.lo x)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right f.mass (E_nonneg _)
  rw [hdiff, show 4 = 2 * 2 by decide, pow_mul]
  calc
    _ ≤ ((∑ x, (pairAvg S z g x - (∑ a, g a)/(i.p:ℝ))^2) * ((i.p:ℝ) * E b))^2 := by
      apply pow_le_pow_left₀ (sq_nonneg _)
      exact (sum_mul_sq_le_sq_mul_sq univ
        (fun x ↦ pairAvg S z g x - (∑ a, g a)/(i.p:ℝ)) f).trans
        (mul_le_mul_of_nonneg_left hf (by positivity))
    _ ≤ (dvar S z i * (∑ a, g a ^ 2)^2) * ((i.p:ℝ) * E b)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pair_center_bound g z hs) (sq_nonneg _)
    _ = _ := by ring

private theorem trim_sq (c : ℕ) {g : F i → ℝ} (hg : ∀ a, 0 ≤ g a) (hg' : ∑ a, g a ≤ 1) :
    (i.p:ℝ) * (∑ a, trim c g a ^ 2) ≤ E c := by
  rw [mul_sum]
  refine (sum_le_sum (g := fun a ↦ E c * g a) ?_).trans ?_
  · intro a _
    rw [trim]
    split
    · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]; exact mul_nonneg (E_nonneg _) (hg a)
    · rename_i h
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (hg a)
  · rw [← mul_sum]; exact mul_le_of_le_one_right (E_nonneg _) hg'

private theorem fourth_error {x W ε : ℝ} (h : x^4 ≤ W) (he : 0 < ε) :
    -x ≤ ε + W / ε^3 := by
  rcases le_total (-x) ε with hx | hx
  · have hw : 0 ≤ W := (show 0 ≤ x^4 by positivity).trans h
    exact hx.trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left he.le)
  rw [le_div_iff₀ (by positivity)]
  calc
    -x * ε ^ 3 ≤ -x * (-x) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hx _) (he.le.trans hx)
    _ = x ^ 4 := by ring
    _ ≤ _ := h

/-- A one-sided form which discards any heavy atoms. -/
theorem pair_lower (f : Test i b) (g : F i → ℝ) (hg : ∀ a, 0 ≤ g a) (hg' : ∑ a, g a ≤ 1)
    (z : Path) (hs : S.Nonempty) (c e : ℕ) :
    (∑ a, g a) * f.mean ≤ (𝔼 s ∈ S, mix g f (pos z i s)) + heavy c g + E (-(e:ℤ)) +
      E (2*(b:ℤ)+2*c+3*e) * dvar S z i := by
  have ht := pow_le_pow_left₀ (by positivity) (trim_sq c hg hg') 2
  have h := (pair_bound f (trim c g) z hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (dvar_nn S z i))
  have herr := fourth_error h (E_pos (-(e:ℤ)))
  have heq : E c ^ 2 * E b ^ 2 * dvar S z i / E (-(e:ℤ)) ^ 3 =
      E (2*(b:ℤ)+2*c+3*e) * dvar S z i := by
    rw [mul_div_right_comm, E_pow, E_pow, E_pow, E_mul, E_div]
    congr 2
    push_cast
    ring
  rw [heq] at herr
  have hmix : (𝔼 s ∈ S, mix (trim c g) f (pos z i s)) ≤ (𝔼 s ∈ S, mix g f (pos z i s)) :=
    expect_le_expect fun _ _ ↦ sum_le_sum fun _ _ ↦
      mul_le_mul_of_nonneg_right (trim_le c hg _) (f.lo _)
  have hheavy := mul_le_of_le_one_right (heavy_nn c hg) f.mean_hi
  rw [← trim_sum c g, add_mul]
  linarith only [herr, hmix, hheavy]

end Moat
