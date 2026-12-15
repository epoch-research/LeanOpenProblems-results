import Submission.Base
import Submission.RLargeDef
import Submission.Col

/-!
# A pair of extended discrepancies

Match both moduli at once, grouping the integers of the initial interval by
residue modulo the lcm. Subtracting the *minimum* frequency leaves the full
covariance with a coefficient at most `R`, plus an error controlled by the
oscillation of the frequencies. This doesn't require every integer in the
interval to match a residue.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol.VarAux
open Finset

private lemma initial_le {R : ℝ} (hR : 2 ≤ R) : ((initial R).card:ℝ) ≤ R := by
  have hsub : seg R ⊆ seg (1.2*R) := fun r hr ↦
    mem_seg.mpr ⟨(mem_seg.mp hr).1, (mem_seg.mp hr).2.trans (by linarith)⟩
  rw [initial, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
    ColAux.card_seg, ColAux.card_seg]
  linarith [Nat.floor_le (show 0 ≤ 1.2*R by linarith), Nat.lt_floor_add_one R]

private lemma initial_pos {R : ℝ} {r : ℕ} (hr : r ∈ initial R) : 0 < r :=
  (mem_seg.mp (mem_sdiff.mp hr).1).1

/-- Interchange the sum over integers and the sum over matching residues. -/
private lemma sum_matches (R : ℝ) (U η : ℤ) (V d : ℕ) (g : ℕ → ℝ) :
    (∑ r ∈ initial R, ∑ j ∈ range d with matchesAt U η V d r j, g j) =
      ∑ j ∈ range d, freq R U η V d j * g j := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, freq]

/-- Each integer contributes at most once, even if some have no match. -/
private lemma sum_freq_le (hm : Matching) {R : ℝ} (hR : 2 ≤ R) (U η : ℤ)
    {V d : ℕ} (hV : 0 < V) (hd : 0 < d) :
    ∑ j ∈ range d, freq R U η V d j ≤ R := by
  have he := sum_matches R U η V d (fun _ ↦ 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  calc
    _ ≤ ∑ _r ∈ initial R, (1:ℝ) := by
      refine sum_le_sum fun r hr ↦ ?_
      exact_mod_cast hm.at_most_one U η V d r hV hd (initial_pos hr)
    _ = ((initial R).card:ℝ) := by simp
    _ ≤ R := initial_le hR

/-- Compare to the complete average, using only the total mass and the maximum
variation of the nonnegative weights `f`. -/
private lemma compare_average {d : ℕ} (hd : 0 < d) {R ε : ℝ} (f g : ℕ → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hs : ∑ j ∈ range d, f j ≤ R)
    (hu : ∀ j k : ℕ, j < d → k < d → |f j - f k| ≤ ε) (hg : ∀ j, |g j| ≤ 1) :
    |∑ j ∈ range d, f j * g j| ≤ R * |(∑ j ∈ range d, g j) / d| + d * ε := by
  have hd' : (0:ℝ) < d := by positivity
  obtain ⟨k, hk, hmin⟩ := exists_min_image (range d) f ⟨0, mem_range.mpr hd⟩
  have hkR : f k ≤ R / d := by
    rw [le_div_iff₀' hd']
    simpa only [sum_const, card_range, nsmul_eq_mul] using (sum_le_sum hmin).trans hs
  have he : (∑ j ∈ range d, f j * g j) =
      f k * (∑ j ∈ range d, g j) + ∑ j ∈ range d, (f j - f k) * g j := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (hf k), abs_div, abs_of_pos hd']
    exact (mul_le_mul_of_nonneg_right hkR (abs_nonneg (∑ j ∈ range d, g j))).trans_eq (by ring)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range d, ε := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hg j)).trans
          (hu j k (mem_range.mp hj) (mem_range.mp hk))
      _ = d * ε := by rw [sum_const, nsmul_eq_mul, card_range]

private lemma dev_le (x : ℝ) (j : ℕ) {m : ℕ} (hm : 0 < m) : |dev x j m| ≤ 1 := by
  -- Rounding the endpoint first keeps the centering in `dev` exact.
  have hs : seg (⌊x⌋₊:ℝ) = seg x := by simp [seg]
  simpa only [dev, countMod, hs] using count_mod_bound (Nat.cast_nonneg ⌊x⌋₊) j m hm

/-- Transfer the complete-period covariance to the extended discrepancies,
with an additive error `ε` for each residue modulo the lcm. -/
lemma pair_bound (hm : Matching) {R : ℝ} (hR : 2 ≤ R) (x : ℝ) (U η : ℤ)
    {V m n : ℕ} (hV : 0 < V) (hm' : 0 < m) (hn : 0 < n) {ε : ℝ}
    (hu : ∀ j k : ℕ, j < Nat.lcm m n → k < Nat.lcm m n →
      |freq R U η V (Nat.lcm m n) j - freq R U η V (Nat.lcm m n) k| ≤ ε) :
    |∑ r ∈ initial R, fluct x U η V r m * fluct x U η V r n| ≤
      R * |cov x m n| + (Nat.lcm m n:ℝ) * ε := by
  let d := Nat.lcm m n
  have hd : 0 < d := Nat.lcm_pos hm' hn
  calc
    _ = |∑ j ∈ range d, freq R U η V d j * (dev x j m * dev x j n)| := by
      rw [← sum_matches]
      exact congrArg abs (sum_congr rfl fun r hr ↦ hm.pair x U η V r m n hV (initial_pos hr) hm' hn)
    _ ≤ _ := by
      refine compare_average hd (freq R U η V d) (fun j ↦ dev x j m * dev x j n)
        (fun j ↦ Nat.cast_nonneg _) (sum_freq_le hm hR U η hV hd) hu ?_
      intro j
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (dev_le x j hn)).trans (dev_le x j hm')

end E970.RatCol.VarAux
