import Submission.ArcDefs

/-!
# Shapes from finite digit labels

Use the sum of the digits' place values for the horizontal coordinate, and the
signed sum of their squares for the height. After common digits are canceled,
the largest remaining digit controls both differences.
-/

namespace Arc97

open scoped BigOperators symmDiff

private noncomputable def powSum (b : ℝ) (s : Finset ℕ) : ℝ := ∑ i ∈ s, b ^ i

private theorem powSum_lt {b : ℝ} (hb : 1 < b) {s : Finset ℕ} {k : ℕ}
    (hs : s ⊆ Finset.range k) : powSum b s < b ^ k / (b - 1) := calc
  powSum b s ≤ ∑ i ∈ Finset.range k, b ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦ pow_nonneg (zero_le_one.trans hb.le) i
  _ = (b ^ k - 1) / (b - 1) := geom_sum_eq hb.ne' k
  _ < b ^ k / (b - 1) := (div_lt_div_iff_of_pos_right (sub_pos.mpr hb)).mpr
    (sub_lt_self _ zero_lt_one)

private theorem abs_powSum_sub_lt {b : ℝ} (hb : 1 < b) {s t : Finset ℕ} {k : ℕ}
    (hs : s ⊆ Finset.range k) (ht : t ⊆ Finset.range k) :
    |powSum b s - powSum b t| < b ^ k / (b - 1) := by
  have h0 (u : Finset ℕ) : 0 ≤ powSum b u :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans hb.le) i
  exact abs_lt.mpr ⟨by linarith only [powSum_lt hb ht, h0 s],
    by linarith only [powSum_lt hb hs, h0 t]⟩

private theorem hundred_pow (k : ℕ) : (100 : ℝ) ^ k = ((10 : ℝ) ^ k) ^ 2 := by
  rw [sq, ← mul_pow]
  norm_num

/-- The leading digit lies in `s` while all digits of `t` are strictly smaller. -/
private theorem separated_of_leading_digit {s t : Finset ℕ} {k : ℕ} (hk : k ∈ s)
    (hs : s ⊆ Finset.range (k + 1)) (ht : t ⊆ Finset.range k) :
    |powSum 100 s - powSum 100 t| < 2 * (powSum 10 s - powSum 10 t) ^ 2 := by
  have hx : (10 : ℝ) ^ k ≤ powSum 10 s :=
    Finset.single_le_sum (fun i _ ↦ pow_nonneg (by norm_num : 0 ≤ (10 : ℝ)) i) hk
  have hgap : (8 / 9 : ℝ) * 10 ^ k ≤ powSum 10 s - powSum 10 t := by
    linarith only [hx, powSum_lt (by norm_num : (1 : ℝ) < 10) ht]
  have hsq := pow_le_pow_left₀ (by positivity) hgap 2
  have hheight := abs_powSum_sub_lt (by norm_num : (1 : ℝ) < 100) hs
    (ht.trans (Finset.range_mono (Nat.le_succ k)))
  apply hheight.trans_le
  rw [pow_succ, hundred_pow]
  nlinarith only [hsq, sq_nonneg ((10 : ℝ) ^ k)]

/-- Distinct digit sets give a horizontal gap whose square dominates the height gap. -/
theorem digitSum_separated {U W : Finset ℕ} (hne : U ≠ W) :
    |(∑ i ∈ U, (100 : ℝ) ^ i) - ∑ i ∈ W, (100 : ℝ) ^ i| <
      2 * ((∑ i ∈ U, (10 : ℝ) ^ i) - ∑ i ∈ W, (10 : ℝ) ^ i) ^ 2 := by
  rw [← Finset.sum_sdiff_sub_sum_sdiff (s₂ := U) (s₁ := W) (f := fun i ↦ (100 : ℝ) ^ i),
    ← Finset.sum_sdiff_sub_sum_sdiff (s₂ := U) (s₁ := W) (f := fun i ↦ (10 : ℝ) ^ i)]
  let d := U ∆ W
  have hd : d.Nonempty := Finset.symmDiff_nonempty.mpr hne
  let k := d.max' hd
  have hle (i : ℕ) (hi : i ∈ d) : i ≤ k := d.le_max' i hi
  have hbig {s : Finset ℕ} (hs : s ⊆ d) : s ⊆ Finset.range (k + 1) :=
    fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i (hs hi)))
  have hsmall {s : Finset ℕ} (hs : s ⊆ d) (hn : k ∉ s) : s ⊆ Finset.range k :=
    fun i hi ↦ Finset.mem_range.mpr (lt_of_le_of_ne (hle i (hs hi)) (ne_of_mem_of_not_mem hi hn))
  have hU : U \ W ⊆ d := Finset.symmDiff_subset_sdiff
  have hW : W \ U ⊆ d := Finset.symmDiff_subset_sdiff'
  rcases Finset.mem_symmDiff.mp (d.max'_mem hd) with h | h
  · exact separated_of_leading_digit (Finset.mem_sdiff.mpr h) (hbig hU)
      (hsmall hW (fun hm ↦ h.2 (Finset.mem_sdiff.mp hm).1))
  · rw [abs_sub_comm, sub_sq_comm]
    exact separated_of_leading_digit (Finset.mem_sdiff.mpr h) (hbig hW)
      (hsmall hU (fun hm ↦ h.2 (Finset.mem_sdiff.mp hm).1))

/-- Put a digit label at the sum of its place values, with height the sum of their
squares on the left side and the negative of that sum on the right side. -/
noncomputable def shapeOf {V E : Type} {G : Base V E} (L : Digits G) : Shape G where
  x v := ∑ i ∈ L.label v, (10 : ℝ) ^ i
  h v :=
    let y := ∑ i ∈ L.label v, ((10 : ℝ) ^ i) ^ 2
    if G.side v then -y else y
  separated v w hne hs := by
    have h := digitSum_separated (fun he ↦ hne (L.sep v w hs he))
    rw [hs]
    cases G.side w <;>
      simpa only [Bool.false_eq_true, ↓reduceIte, hundred_pow, neg_sub_neg, abs_sub_comm] using h
  forward e := by
    obtain ⟨i, hi, he⟩ := L.cover e
    simp [he, Finset.sum_insert hi]
  height e := by
    obtain ⟨i, hi, he⟩ := L.cover e
    simp [G.sideL, G.sideR, he, Finset.sum_insert hi]

end Arc97
