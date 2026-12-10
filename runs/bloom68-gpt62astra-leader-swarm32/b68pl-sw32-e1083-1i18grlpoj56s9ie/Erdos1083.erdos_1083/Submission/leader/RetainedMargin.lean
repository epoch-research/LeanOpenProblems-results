import Submission.EuclideanClipFinal

/-! # Margins at any retained positive fraction of the original population -/
namespace Erdos1083.RetainedMargin
open Filter

/-- Fixed fractions of the original number of points preserve a strict power deficit,
after a uniform reduction of the slack.  There is no dependence of the threshold
on the particular fraction actually retained, cloud, or palette. -/
theorem power (L : ℕ) (hL : 1 ≤ L) {a δ e : ℝ} (he : 0 < e) (heδ : 2*e ≤ δ)
    (ha : 0 ≤ a-e) :
    ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, n ≤ L*q → (s : ℝ) < (n : ℝ)^(a-δ) →
      (s : ℝ) < (q : ℝ)^(a-e) := by
  have hpow := ((tendsto_rpow_atTop he).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((L : ℝ)^(a-e))
  filter_upwards [hpow, eventually_ge_atTop (1 : ℕ)] with n hn h1 q s hnq hs
  change (L : ℝ)^(a-e) ≤ (n : ℝ)^e at hn
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos := Real.rpow_pos_of_pos hLr (a-e)
  have aux := calc (L : ℝ)^(a-e)*(n : ℝ)^(a-δ) ≤ (n : ℝ)^e*(n : ℝ)^(a-δ) := by gcongr
                   _ = (n : ℝ)^(e+(a-δ)) := (Real.rpow_add hn0 ..).symm
                   _ ≤ (n : ℝ)^(a-e) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
                   _ ≤ ((L : ℝ)*q)^(a-e) := Real.rpow_le_rpow hn0.le (by exact_mod_cast hnq) ha
                   _ = (L : ℝ)^(a-e)*(q : ℝ)^(a-e) := Real.mul_rpow hLr.le (by positivity)
  exact hs.trans_le (le_of_mul_le_mul_left aux hpos)

/-- Numeric margins required by curve occupancy and finite rich-pair selection at
scale three, for every positive-fraction subcloud and every fixed multiplier. -/
theorem three (L M : ℕ) (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ, n ≤ L*q → (s : ℝ) < (n : ℝ)^((2 : ℝ)/3-δ) →
      (s : ℝ) < (q : ℝ)^((2 : ℝ)/3-min (δ/2) (1/3)) ∧
      (s+1)^3 ≤ q^2 ∧ M*(s+1) ≤ q := by
  let e : ℝ := min (δ/2) (1/3)
  have he : 0 < e := lt_min (half_pos hδ) (by norm_num)
  have he' : 2*e ≤ δ := by have := min_le_left (δ/2) (1/3:ℝ); dsimp only [e]; linarith
  have ha : 0 ≤ (2:ℝ)/3-e := by have := min_le_right (δ/2) (1/3:ℝ); dsimp only [e]; linarith
  filter_upwards [power L hL he he' ha, EuclideanLineClip.eventual_gap (L^2*(M^3+1)) hδ]
    with n hp hg q s hnq hs
  have H : L^2*((M^3+1)*(s+1)^3) ≤ L^2*q^2 := calc
      _ = L^2*(M^3+1)*(s+1)^3 := by ac_rfl
      _ ≤ n^2 := hg s hs
      _ ≤ (L*q)^2 := Nat.pow_le_pow_left hnq _
      _ = _ := mul_pow ..
  have hU := Nat.le_of_mul_le_mul_left H (pow_pos (by omega : 0 < L) _)
  refine ⟨hp q s hnq hs, ?_, ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (by omega : 0 < M^3+1)).trans hU
  · apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).1
    calc (M*(s+1))^3 = M^3*(s+1)^3 := mul_pow ..
         _ ≤ (M^3+1)*(s+1)^3 := by gcongr; omega
         _ ≤ q^2 := hU
         _ ≤ q^3 := by cases q <;> simp [pow_succ]

end Erdos1083.RetainedMargin
