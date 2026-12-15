import Submission.GPY.AdditiveLargeSieve

/-!
# The additive large sieve for reduced fractions

Distinct reduced fractions with denominators at most `Q` are `1/Q²`-separated
on the circle.  Combining this with the elementary separated-frequency
large sieve gives a concrete Farey-fraction inequality with one logarithmic
loss.  No prime distribution statement is assumed.
-/

open Finset
open scoped BigOperators

namespace GPY.FareyLargeSieve

open GPY.ExponentialKernel GPY.CircleSpacing GPY.AdditiveLargeSieve

/-- The finite set of pairs `(q,a)` with `1 ≤ q ≤ Q`, `a < q`, and
`gcd(a,q)=1`. -/
def farey (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ Finset.range Q).filter (fun qa => qa.2 < qa.1 ∧ qa.2.Coprime qa.1)

/-- The real frequency corresponding to a pair `(q,a)`. -/
noncomputable def frequency (qa : ℕ × ℕ) : ℝ := (qa.2 : ℝ) / (qa.1 : ℝ)

theorem mem_farey_iff (Q : ℕ) (qa : ℕ × ℕ) :
    qa ∈ farey Q ↔ 1 ≤ qa.1 ∧ qa.1 ≤ Q ∧ qa.2 < qa.1 ∧ qa.2.Coprime qa.1 := by
  simp only [farey, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    exact ⟨h1, h2, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, by omega⟩, h3, h4⟩

/-- Uniqueness of reduced fractions, expressed without division. -/
theorem reduced_cross_unique {q r a b : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.Coprime q) (hb : b.Coprime r) (heq : a * r = b * q) :
    q = r ∧ a = b := by
  have hqr : q ∣ r := ha.symm.dvd_of_dvd_mul_left (by rw [heq]; exact dvd_mul_left q b)
  have hrq : r ∣ q := hb.symm.dvd_of_dvd_mul_left (by rw [← heq]; exact dvd_mul_left r a)
  have hden : q = r := Nat.dvd_antisymm hqr hrq
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq heq⟩

/-- Every reduced Farey frequency belongs to `[0,1)`. -/
theorem frequency_range (Q : ℕ) (qa : ℕ × ℕ) (hqa : qa ∈ farey Q) :
    0 ≤ frequency qa ∧ frequency qa < 1 := by
  have h := (mem_farey_iff Q qa).mp hqa
  have hq : (0 : ℝ) < qa.1 := by exact_mod_cast (show 0 < qa.1 by omega)
  have ha : (qa.2 : ℝ) < qa.1 := by exact_mod_cast h.2.2.1
  unfold frequency
  constructor
  · positivity
  · exact (div_lt_one hq).2 ha

/-- Distinct rational frequencies whose cross-products differ are circularly
`1/Q²`-separated.  The integer gaps from both `0` and `1` are essential. -/
theorem rational_circle_separation {Q q r a b : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hqQ : q ≤ Q) (hrQ : r ≤ Q)
    (ha : a < q) (hb : b < r) (hne : a * r ≠ b * q) :
    1 ≤ ((Q ^ 2 : ℕ) : ℝ) * circleDistance ((a : ℝ) / q - (b : ℝ) / r) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hwp : (0 : ℝ) < (q : ℝ) * r := mul_pos hqR hrR
  let u : ℝ := (a : ℝ) * r - (b : ℝ) * q
  let w : ℝ := (q : ℝ) * r
  have ha1 : (a : ℝ) * r + 1 ≤ w := by
    have hn : a * r + 1 ≤ q * r := Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right ha hr)
    dsimp [w]
    exact_mod_cast hn
  have hb1 : (b : ℝ) * q + 1 ≤ w := by
    have hn : b * q + 1 ≤ r * q := Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right hb hq)
    have hn' : b * q + 1 ≤ q * r := by simpa [Nat.mul_comm] using hn
    dsimp [w]
    exact_mod_cast hn'
  have har : (0 : ℝ) ≤ (a : ℝ) * r := by positivity
  have hbr : (0 : ℝ) ≤ (b : ℝ) * q := by positivity
  have huupper : |u| ≤ w - 1 := by
    apply abs_le.mpr
    dsimp [u]
    constructor <;> linarith
  have hulower : 1 ≤ |u| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hn : a * r + 1 ≤ b * q := Nat.succ_le_of_lt hlt
      have hc : (a : ℝ) * r + 1 ≤ (b : ℝ) * q := by exact_mod_cast hn
      have huneg : u < 0 := by dsimp [u]; linarith
      rw [abs_of_neg huneg]
      dsimp [u]
      linarith
    · have hn : b * q + 1 ≤ a * r := Nat.succ_le_of_lt hgt
      have hc : (b : ℝ) * q + 1 ≤ (a : ℝ) * r := by exact_mod_cast hn
      have hupos : 0 ≤ u := by dsimp [u]; linarith
      rw [abs_of_nonneg hupos]
      dsimp [u]
      linarith
  have hfrac : |(a : ℝ) / q - (b : ℝ) / r| = |u| / w := by
    rw [div_sub_div _ _ (ne_of_gt hqR) (ne_of_gt hrR), abs_div, abs_of_pos hwp]
    congr 1
    dsimp [u]
    congr 1
    ring
  have hnear : 1 ≤ w * |(a : ℝ) / q - (b : ℝ) / r| := by
    rw [hfrac]
    have hw0 : w ≠ 0 := ne_of_gt hwp
    rw [mul_div_cancel₀ _ hw0]
    exact hulower
  have hfar : 1 ≤ w * (1 - |(a : ℝ) / q - (b : ℝ) / r|) := by
    rw [hfrac, mul_sub, mul_one]
    have hw0 : w ≠ 0 := ne_of_gt hwp
    rw [mul_div_cancel₀ _ hw0]
    linarith
  have hmin : 1 ≤ w * circleDistance ((a : ℝ) / q - (b : ℝ) / r) := by
    unfold circleDistance
    rcases le_total |(a : ℝ) / q - (b : ℝ) / r|
        (1 - |(a : ℝ) / q - (b : ℝ) / r|) with h | h
    · rw [min_eq_left h]
      exact hnear
    · rw [min_eq_right h]
      exact hfar
  have hrangea : 0 ≤ (a : ℝ) / q ∧ (a : ℝ) / q < 1 := by
    constructor
    · positivity
    · apply (div_lt_one hqR).2
      exact_mod_cast ha
  have hrangeb : 0 ≤ (b : ℝ) / r ∧ (b : ℝ) / r < 1 := by
    constructor
    · positivity
    · apply (div_lt_one hrR).2
      exact_mod_cast hb
  have hdnonneg := circleDistance_nonneg (abs_sub_le_one hrangea hrangeb)
  have hwQ : w ≤ ((Q ^ 2 : ℕ) : ℝ) := by
    have hn : q * r ≤ Q ^ 2 := by nlinarith [Nat.mul_le_mul hqQ hrQ]
    dsimp [w]
    exact_mod_cast hn
  exact hmin.trans (mul_le_mul_of_nonneg_right hwQ hdnonneg)

/-- The reduced fractions in `farey Q` satisfy the spacing hypothesis with
`D = Q²`. -/
theorem farey_spacing (Q : ℕ) (qa : ℕ × ℕ) (hqa : qa ∈ farey Q)
    (rb : ℕ × ℕ) (hrb : rb ∈ farey Q) (hne : qa ≠ rb) :
    1 ≤ ((Q ^ 2 : ℕ) : ℝ) * circleDistance (frequency qa - frequency rb) := by
  have hq := (mem_farey_iff Q qa).mp hqa
  have hr := (mem_farey_iff Q rb).mp hrb
  have hcross : qa.2 * rb.1 ≠ rb.2 * qa.1 := by
    intro heq
    have hu := reduced_cross_unique (show 0 < qa.1 by omega) (show 0 < rb.1 by omega)
      hq.2.2.2 hr.2.2.2 heq
    exact hne (Prod.ext hu.1 hu.2)
  exact rational_circle_separation (show 0 < qa.1 by omega) (show 0 < rb.1 by omega)
    hq.2.1 hr.2.1 hq.2.2.1 hr.2.2.1 hcross

/-- Farey-fraction additive large sieve, with explicit logarithmic loss. -/
theorem farey_additive_large_sieve (Q N : ℕ) (hQ : 0 < Q) (a : Fin N → ℂ) :
    (∑ qa ∈ farey Q, ‖∑ n : Fin N, phase (frequency qa * n.val) * a n‖ ^ 2) ≤
      ((N : ℝ) + 4 * ((Q ^ 2 : ℕ) : ℝ) * (1 + Real.log ((Q ^ 2 : ℕ) : ℝ))) *
        (∑ n : Fin N, ‖a n‖ ^ 2) := by
  apply additive_large_sieve (farey Q) frequency N (Q ^ 2) (pow_pos hQ _) _ _ a
  · exact frequency_range Q
  · exact farey_spacing Q

#print axioms reduced_cross_unique
#print axioms rational_circle_separation
#print axioms farey_spacing
#print axioms farey_additive_large_sieve

end GPY.FareyLargeSieve
