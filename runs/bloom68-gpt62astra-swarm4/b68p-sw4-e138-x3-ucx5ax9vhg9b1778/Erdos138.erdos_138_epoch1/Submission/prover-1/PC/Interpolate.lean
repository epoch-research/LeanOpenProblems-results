import Submission.PC.Interface

/-!
# Interpolation along a radix-digit chord

The two radix reconstruction laws are parameters, with the signatures of
`PC.digit_expansion` and `PC.digit_of_sum`; this file does not import the chart.
Only the left endpoint needs a fitting bound. The stride may reach the right
endpoint, and no positivity assumptions on the bases or the digit count are needed.
-/

namespace PC
open Finset

/-- After clearing the chord length `D`, the proposed digit is a convex
combination of the endpoint digits with weights `D - G` and `G`. -/
private theorem step_in_box {B p q G D v : ℤ} (hG : 0 < G) (hD : G ≤ D)
    (hp : 0 ≤ p ∧ p < B) (hq : 0 ≤ q ∧ q < B) (h : G * (q - p) = D * v) :
    0 ≤ p + v ∧ p + v < B := by
  have hpos := hG.trans_le hD
  have hw := sub_nonneg.mpr hD
  have blend : D * (p + v) = (D - G) * p + G * q := by linear_combination -h
  constructor
  · apply nonneg_of_mul_nonneg_right (a := D) _ hpos
    rw [blend]
    exact add_nonneg (mul_nonneg hw hp.1) (mul_nonneg hG.le hq.1)
  · apply lt_of_mul_lt_mul_left (a := D) _ hpos.le
    calc
      D * (p + v) = (D - G) * p + G * q := blend
      _ < (D - G) * B + G * B := add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left hp.2.le hw) (mul_lt_mul_of_pos_left hq.2 hG)
      _ = D * B := by ring

private theorem cast_hash_fin (B R t n : ℕ) :
    (hash B R t n : ℤ) = ∑ i : Fin t, (R : ℤ) ^ i.val * digit B n i.val := by
  rw [hash, ← Fin.sum_univ_eq_sum_range (fun l => R ^ l * digit B n l) t]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

section
variable (expand : ∀ {B t n : ℕ}, n < B ^ t → ∑ i ∈ range t, B ^ i * digit B n i = n)
    (readDigit : ∀ {B t : ℕ} (f : ℕ → ℕ), (∀ i < t, f i < B) → ∀ {i : ℕ},
      i < t → digit B (∑ l ∈ range t, B ^ l * f l) i = f i)
include expand readDigit

/-- Interpolating one stride along a chord gives the actual radix digits at
that index, not merely a vector with the correct weighted sum. -/
theorem interpolate_digits {k t B a d g : ℕ} (u : Fin t → ℤ) (hg : 0 < g)
    (hBsum : (g : ℤ) * (d : ℤ) = ∑ i : Fin t, (B : ℤ) ^ i.val * u i)
    (x y : Fin k) (hfit : a + x.val * d < B ^ t) (hgap : x.val + g ≤ y.val)
    (hvel : ∀ i : Fin t, (g : ℤ) * ((digit B (a + y.val * d) i.val : ℤ) -
      digit B (a + x.val * d) i.val) = ((y.val : ℤ) - x.val) * u i) :
    ∀ i : Fin t, (digit B (a + (x.val + g) * d) i.val : ℤ) =
      (digit B (a + x.val * d) i.val : ℤ) + u i := by
  let z (j : Fin k) (l : ℕ) : ℤ := digit B (a + j.val * d) l
  have hG : (0 : ℤ) < g := by exact_mod_cast hg
  have hD : (g : ℤ) ≤ (y.val : ℤ) - x.val := by omega
  have bounds (i : Fin t) : 0 ≤ z x i.val + u i ∧ z x i.val + u i < (B : ℤ) := by
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | pos
      · simp [zero_pow (Nat.ne_zero_of_lt i.isLt)] at hfit
      · exact pos
    have hz (j : Fin k) : 0 ≤ z j i.val ∧ z j i.val < (B : ℤ) :=
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ hB)⟩
    exact step_in_box hG hD (hz x) (hz y) (hvel i)
  -- Extend to all natural indices for `readDigit`; only indices below `t` are read.
  let f (l : ℕ) := if hl : l < t then (z x l + u ⟨l, hl⟩).toNat else 0
  have hfcast (i : Fin t) : (f i.val : ℤ) = z x i.val + u i := by
    simpa only [f, dif_pos i.isLt] using Int.toNat_of_nonneg (bounds i).1
  have hf (l : ℕ) (hl : l < t) : f l < B := by
    simpa only [f, dif_pos hl] using (Int.toNat_lt (bounds ⟨l, hl⟩).1).mpr (bounds ⟨l, hl⟩).2
  have hzsum : (∑ i : Fin t, (B : ℤ) ^ i.val * z x i.val) = ((a + x.val * d : ℕ) : ℤ) := by
    dsimp only [z]
    exact_mod_cast (Fin.sum_univ_eq_sum_range (fun l => B ^ l * digit B (a + x.val * d) l) t).trans
      (expand hfit)
  have hnum : (∑ i : Fin t, (B : ℤ) ^ i.val * (f i.val : ℤ)) =
      ((a + (x.val + g) * d : ℕ) : ℤ) := by
    simp only [hfcast, mul_add, sum_add_distrib, hzsum, ← hBsum]
    push_cast
    ring
  have hrad : (∑ l ∈ range t, B ^ l * f l) = a + (x.val + g) * d := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => B ^ l * f l) t]
    exact_mod_cast hnum
  intro i
  rw [← hrad, readDigit f hf i.isLt]
  exact hfcast i

/-- If the digit increment has zero hash, one stride along the chord preserves
`hash`. The index `x.val + g` is valid in `Fin k` by `hgap.trans_lt y.isLt`. -/
theorem interpolate_hash {k t B R a d g : ℕ} (u : Fin t → ℤ) (hg : 0 < g)
    (hBsum : (g : ℤ) * (d : ℤ) = ∑ i : Fin t, (B : ℤ) ^ i.val * u i)
    (hRsum : (∑ i : Fin t, (R : ℤ) ^ i.val * u i) = 0)
    (x y : Fin k) (hfit : a + x.val * d < B ^ t) (hgap : x.val + g ≤ y.val)
    (hvel : ∀ i : Fin t, (g : ℤ) * ((digit B (a + y.val * d) i.val : ℤ) -
      digit B (a + x.val * d) i.val) = ((y.val : ℤ) - x.val) * u i) :
    hash B R t (a + (x.val + g) * d) = hash B R t (a + x.val * d) := by
  have hstep := interpolate_digits expand readDigit u hg hBsum x y hfit hgap hvel
  apply Int.natCast_inj.mp
  simp only [cast_hash_fin, hstep, mul_add, sum_add_distrib, hRsum, add_zero]

end
end PC
