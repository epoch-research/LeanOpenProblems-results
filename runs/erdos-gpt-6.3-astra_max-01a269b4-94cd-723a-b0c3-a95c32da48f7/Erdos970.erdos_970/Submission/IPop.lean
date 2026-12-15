import Submission.IPopCount

/-!
# A popular line

Write `N = #B`. The cubic moment lower bound forces at least `N³ P / H⁵`
triple collisions. We scale all counts by `4 H⁵`. If no distinct pair
spanned a popular line, each of the following three contributions to the
scaled count would be at most `N³ P`:

* triples with nonzero determinant;
* collinear triples with distinct first two indices;
* triples with equal first two indices.

This contradicts the scaled lower bound `4 N³ P`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Inc
open Real Finset

namespace PopAux

private def lineSize (a : ℤ) (B : Finset ℕ) (i j : ℕ) : ℝ :=
  ((B.filter fun k ↦ delta a i j k = 0).card : ℝ)

variable {X P H : ℝ} {a : ℤ} {B : Finset ℕ} {D : Finset (ℕ × ℕ)} {i j : ℕ}

/-- For fixed `i,j`, charge `P` per possible third index, plus `4 H⁶ P`
per third index on the line. This also works with `i = j`. -/
private lemma pair_upper (a : ℤ) (hX : 2 ≤ X) (hH : 0 < H) (hP : 0 ≤ P)
    (hlog : 4*H^5 * (10 * log X) ≤ P) (hB : B ⊆ seg X) (hD : (D.card:ℝ) ≤ P*H)
    (hi : i ∈ B) (hj : j ∈ B) :
    4*H^5 * (∑ k ∈ B, common P a D i j k) ≤
      (B.card:ℝ) * P + 4*H^6 * lineSize a B i j * P := by
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ B, (P + if delta a i j k = 0 then 4*H^6 * P else 0) := by
      refine sum_le_sum fun k hk ↦ ?_
      by_cases h : delta a i j k = 0
      · rw [if_pos h]
        calc
          _ ≤ 4*H^5 * (P*H) := mul_le_mul_of_nonneg_left
            ((common_le_card P a D i j k).trans hD) (by positivity)
          _ = 4*H^6 * P := by ring
          _ ≤ _ := le_add_of_nonneg_left hP
      · rw [if_neg h, add_zero]
        exact (mul_le_mul_of_nonneg_left (noncollinear P D hX (hB hi) (hB hj) (hB hk) h)
          (by positivity)).trans hlog
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul,
        lineSize]
      ring

/-- Without a popular line, the scaled line sizes for a fixed `i` sum
to at most `2 N²`: one `N²` for the diagonal, one for all other pairs. -/
private lemma line_sum (hN : 4*H^6 ≤ (B.card:ℝ)) (hi : i ∈ B)
    (hsmall : ∀ j ∈ B, i ≠ j → 4*H^6 * lineSize a B i j ≤ B.card) :
    (∑ j ∈ B, 4*H^6 * lineSize a B i j) ≤ 2*(B.card:ℝ)^2 := by
  have h0 := Nat.cast_nonneg (α := ℝ) B.card
  calc
    _ ≤ ∑ j ∈ B, ((B.card:ℝ) + if i = j then 4*H^6 * B.card else 0) := by
      refine sum_le_sum fun j hj ↦ ?_
      by_cases h : i = j
      · rw [if_pos h]
        have hl : lineSize a B i j ≤ B.card := Nat.cast_le.mpr (card_filter_le _ _)
        exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_add_of_nonneg_left h0)
      · rw [if_neg h, add_zero]
        exact hsmall j hj h
    _ = (B.card:ℝ) * B.card + 4*H^6 * B.card := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, if_pos hi]
    _ ≤ 2*(B.card:ℝ)^2 := by linarith only [mul_le_mul_of_nonneg_right hN h0]

private lemma triple_upper (hX : 2 ≤ X) (hH : 0 < H) (hP : 0 ≤ P)
    (hlog : 4*H^5 * (10 * log X) ≤ P) (hB : B ⊆ seg X) (hN : 4*H^6 ≤ (B.card:ℝ))
    (hD : (D.card:ℝ) ≤ P*H)
    (hsmall : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 4*H^6 * lineSize a B i j ≤ B.card) :
    4*H^5 * (∑ i ∈ B, ∑ j ∈ B, ∑ k ∈ B, common P a D i j k) ≤ 3*(B.card:ℝ)^3 * P := by
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ B, ((B.card:ℝ) * (B.card * P) + 2*(B.card:ℝ)^2 * P) := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [mul_sum]
      calc
        _ ≤ ∑ j ∈ B, ((B.card:ℝ) * P + 4*H^6 * lineSize a B i j * P) :=
          sum_le_sum fun _ hj ↦ pair_upper a hX hH hP hlog hB hD hi hj
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (line_sum hN hi (hsmall i hi)) hP)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end PopAux
open PopAux

/-- Many certificate hits force a distinct pair whose line contains at
least a `1/(4 H⁶)` fraction of the points. -/
theorem popular : Popular := by
  intro X P H hX hH hbig a B hB hsize D hD hHits
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hx : 0 < log X := log_pos (by linarith)
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hbig
  have hN : 4*H^6 ≤ (B.card:ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hsize
  have hlog : 4*H^5 * (10 * log X) ≤ P := by
    calc
      _ = 40*H^5 * log X := by ring
      _ ≤ 1000*H^6 * log X := mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) (pow_le_pow_right₀ hH (by decide)) (by positivity)
          (by norm_num)) hx.le
      _ ≤ P := hbig
  by_contra h
  have hsmall : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 4*H^6 * lineSize a B i j ≤ B.card :=
    fun i hi j hj hij ↦ le_of_not_ge fun hc ↦ h ⟨i, hi, j, hj, hij, hc⟩
  have hlow := triple_lower hH0 hD hHits
  have hupp := triple_upper hX hH0 hP.le hlog hB hN hD hsmall
  have hN0 : 0 < (B.card:ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hp : 0 < (B.card:ℝ)^3 * P := by positivity
  linarith only [hlow, hupp, hp]

end E970.Inc
