import Submission.E773.CoherentGrid
import Submission.E773.GramExpansion8

/-! # From coherent grid sums to normalized Gram entries

`raw N a F G` evaluates `F` at `bar(a) * w` and conjugates `G` at `a * w`.
Thus the signed angle `a = b * bar(c)` uses model rows `(c,b)`, or inverse rows
`(bar(b),bar(c))`. Changing from physical units (`/N²`) to a mean on the model
box multiplies the physical entry and its error by the *same* density.
-/

namespace E773.Grid1

noncomputable section
open scoped ComplexConjugate
open GramExpansion8 (raw atomMean)

/-- Cardinality of the common model box, not the physical normalization `N²`. -/
abbrev cardZ (N : ℕ) : ℕ := (iSquare (2 * N)).card

/-- The density multiplying a physical mean or pair entry in the model-box mean. -/
def gridRatio (N : ℕ) : ℝ := (N : ℝ)^2 / cardZ N

theorem cardZ_eq (N : ℕ) : cardZ N = (4 * N + 1)^2 := by
  have side : (box (2 * N)).card = 4 * N + 1 := by rw [box, Int.card_Icc]; omega
  change (box (2 * N) ×ˢ box (2 * N)).card = _
  rw [Finset.card_product, side, sq]

theorem cardZ_pos (N : ℕ) : 0 < cardZ N := by rw [cardZ_eq]; positivity

theorem sq_le_cardZ (N : ℕ) : N^2 ≤ cardZ N := by
  rw [cardZ_eq]
  exact Nat.pow_le_pow_left (by omega) 2

theorem gridRatio_le_one (N : ℕ) : gridRatio N ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (cardZ_pos N))).mpr (by exact_mod_cast sq_le_cardZ N)

theorem gridRatio_bounds {N : ℕ} (hN : 1 ≤ N) : 1 / 25 ≤ gridRatio N ∧ gridRatio N ≤ 1 := by
  have hcap : cardZ N ≤ (5 * N)^2 := by
    rw [cardZ_eq]
    exact Nat.pow_le_pow_left (by omega) 2
  have hcard : (cardZ N : ℝ) ≤ (5 * (N : ℝ))^2 := by exact_mod_cast hcap
  exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr (cardZ_pos N))).mpr (by linarith only [hcard]),
    gridRatio_le_one N⟩

theorem ofReal_gridRatio (N : ℕ) : (gridRatio N : ℂ) = (N : ℂ)^2 / cardZ N := by
  simp [gridRatio]

/-- Exact change of normalization, valid for any complex sum `s` and physical entry `v`. -/
theorem norm_div_cardZ_sub_ratio_mul {N : ℕ} (hN : 1 ≤ N) (s v : ℂ) :
    ‖s / cardZ N - ((N : ℂ)^2 / cardZ N) * v‖ = gridRatio N * ‖s / (N : ℂ)^2 - v‖ := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : ((N : ℂ)^2 / cardZ N) * (s / (N : ℂ)^2) = s / cardZ N := by
    rw [mul_comm, div_mul_div_cancel₀ (pow_ne_zero 2 hn)]
  rw [← hs, ← mul_sub, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  rfl

/-- An error bound in physical units remains valid after changing to model-box means. -/
theorem norm_div_cardZ_sub_ratio_mul_le {N : ℕ} {s v : ℂ} {ε : ℝ} (hN : 1 ≤ N)
    (h : ‖s / (N : ℂ)^2 - v‖ ≤ ε) : ‖s / cardZ N - ((N : ℂ)^2 / cardZ N) * v‖ ≤ ε := by
  rw [norm_div_cardZ_sub_ratio_mul hN]
  exact (mul_le_of_le_one_left (norm_nonneg _) (gridRatio_le_one N)).trans h

/-- The product box in the public Gram definitions is exactly the grid square. -/
theorem sum_iSquare_eq_box {A : Type*} [AddCommMonoid A] (N : ℕ) (F : Ang → A) :
    (∑ w ∈ iSquare N, F w) = ∑ x ∈ box N, ∑ y ∈ box N, F (x,y) :=
  Finset.sum_product (box N) (box N) F

/-- Coordinates of `raw`, without any symmetry assumption on the two functions. -/
theorem raw_eq_iSquare (N : ℕ) (a : Ang) (F G : Ang → ℂ) :
    raw N a F G = ((gNorm a : ℂ) / (N : ℂ)^2) *
      ∑ w ∈ iSquare N, F (gMult (gBar a) w) * conj (G (gMult a w)) := by
  rw [sum_iSquare_eq_box]
  simp [raw, D, gNorm, L₁, L₂, L₃, L₄, gMult, gBar]

/-- At `b * bar(c)`, the first pair of physical coordinates uses `c * bar(b)`.
The determinant and the order of the two atoms match the unnormalized grid estimate. -/
theorem raw_gMult_gBar (N : ℕ) (b c : Ang) (F G : Ang → ℂ) :
    raw N (gMult b (gBar c)) F G = ((gNorm c * gNorm b : ℂ) *
      ∑ w ∈ iSquare N, F (gMult (gMult c (gBar b)) w) * conj (G (gMult (gMult b (gBar c)) w))) /
      (N : ℂ)^2 := by
  have hbar : gBar (gMult b (gBar c)) = gMult c (gBar b) := by
    rw [gBar_gMult, gBar_gBar, gMult_comm]
  rw [raw_eq_iSquare, hbar, gNorm_gMult, gNorm_gBar, Int.cast_mul]
  ring

theorem physical_zero_of_not_mem_iSquare {N : ℕ} (p : Lift) {z : Ang} (hz : z ∉ iSquare N) :
    physical N p z = 0 := by
  unfold physical
  apply if_neg
  rintro ⟨⟨hx0, hxN⟩, ⟨hy0, hyN⟩⟩
  exact hz (mem_iSquare.mpr ⟨⟨by omega, hxN⟩, ⟨by omega, hyN⟩⟩)

/-- The physical positive-root gate kills every extra point of the larger model box. -/
theorem atomMean_physical_eq (N : ℕ) (p : Lift) : atomMean N (physical N p) =
    (∑ z ∈ iSquare (2*N), physical N p z) / (N : ℂ)^2 := by
  have hsum : (∑ z ∈ iSquare N, physical N p z) = ∑ z ∈ iSquare (2*N), physical N p z :=
    Finset.sum_subset (iSquare_mono (by omega)) fun _ _ => physical_zero_of_not_mem_iSquare p
  rw [← hsum, sum_iSquare_eq_box, atomMean, one_div, div_eq_mul_inv, mul_comm]

private theorem norm_div_sq_sub_div_sq_le {N M : ℕ} {s t : ℂ} (hN : 1 ≤ N) (hM : 0 < M)
    (h : ‖s - t‖ ≤ (N : ℝ)^2 / M) : ‖s / (N : ℂ)^2 - t / (N : ℂ)^2‖ ≤ 1 / (M : ℝ) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [← sub_div, norm_div, norm_pow, Complex.norm_natCast, div_le_div_iff₀ (sq_pos_of_pos hn) hm,
    one_mul]
  exact (le_div_iff₀ hm).mp h

section Single
variable {N M : ℕ} {p : Lift} {b : Ang} (hN : 1 ≤ N) (hM : 0 < M)
variable (hsingle : ‖(∑ z ∈ iSquare (2*N), model N p b z) -
    (∑ z ∈ iSquare (2*N), physical N p z)‖ ≤ (N : ℝ)^2 / M)
include hN hM hsingle

/-- Single-row comparison in physical units. -/
theorem single_physical_div_sq : ‖(∑ z ∈ iSquare (2*N), model N p b z) / (N : ℂ)^2 -
    atomMean N (physical N p)‖ ≤ 1 / (M : ℝ) := by
  rw [atomMean_physical_eq]
  exact norm_div_sq_sub_div_sq_le hN hM hsingle

/-- Single-row comparison with cardinal normalization on the common model box. -/
theorem single_physical_normalized : ‖(∑ z ∈ iSquare (2*N), model N p b z) / cardZ N -
    ((N : ℂ)^2 / cardZ N) * atomMean N (physical N p)‖ ≤ 1 / (M : ℝ) :=
  norm_div_cardZ_sub_ratio_mul_le hN (single_physical_div_sq hN hM hsingle)
end Single

section Pair
variable {N M : ℕ} {p p' : Lift} {b c : Ang} (hN : 1 ≤ N) (hM : 0 < M)
variable (hpair : ‖(∑ z ∈ iSquare (2*N), model N p c z * conj (model N p' b z)) -
    (gNorm c * gNorm b : ℂ) * (∑ w ∈ iSquare N,
      physical N p (gMult (gMult c (gBar b)) w) * conj (physical N p' (gMult (gMult b (gBar c)) w)))‖ ≤
    (N : ℝ)^2 / M)
include hN hM hpair

/-- Rows `(c,b)` in physical units, at the signed angle `b * bar(c)`. -/
theorem pair_grid_div_sq : ‖(∑ z ∈ iSquare (2*N), model N p c z * conj (model N p' b z)) /
    (N : ℂ)^2 - raw N (gMult b (gBar c)) (physical N p) (physical N p')‖ ≤ 1 / (M : ℝ) := by
  rw [raw_gMult_gBar]
  exact norm_div_sq_sub_div_sq_le hN hM hpair

/-- Rows `(c,b)` in cardinal normalization, with the literal `GramExpansion8.raw` entry. -/
theorem pair_grid_normalized : ‖(∑ z ∈ iSquare (2*N), model N p c z * conj (model N p' b z)) /
    cardZ N - ((N : ℂ)^2 / cardZ N) * raw N (gMult b (gBar c)) (physical N p) (physical N p')‖ ≤
    1 / (M : ℝ) := norm_div_cardZ_sub_ratio_mul_le hN (pair_grid_div_sq hN hM hpair)
end Pair

section InversePair
variable {N M : ℕ} {p p' : Lift} {b c : Ang} (hN : 1 ≤ N) (hM : 0 < M)
-- Leave the input in the exact form produced by `pair_grid` on `gBar b, gBar c`.
variable (hpair : ‖(∑ z ∈ iSquare (2*N), model N p (gBar b) z * conj (model N p' (gBar c) z)) -
    (gNorm (gBar b) * gNorm (gBar c) : ℂ) * (∑ w ∈ iSquare N,
      physical N p (gMult (gMult (gBar b) (gBar (gBar c))) w) *
        conj (physical N p' (gMult (gMult (gBar c) (gBar (gBar b))) w)))‖ ≤ (N : ℝ)^2 / M)
include hN hM hpair

/-- Inverse-row orientation in physical units, at the same signed angle. -/
theorem pair_grid_div_sq_gBar : ‖(∑ z ∈ iSquare (2*N),
    model N p (gBar b) z * conj (model N p' (gBar c) z)) / (N : ℂ)^2 -
    raw N (gMult b (gBar c)) (physical N p) (physical N p')‖ ≤ 1 / (M : ℝ) := by
  simpa only [gBar_gBar, gMult_comm (gBar c) b] using pair_grid_div_sq hN hM hpair

/-- Inverse-row orientation in cardinal normalization; the physical angle is not conjugated. -/
theorem pair_grid_normalized_gBar : ‖(∑ z ∈ iSquare (2*N),
    model N p (gBar b) z * conj (model N p' (gBar c) z)) / cardZ N -
    ((N : ℂ)^2 / cardZ N) * raw N (gMult b (gBar c)) (physical N p) (physical N p')‖ ≤
    1 / (M : ℝ) := norm_div_cardZ_sub_ratio_mul_le hN (pair_grid_div_sq_gBar hN hM hpair)
end InversePair

end
end E773.Grid1
