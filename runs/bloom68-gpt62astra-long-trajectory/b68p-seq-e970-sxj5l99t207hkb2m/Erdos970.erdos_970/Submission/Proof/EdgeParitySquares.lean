import Submission.Proof.EdgeParityBase
import Mathlib.Analysis.PSeries

/-! # Main terms from the square-supported convolution

For the log-weighted sum, compare the positive part `(u - 2 log r)₊`
with `u` on *all* integers. The deficit is at most `2 log r`, even for
omitted squares. This treats the cutoff and the tail in one estimate.
-/

namespace Erdos970.Research.Brun.Edge.Parity
open Finset Real
noncomputable section

/-- Roots of the positive squares in the finite cut. -/
def roots (u : ℝ) := (upTo u).filter (fun r : ℕ => r ^ 2 ∈ upTo u)

theorem mem_roots {r : ℕ} {u : ℝ} : r ∈ roots u ↔ 0 < r ∧ 2 * log r ≤ u := by
  simp only [roots, mem_filter, mem_upTo, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  exact ⟨fun ⟨⟨hr, _⟩, _, h⟩ => ⟨hr, h⟩, fun ⟨hr, h⟩ =>
    ⟨⟨hr, by linarith only [h, log_natCast_nonneg r]⟩, pow_pos hr _, h⟩⟩

theorem sum_squares (F : ℕ → ℝ) (u : ℝ) :
    ∑ k ∈ upTo u, (if IsSquare k then 1 else 0) * F k = ∑ r ∈ roots u, F (r ^ 2) := by
  have hset : (upTo u).filter IsSquare = (roots u).image (fun r : ℕ => r ^ 2) := by
    ext k
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hk, hs⟩
      obtain ⟨r, rfl⟩ := (isSquare_iff_exists_sq k).mp hs
      obtain ⟨hr, h⟩ := mem_upTo.mp hk
      refine ⟨r, mem_roots.mpr ⟨Nat.pos_of_ne_zero (fun hz => by simp [hz] at hr), ?_⟩, rfl⟩
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(mem_filter.mp hr).2, IsSquare.sq r⟩
  calc
    _ = ∑ k ∈ (upTo u).filter IsSquare, F k := by simp [sum_filter, ite_mul]
    _ = _ := by rw [hset]; exact sum_image (Nat.pow_left_injective (by decide : 2 ≠ 0)).injOn

def squareWeight (r : ℕ) : ℝ := 1 / (r : ℝ)^2

/-- `ζ(2)` as an elementary positive series (the `r=0` summand is zero). -/
def C1 : ℝ := ∑' r : ℕ, squareWeight r

theorem squareWeight_nonneg (r : ℕ) : 0 ≤ squareWeight r := by unfold squareWeight; positivity

theorem summable_squareWeight : Summable squareWeight := summable_one_div_nat_pow.mpr (by decide)

/-- A fixed finite budget for the displacement `2 log r` of every square atom. -/
def squareLogBudget : ℝ := ∑' r : ℕ, squareWeight r * (2 * log r)

theorem summable_squareLog : Summable (fun r : ℕ => squareWeight r * (2 * log r)) := by
  have h := (summable_nat_rpow.mpr (by norm_num : (1/2 : ℝ) - 2 < -1)).mul_left 4
  refine Summable.of_nonneg_of_le (fun r => mul_nonneg (squareWeight_nonneg r) (by positivity)) ?_ h
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · norm_num [squareWeight, zero_rpow]
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [show (1/2 : ℝ) - 2 = 1/2 - ((2 : ℕ) : ℝ) by norm_num, rpow_sub_natCast hrR]
  have hl := log_natCast_le_rpow_div r (by norm_num : (0 : ℝ) < 1/2)
  unfold squareWeight
  field_simp
  linarith only [hl]

/-- Moments of the square-supported measure. -/
def squareMoment (j : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ roots u, squareWeight r * ((u - 2 * log r)^j / j.factorial)

theorem squareMoment_zero_bound (u : ℝ) : |squareMoment 0 u| ≤ C1 := by
  simp only [squareMoment, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  rw [abs_of_nonneg (sum_nonneg fun r _ => squareWeight_nonneg r)]
  exact summable_squareWeight.sum_le_tsum _ fun r _ => squareWeight_nonneg r

theorem squareMoment_one_error {u : ℝ} (hu : 0 ≤ u) :
    |squareMoment 1 u - C1 * u| ≤ squareLogBudget := by
  let A := fun r : ℕ => squareWeight r * max 0 (u - 2 * log r)
  have hfin (r) (hr : r ∉ roots u) : A r = 0 := by
    rcases eq_or_ne r 0 with rfl | h0
    · simp [A, squareWeight]
    have h := mt mem_roots.mpr hr
    rw [not_and_or] at h
    have hlt : u < 2 * log r := lt_of_not_ge (h.resolve_left (not_not_intro (Nat.pos_of_ne_zero h0)))
    simp [A, max_eq_left (sub_nonpos.mpr hlt.le)]
  have hA : (∑' r, A r) = squareMoment 1 u := by
    rw [tsum_eq_sum hfin]
    exact sum_congr rfl fun r hr => by
      simp [A, max_eq_right (sub_nonneg.mpr (mem_roots.mp hr).2)]
  have hB : Summable A := summable_of_ne_finset_zero hfin
  have hw := summable_squareWeight.mul_right u
  have hn (r : ℕ) : 0 ≤ squareWeight r * u - A r := by
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left (max_le hu (by linarith only [log_natCast_nonneg r])) (squareWeight_nonneg r)
  have hd (r : ℕ) : squareWeight r * u - A r ≤ squareWeight r * (2 * log r) := by
    dsimp [A]
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [le_max_right 0 (u - 2 * log r)]) (squareWeight_nonneg r)
  rw [abs_sub_comm, ← hA, C1, ← summable_squareWeight.tsum_mul_right u, ← hw.tsum_sub hB,
    abs_of_nonneg (tsum_nonneg hn)]
  exact (hw.sub hB).tsum_le_tsum hd summable_squareLog

end
end Erdos970.Research.Brun.Edge.Parity
