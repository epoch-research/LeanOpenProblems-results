import Mathlib

/-! # Finite independent box averages of a unit-norm character

Multiplying the Fourier average by `ψ(s)-1` telescopes the coordinate of the
box whose step is `s`. The bound does not depend on the other coordinates.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace HNWork.Micro

variable {G : Type*} [AddCommGroup G]

/-- Chordal distance of a phase from the identity. -/
def defect (ψ : AddChar G ℂ) (a : G) : ℝ := ‖ψ a - 1‖

theorem defect_add (ψ : AddChar G ℂ) (hψ : ∀ a, ‖ψ a‖ = 1) (a b : G) :
    defect ψ (a+b) ≤ defect ψ a + defect ψ b := by
  unfold defect
  rw [ψ.map_add_eq_mul, show ψ a * ψ b - 1 = (ψ a - 1) + ψ a * (ψ b - 1) by ring]
  simpa [norm_mul, hψ] using norm_add_le (ψ a - 1) (ψ a * (ψ b - 1))

theorem defect_zsmul (ψ : AddChar G ℂ) (hψ : ∀ a, ‖ψ a‖ = 1) (k : ℤ) (a : G) :
    defect ψ (k • a) ≤ |(k:ℝ)| * defect ψ a := by
  have hn (n : ℕ) (b : G) : defect ψ (n • b) ≤ n * defect ψ b := by
    induction n with
    | zero => simp [defect, ψ.map_zero_eq_one]
    | succ n ih =>
      rw [succ_nsmul, Nat.cast_succ, add_one_mul]
      exact (defect_add ψ hψ _ _).trans (add_le_add_left ih _)
  have hneg : defect ψ (-a) = defect ψ a := by
    unfold defect
    calc ‖ψ (-a) - 1‖ = ‖(ψ (-a) - 1) * ψ a‖ := by rw [norm_mul, hψ, mul_one]
      _ = ‖1 - ψ a‖ := by rw [sub_mul, ← ψ.map_add_eq_mul, neg_add_cancel, ψ.map_zero_eq_one, one_mul]
      _ = _ := norm_sub_rev _ _
  cases k with
  | ofNat n => simpa using hn n a
  | negSucc n =>
    simpa [nsmul_neg, hneg, negSucc_zsmul, show |(-1:ℝ) + -(n:ℝ)| = (n:ℝ)+1 by rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]; ring] using hn (n+1) (-a)

/-- `m+1` equally likely digits, so even the zero side parameter is nonempty. -/
def lineAverage (m : ℕ) (z : ℂ) : ℂ := 𝔼 k : Fin (m+1), z^k.val

private theorem line_contraction (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : ‖lineAverage m z‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  exact expect_le univ_nonempty fun i _ ↦ by simp [norm_pow, hz]

private theorem line_boundary (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖lineAverage m z‖ * ‖z-1‖ ≤ 2 / (m+1 : ℝ) := by
  rw [← norm_mul, lineAverage, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range, div_mul_eq_mul_div, geom_sum_mul, norm_div]
  simp only [Nat.cast_add, Nat.cast_one, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)+1)]
  gcongr
  simpa [hz, norm_pow, ← one_add_one_eq_two] using norm_sub_le (z^(m+1)) 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (s : ι → G)

/-- Sample space of an independent family of uniform digits. -/
abbrev Box := (i : ι) → Fin (m i + 1)

def boxSum (k : Box m) : G := ∑ i, (k i).val • s i

def boxAverage (ψ : AddChar G ℂ) : ℂ := 𝔼 k : Box m, ψ (boxSum m s k)

private theorem box_product (ψ : AddChar G ℂ) :
    boxAverage m s ψ = ∏ i, lineAverage (m i) (ψ (s i)) := by
  classical
  have hsum (u : Finset ι) (k : Box m) :
      ψ (∑ i ∈ u, (k i).val • s i) = ∏ i ∈ u, ψ (s i)^(k i).val := by
    induction u using Finset.induction_on with
    | empty => simp [ψ.map_zero_eq_one]
    | insert i u hi ih => simp [hi, ψ.map_add_eq_mul, ψ.map_nsmul_eq_pow, ih]
  simp only [boxAverage, boxSum, lineAverage, Fintype.expect_eq_sum_div_card, hsum,
    prod_div_distrib, Fintype.prod_sum, Box, Fintype.card_pi, Nat.cast_prod]

theorem norm_boxAverage_le (ψ : AddChar G ℂ) (hψ : ∀ a, ‖ψ a‖ = 1) : ‖boxAverage m s ψ‖ ≤ 1 := by
  unfold boxAverage
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  exact expect_le univ_nonempty fun _ _ ↦ (hψ _).le

/-- A shift by one coordinate step loses only the two ends of its digit interval. -/
theorem box_boundary (ψ : AddChar G ℂ) (hψ : ∀ a, ‖ψ a‖ = 1) (i : ι) :
    ‖boxAverage m s ψ‖ * defect ψ (s i) ≤ 2 / ((m i:ℝ)+1) := by
  classical
  apply le_trans _ (line_boundary (m i) (ψ (s i)) (hψ _))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [box_product, norm_prod]
  simpa using prod_le_prod_of_subset_of_le_one (s := {i}) (t := univ) (subset_univ _)
    (fun j _ ↦ norm_nonneg (lineAverage (m j) (ψ (s j)))) (fun j _ _ ↦ line_contraction _ _ (hψ _))

end HNWork.Micro
