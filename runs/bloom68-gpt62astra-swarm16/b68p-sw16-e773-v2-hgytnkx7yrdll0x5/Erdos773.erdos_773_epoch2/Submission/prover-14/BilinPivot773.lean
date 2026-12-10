import Submission.SymmetricLift
import Submission.SplitPhase

/-! # A pivot for a weighted bilinear phase

Cauchy–Schwarz removes the first weight before the row is squared. Interchanging
averages then leaves one column correlation, with both remaining weights constant
in the first coordinate. All averages are normalized, including for singleton boxes.
-/

noncomputable section
namespace Erdos773.Bilin
open SplitMajor SplitPhase
open Finset hiding box
open scoped BigOperators ComplexConjugate

/-- The rectangular bilinear test with separate weights on its two coordinates. -/
def test (R V : ℕ) (ω : ℝ) (u v : ℤ → ℂ) : ℂ :=
  boxMean R (fun x => boxMean V (fun y => u x * v y * turn (ω*(x:ℝ)*y)))

private theorem boxMean_eq_expect (R : ℕ) (f : ℤ → ℂ) :
    boxMean R f = 𝔼 x ∈ box R, f x := (expect_eq_sum_div_card _ _).symm

/-- Cauchy–Schwarz against the whole row, not against its entries individually. -/
private theorem weighted_cs {α : Type*} {X : Finset α} (hX : X.Nonempty)
    (u row : α → ℂ) (hu : ∀ x ∈ X, ‖u x‖ ≤ 1) :
    ‖𝔼 x ∈ X, u x * row x‖ ^ 2 ≤ 𝔼 x ∈ X, ‖row x‖ ^ 2 := by
  calc
    ‖𝔼 x ∈ X, u x * row x‖ ^ 2 ≤ (𝔼 x ∈ X, ‖u x‖ * ‖row x‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using
        (RCLike.norm_expect_le (K := ℂ) (s := X) (f := fun x => u x * row x))
    _ ≤ (𝔼 x ∈ X, ‖u x‖ ^ 2) * 𝔼 x ∈ X, ‖row x‖ ^ 2 :=
      expect_mul_sq_le_sq_mul_sq X _ _
    _ ≤ _ := mul_le_of_le_one_left (expect_nonneg fun _ _ => sq_nonneg _)
      (expect_le hX fun x hx => pow_le_one₀ (norm_nonneg _) (hu x hx))

/-- After expanding the squared row, keep the `x` average *inside* each norm. -/
private theorem column_bound {α β : Type*} (X : Finset α) (Y : Finset β)
    (M : α → β → ℂ) (v : β → ℂ) (hv : ∀ y ∈ Y, ‖v y‖ ≤ 1) :
    (𝔼 x ∈ X, ‖𝔼 y ∈ Y, v y * M x y‖ ^ 2) ≤
      𝔼 z ∈ Y, 𝔼 y ∈ Y, ‖𝔼 x ∈ X, M x y * conj (M x z)‖ := by
  let row (x : α) := 𝔼 y ∈ Y, v y * M x y
  let G (x : α) (z y : β) := v y * conj (v z) * (M x y * conj (M x z))
  have expand (x : α) : ((‖row x‖ ^ 2 : ℝ) : ℂ) = 𝔼 z ∈ Y, 𝔼 y ∈ Y, G x z y := by
    rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm (row x)]
    simp only [row, map_expect, expect_mul_expect, map_mul, G]
    exact expect_congr rfl fun z _ => expect_congr rfl fun y _ => by ring
  have energy : ((𝔼 x ∈ X, ‖row x‖ ^ 2 : ℝ) : ℂ) =
      𝔼 z ∈ Y, 𝔼 y ∈ Y, v y * conj (v z) * (𝔼 x ∈ X, M x y * conj (M x z)) := by
    simp only [Complex.ofReal_expect, expand]
    rw [expect_comm X Y]
    apply expect_congr rfl
    intro z _
    rw [expect_comm X Y]
    simp only [G, mul_expect]
  change (𝔼 x ∈ X, ‖row x‖ ^ 2) ≤ _
  have h := congrArg Complex.re energy
  simp only [Complex.ofReal_re, Complex.re_expect] at h
  rw [h]
  apply expect_le_expect
  intro z hz
  apply expect_le_expect
  intro y hy
  refine (Complex.re_le_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hv y hy) (norm_nonneg _) (hv z hz))

private theorem many_large {α : Type*} (s : Finset α) (g : α → ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hb : ∀ i ∈ s, g i ≤ 1) (h : m ≤ 𝔼 i ∈ s, g i) :
    ∃ A : Finset α, A ⊆ s ∧ m/2 * (s.card : ℝ) ≤ (A.card : ℝ) ∧
      ∀ i ∈ A, m/2 ≤ g i := by
  classical
  refine ⟨s.filter (fun i => m/2 ≤ g i), filter_subset .., ?_, fun _ hi => (mem_filter.mp hi).2⟩
  have lo := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s.card : 0 ≤ (s.card : ℝ))
  rw [card_mul_expect] at lo
  have hi : (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (m/2 + if m/2 ≤ g i then 1 else 0) := by
    apply sum_le_sum
    intro i hi
    by_cases hit : m/2 ≤ g i
    · rw [if_pos hit]; linarith only [hb i hi, hm]
    · rw [if_neg hit, add_zero]; exact le_of_not_ge hit
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole] at hi
  linarith only [lo.trans hi]

private theorem phase_product (ω : ℝ) (x y z : ℤ) :
    turn (ω*(x:ℝ)*y) * conj (turn (ω*(x:ℝ)*z)) = turn (ω*((y:ℝ)-(z:ℝ))*x) := by
  rw [show conj (turn (ω*(x:ℝ)*z)) = turn (-(ω*(x:ℝ)*z)) from Circle.starRingEnd_addChar _,
    show ω*((y:ℝ)-(z:ℝ))*x = ω*x*y + -(ω*x*z) by ring]
  simp only [turn, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- A large bilinear test pins a column with many large unweighted difference phases. -/
theorem pivot {R V : ℕ} {ω δ : ℝ} {u v : ℤ → ℂ} (hδ : 0 < δ)
    (hu : ∀ x ∈ box R, ‖u x‖ ≤ 1) (hv : ∀ y ∈ box V, ‖v y‖ ≤ 1)
    (hh : δ ≤ ‖test R V ω u v‖) :
    ∃ y0 ∈ box V, ∃ A : Finset ℤ, A ⊆ box V ∧ (δ^2/2)*((box V).card:ℝ) ≤ (A.card:ℝ) ∧
      ∀ y ∈ A, δ^2/2 ≤ ‖boxMean R (fun x => turn (ω*((y:ℝ)-(y0:ℝ))*x))‖ := by
  let M (x y : ℤ) := turn (ω*(x:ℝ)*y)
  let K (z y : ℤ) := ‖boxMean R (fun x => turn (ω*((y:ℝ)-(z:ℝ))*x))‖
  have ne (n : ℕ) : (box n).Nonempty := card_pos.mp (by rw [card_box]; omega)
  have ht : test R V ω u v = 𝔼 x ∈ box R, u x * 𝔼 y ∈ box V, v y * M x y := by
    simp only [test, boxMean_eq_expect, mul_expect, M, mul_assoc]
  have havg : δ^2 ≤ 𝔼 z ∈ box V, 𝔼 y ∈ box V, K z y := by
    have hcs := weighted_cs (ne R) u (fun x => 𝔼 y ∈ box V, v y * M x y) hu
    have hcol := column_bound (box R) (box V) M v hv
    rw [ht] at hh
    simpa only [M, phase_product, K, boxMean_eq_expect] using
      (pow_le_pow_left₀ hδ.le hh 2).trans (hcs.trans hcol)
  obtain ⟨z, hz, hlarge⟩ := exists_le_of_le_expect (ne V) havg
  refine ⟨z, hz, many_large (box V) (K z) (sq_nonneg δ) ?_ hlarge⟩
  intro y _
  exact norm_boxMean_le fun x _ => (Circle.norm_coe _).le

end Erdos773.Bilin
