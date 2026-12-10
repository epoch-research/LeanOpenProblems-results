import Submission.Rigidity713.DenseSelection
import Submission.Rigidity713.DenseClean

/-! # A large affine chart from a near-extremal finite linear graph

The order is fixed before the center and three anchors are chosen. The
pencils need only fit into the padded order; no lines are trimmed.
-/

open Finset SimpleGraph
open scoped Classical

namespace Rigidity713
namespace Dense

/-- Pad the pencil sizes by a relative `10⁻²⁴` before taking the ceiling. -/
noncomputable def paddedOrder (n : ℕ) : ℕ := ⌈(1 + 1e-24) * Real.sqrt n⌉₊

/-- Combine the grid excess due to padding with the affine point loss. -/
private theorem hole_budget {n q t : ℕ} {r : ℝ} (hr : 10^60 ≤ r) (h2 : r^2 = n)
    (hu : (q : ℝ) ≤ (1 + 2e-24)*r) (hl : r ≤ q)
    (ht : (n : ℝ) ≤ t + 1 + 4*(q : ℝ) + 3*(1e-48*n)) :
    10^18 * (q^2 - t) ≤ q^2 := by
  have hq2 : (q : ℝ)^2 ≤ (1 + 1e-23)*n := by
    have h := (sq_le_sq₀ (Nat.cast_nonneg q) (by positivity)).2 hu
    linarith only [h, h2, sq_nonneg r]
  have hnq : (n : ℝ) ≤ (q : ℝ)^2 := by
    rw [← h2]
    exact (sq_le_sq₀ (by linarith only [hr]) (Nat.cast_nonneg q)).2 hl
  have hsmall : r ≤ 1e-60*n := by
    have h := mul_nonneg (show 0 ≤ 1e-60*r - 1 by linarith only [hr])
      (show 0 ≤ r by linarith only [hr])
    linarith only [h, h2]
  have hreal : (10 : ℝ)^18 * ((q : ℝ)^2 - t) ≤ (q : ℝ)^2 := by
    linarith only [ht, hq2, hnq, hu, hsmall, hr]
  by_cases h : t ≤ q^2
  · exact_mod_cast (show (10 : ℝ)^18 * ((q^2 - t : ℕ) : ℝ) ≤ (q : ℝ)^2 by
      rw [Nat.cast_sub h, Nat.cast_pow]; exact hreal)
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)]

/-- Fixed-order version of `dense_chart`, specifying the witness `q`. -/
theorem chart_at_paddedOrder {n : ℕ} (G : SimpleGraph (Fin n)) (hl : Linear G)
    (hn : 10^120 ≤ n)
    (he : ((10 : ℝ)^120 - 1) * n * Real.sqrt n ≤ (10 : ℝ)^120 * 2 * G.edgeFinset.card) :
    ∃ D : Chart G (paddedOrder n), 10^18 ≤ paddedOrder n ∧
      99*(paddedOrder n : ℝ) ≤ 100*Real.sqrt n ∧ 99*Real.sqrt n ≤ 100*paddedOrder n ∧
      10^18 * ((paddedOrder n)^2 - D.T.card) ≤ (paddedOrder n)^2 := by
  let r := Real.sqrt n
  let q := paddedOrder n
  have hr : 10^60 ≤ r := sqrt_lower hn
  have h2 : r^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hpad : (1 + 1e-24)*r ≤ (q : ℝ) := Nat.le_ceil _
  have hceil : (q : ℝ) < (1 + 1e-24)*r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hqU : (q : ℝ) ≤ (1 + 2e-24)*r := by linarith only [hceil, hr]
  have hqL : r ≤ (q : ℝ) := by linarith only [hpad, hr₀]
  obtain ⟨o, ho, a, ha⟩ := exists_three_good G hl hr h2 (volume_lower G he)
  have hg {x : Fin n} (hx : x ∈ good G r) : G.degree x ≤ q := by
    exact_mod_cast ((good_bounds G hr₀ h2 hx).1.trans hpad)
  let hf : ∀ i, G.Adj (a i) o := fun i => (ha i).2
  let hd : ∀ i, G.degree (a i) ≤ q := fun i => hg (ha i).1
  let D := chartOfFlags G o a hf hd
  have hcount : (n : ℝ) ≤ D.T.card + ((G.degree o : ℝ) + 1) +
      ∑ i, ((G.degree (a i) : ℝ) + (omitted G (a i)).card) := by
    have hc := card_le_chart_add_losses G o a hf hd
    rw [Fintype.card_fin] at hc
    exact_mod_cast hc
  have haxes : (∑ i, ((G.degree (a i) : ℝ) + (omitted G (a i)).card)) ≤
      3*((q : ℝ) + 1e-48*n) := by
    calc
      _ ≤ ∑ _i : Fin 3, ((q : ℝ) + 1e-48*n) := sum_le_sum fun i _ =>
        add_le_add (by exact_mod_cast hd i) (good_bounds G hr₀ h2 (ha i).1).2
      _ = _ := by simp [mul_add]
  have hdo : (G.degree o : ℝ) ≤ q := by exact_mod_cast hg ho
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (10 : ℝ)^18 ≤ q by linarith only [hr, hqL])
  · change 99*(q : ℝ) ≤ 100*r
    linarith only [hqU, hr₀]
  · change 99*r ≤ 100*(q : ℝ)
    linarith only [hqL, hr₀]
  · apply hole_budget hr h2 hqU hqL
    linarith only [hcount, haxes, hdo]

end Dense

/-- A near-extremal linear graph has a chart with relative hole count at
most `10⁻¹⁸` at order within one percent (in either ratio) of `√n`. -/
theorem dense_chart {n : ℕ} (G : SimpleGraph (Fin n)) (hl : Linear G) (hn : 10^120 ≤ n)
    (he : ((10 : ℝ)^120 - 1) * n * Real.sqrt n ≤ (10 : ℝ)^120 * 2 * G.edgeFinset.card) :
    ∃ q, ∃ D : Chart G q, 10^18 ≤ q ∧ 99*(q : ℝ) ≤ 100*Real.sqrt n ∧
      99*Real.sqrt n ≤ 100*q ∧ 10^18 * (q^2 - D.T.card) ≤ q^2 :=
  ⟨Dense.paddedOrder n, Dense.chart_at_paddedOrder G hl hn he⟩

end Rigidity713
