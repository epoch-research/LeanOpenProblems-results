import Submission.NonFano.Signal
import Submission.NonFano.StarSepCount
import Submission.NonFano.Trim

/-! # Finite moment inequalities for a near-extremal host

The quantities below are normalized by the actual order, not by a subsequence
index. Keeping the diagonal contribution `2e/n²` explicit allows the first
trim's cap to depend on the accuracy. The upper bound for `Z + dev` and the
identity for squared-degree error give *both* sides of the desired estimates.
-/

namespace NonFano.Valley
open Finset StarTest ThickUI
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def edgeRatio : ℝ := 2 * (G.edgeFinset.card : ℝ) / scale32 n
def zRatio : ℝ := Z G / (n : ℝ)^2
def excessRatio : ℝ := (excess G 9 : ℝ) / (n : ℝ)^2
def devRatio : ℝ := dev G 9 / (n : ℝ)^2
def diagRatio : ℝ := 2 * (G.edgeFinset.card : ℝ) / (n : ℝ)^2
def varianceMass : ℝ := ∑ v, ((G.degree v : ℝ) - 3 * Real.sqrt n)^2
def varianceRatio : ℝ := varianceMass G / (n : ℝ)^2

theorem devRatio_nonneg : 0 ≤ devRatio G := by
  apply div_nonneg _ (sq_nonneg _)
  exact sum_nonneg fun _ _ => by dsimp; split <;> simp

theorem varianceRatio_nonneg : 0 ≤ varianceRatio G :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem sum_degrees_real : (∑ v, (G.degree v : ℝ)) = 2 * G.edgeFinset.card := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- At an off-diagonal pair of codegree `c`, `c + |c-9| = 9 + 2*(c-9)₊`.
On the diagonal the actual codegree is the degree, not 9. -/
theorem Z_add_dev_le : Z G + dev G 9 ≤ 9*(n : ℝ)^2 + 2*(excess G 9 : ℝ) + 2*G.edgeFinset.card := by
  let x (p : Fin n × Fin n) := if p.1 ≠ p.2 then codeg G p.1 p.2 - 9 else 0
  have hx : (∑ p, (x p : ℝ)) = (excess G 9 : ℝ) := by rw [excess, Nat.cast_sum]
  have hd : (∑ p : Fin n × Fin n, if p.1 = p.2 then (G.degree p.1 : ℝ) else 0) =
      2*G.edgeFinset.card := by simpa [Fintype.sum_prod_type] using sum_degrees_real G
  have hp (p : Fin n × Fin n) : (codeg G p.1 p.2 : ℝ) +
      (if p.1 ≠ p.2 then |(codeg G p.1 p.2 : ℝ) - 9| else 0) ≤
      9 + 2*(x p : ℝ) + (if p.1 = p.2 then (G.degree p.1 : ℝ) else 0) := by
    rcases p with ⟨v,w⟩
    by_cases he : v = w
    · subst w; simp [x, codeg]
    · by_cases h : 9 ≤ codeg G v w
      · have h' : (9 : ℝ) ≤ codeg G v w := by exact_mod_cast h
        simp [he, x, abs_of_nonneg (sub_nonneg.mpr h'), Nat.cast_sub h]; ring_nf; rfl
      · have h' : (codeg G v w : ℝ) ≤ 9 := by exact_mod_cast (le_of_not_ge h)
        simp [he, x, abs_of_nonpos (sub_nonpos.mpr h'), Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  have H := sum_le_sum (s := univ) (fun p _ => hp p)
  simp only [sum_add_distrib, ← mul_sum, sep_sum_codeg, hx, hd, sum_const, card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at H
  change Z G + dev G 9 ≤ _
  convert H using 1 <;> first | rfl | ring

theorem zRatio_add_devRatio_le (hn : 0 < n) :
    zRatio G + devRatio G ≤ 9 + 2*excessRatio G + diagRatio G := by
  have h := div_le_div_of_nonneg_right (Z_add_dev_le G) (sq_nonneg (n : ℝ))
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [zRatio, devRatio, excessRatio, diagRatio, add_div, mul_div_assoc,
    div_self (pow_ne_zero 2 hn'), mul_one] using h

theorem scale32_mul_sqrt (n : ℕ) : scale32 n * Real.sqrt n = (n : ℝ)^2 := by
  rw [scale32, mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

theorem edgeRatio_eq_mul (hn : 0 < n) :
    edgeRatio G = 2 * (G.edgeFinset.card : ℝ) * Real.sqrt n / (n : ℝ)^2 := by
  rw [← scale32_mul_sqrt, mul_div_mul_right _ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
  rfl

theorem varianceMass_eq : varianceMass G =
    Z G - 6 * Real.sqrt n * (2 * G.edgeFinset.card) + 9*(n : ℝ)^2 := by
  have hp (v : Fin n) : ((G.degree v : ℝ) - 3*Real.sqrt n)^2 =
      (G.degree v : ℝ)^2 - (6*Real.sqrt n)*(G.degree v : ℝ) + 9*n := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  simp only [varianceMass, hp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_degrees_real,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Z]; ring

/-- Nonnegativity of the left side in particular gives a lower bound for `Z`
from a high edge count, without needing a lower-`Z` assumption on the input. -/
theorem varianceRatio_eq (hn : 0 < n) : varianceRatio G = zRatio G - 6*edgeRatio G + 9 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [varianceRatio, varianceMass_eq, zRatio, edgeRatio_eq_mul G hn]
  field_simp

/-- On a capped host the diagonal error can be made small just by increasing
`n` after fixing `K` and `δ`. -/
theorem diagRatio_le (hn : 0 < n) {K δ : ℝ} (hD : (G.maxDegree : ℝ) ≤ K * Real.sqrt n)
    (hlarge : K ≤ δ * Real.sqrt n) : diagRatio G ≤ δ := by
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 2)).mpr
  have hd : (G.maxDegree : ℝ) ≤ δ*n := calc
    _ ≤ K * Real.sqrt n := hD
    _ ≤ (δ * Real.sqrt n) * Real.sqrt n := by gcongr
    _ = δ*n := by rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ = ∑ v, (G.degree v : ℝ) := (sum_degrees_real G).symm
    _ ≤ ∑ _ : Fin n, δ*n := sum_le_sum fun v _ =>
      (Nat.cast_le.mpr (G.degree_le_maxDegree v)).trans hd
    _ = _ := by simp; ring

/-- Linear stability estimates. `a` is the edge deficit, `δ` bounds each of
the sharp excess and the diagonal mass. There is no cap hypothesis here. -/
theorem moment_bounds (hn : 0 < n) {a δ : ℝ} (he : 3-a ≤ edgeRatio G)
    (hx : excessRatio G ≤ δ) (hd : diagRatio G ≤ δ) :
    9-6*a ≤ zRatio G ∧ zRatio G ≤ 9+3*δ ∧ edgeRatio G ≤ 3+δ/2 ∧
      varianceRatio G ≤ 3*δ+6*a ∧ devRatio G ≤ 3*δ+6*a := by
  have h := zRatio_add_devRatio_le G hn
  have hv := varianceRatio_eq G hn
  have hv0 := varianceRatio_nonneg G
  have hd0 := devRatio_nonneg G
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

end
end NonFano.Valley
