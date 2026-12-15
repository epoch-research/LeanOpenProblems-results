import Submission.CharIndex
import Submission.Hyperbola
import Submission.TotientEstimate

/-! # Convolution at a shifted argument

The error on multiples of each modulus is controlled by a low-conductor
term and a mean square bound involving only the two factors. The hyperbolic
cut is imposed before taking the absolute value in each character test.
-/

namespace Erdos1057
open Finset DirichletCharacter

noncomputable def shiftWeight (A B : ℕ) (f g : ℕ → ℂ) (z : ℕ) : ℂ :=
  ∑ a ∈ Ico 1 (A + 1), ∑ b ∈ Ico 1 (B + 1), if a * b + 1 = z then f a * g b else 0

noncomputable def twistCut (A B H : ℕ) (f g : ℕ → ℂ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  boxCut A B (H - 1) (fun x => f x * χ x) (fun x => g x * χ x)

noncomputable def levelCut (A B H R d : ℕ) (f g : ℕ → ℂ) : ℝ :=
  ∑ χ ∈ charsAt d with R ≤ χ.conductor, ‖twistCut A B H f g χ‖

/-- Explicit cost of the high conductors when both factors are long. -/
noncomputable def cutCost (D A B k : ℕ) (f g : ℕ → ℂ) : ℝ :=
  ((k : ℝ) + 1) * (1 + Real.log D) *
    ((B : ℝ) * (∑ n ∈ Ico 1 (A + 1), ‖f n‖ ^ 2) +
     (A : ℝ) * (∑ n ∈ Ico 1 (B + 1), ‖g n‖ ^ 2))

theorem high_cut {D A B k : ℕ} (H R : ℕ) (hD : 0 < D)
    (hA : D^4 ≤ A) (hB : D^4 ≤ B) (hk : A ≤ 2^k) (f g : ℕ → ℂ) :
    (R:ℝ) * (∑ d ∈ Ico 1 (D+1), levelCut A B H R d f g / d) ≤ cutCost D A B k f g := by
  let S := (charList D).filter fun i => R ≤ i.2.conductor
  have hc : S.card * D ^ 2 ≤ D ^ 4 := calc
    S.card * D^2 ≤ D^2 * D^2 := Nat.mul_le_mul_right _
      ((card_filter_le ..).trans (card_charList D))
    _ = _ := by rw [← pow_add]
  have hl (i : CharId) (hi : i ∈ S) :
      0 < i.1 ∧ i.1 ≤ D ∧ R ≤ i.2.conductor := by
    unfold S at hi
    rw [mem_filter, mem_charList] at hi
    exact ⟨hi.1.1,hi.1.2,hi.2⟩
  have hs : 0 < D ^ 4 := by positivity
  have h := hyperbola_sieve S (fun i => i.1) (fun i => i.2) D A B R k (H-1)
    (hs.trans_le hA) (hs.trans_le hB) (hc.trans hA) (hc.trans hB)
    hl (fun _ _ _ _ h => charList_distinct h) hk f g
  change (R:ℝ) * (∑ i ∈ S, ‖twistCut A B H f g i.2‖ / i.1) ≤ _ at h
  unfold S at h
  rw [sum_filter, sum_charList] at h
  simp only [levelCut, sum_div, sum_filter, ite_div, zero_div]
  exact h

theorem totient_sum_bound (D : ℕ) (u : ℕ → ℝ) (hu : ∀ d, 0 ≤ u d) :
    (∑ d ∈ Ico 1 (D+1), u d / (d.totient : ℝ)) ≤
      2 * (1 + Real.log D) * (∑ d ∈ Ico 1 (D+1), u d / d) := by
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := mem_Ico.mp hd
  have hd0 : 0 < d := hd'.1
  have ht : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd0)
  have h : (d:ℝ) ≤ 2 * (1 + Real.log D) * d.totient :=
    (log_totient_estimate _ hd0).trans (by
      have hl : Real.log d ≤ Real.log D := Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.lt_succ_iff.mp hd'.2)
      gcongr)
  rw [← mul_div_assoc, div_le_div_iff₀ ht (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (hu d)]

end Erdos1057
