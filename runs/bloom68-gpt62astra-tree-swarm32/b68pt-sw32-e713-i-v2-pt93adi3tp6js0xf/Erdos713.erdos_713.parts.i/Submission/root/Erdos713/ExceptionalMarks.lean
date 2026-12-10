import FormalConjecturesUtil

/-! # A fixed exceptional set for a substochastic kernel -/

namespace E713.ExceptionalMarks
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V]

private lemma row_bound {S : Matrix V V ℝ} {f : V → ℝ} {b : ℝ}
    (hn : ∀ a x, 0 ≤ S a x) (hs : ∀ a, ∑ x, S a x ≤ 1)
    (hb : 0 ≤ b) (hf : ∀ x, f x ≤ b) (a : V) : (S *ᵥ f) a ≤ b := by
  calc
    _ = ∑ x, S a x * f x := rfl
    _ ≤ ∑ x, S a x * b := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (hn a x))
    _ ≤ b := by rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right (hs a) hb

/-- An exceptional start set `E` on which no first-step mark estimate is known contributes
at most `B/Δ` to a walk of length two or more. All other starts contribute at most `h/Δ`.
Only a one-step cap on `S` is needed; it is not necessary to assume one on every power. -/
theorem long_mark [DecidableEq V] (S : Matrix V V ℝ) (p : V → ℝ) (E : Finset V) {h B Δ : ℝ}
    (hh : 0 ≤ h) (hΔ : 0 < Δ) (hn : ∀ a x, 0 ≤ S a x) (hs : ∀ a, ∑ x, S a x ≤ 1)
    (hc : ∀ a x, S a x ≤ Δ⁻¹) (hp : ∀ x, p x ≤ 1) (hE : (E.card : ℝ) ≤ B)
    (hoff : ∀ x ∉ E, (S *ᵥ p) x ≤ h / Δ) {r : ℕ} (hr : 2 ≤ r) (a : V) :
    (S^r *ᵥ p) a ≤ (h+B)/Δ := by
  have hB : 0 ≤ B := (Nat.cast_nonneg E.card).trans hE
  induction r, hr using Nat.le_induction generalizing a with
  | base =>
    rw [pow_two, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    rw [← E.sum_add_sum_compl (fun x => S a x * (S *ᵥ p) x)]
    have hei : (∑ x ∈ E, S a x * (S *ᵥ p) x) ≤ B * Δ⁻¹ := by
      calc
        _ ≤ ∑ x ∈ E, Δ⁻¹ := sum_le_sum (fun x _ => by
          calc
            _ ≤ S a x * 1 := mul_le_mul_of_nonneg_left (row_bound hn hs zero_le_one hp x) (hn a x)
            _ ≤ _ := by simpa using hc a x)
        _ ≤ _ := by simp; gcongr
    have heo : (∑ x ∈ Eᶜ, S a x * (S *ᵥ p) x) ≤ h/Δ := by
      calc
        _ ≤ ∑ x ∈ Eᶜ, S a x * (h/Δ) := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hoff x (mem_compl.mp hx)) (hn a x))
        _ ≤ ∑ x, S a x * (h/Δ) := sum_le_univ_sum_of_nonneg (fun x => mul_nonneg (hn a x) (by positivity))
        _ ≤ _ := by rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right (hs a) (div_nonneg hh hΔ.le)
    calc
      _ ≤ B * Δ⁻¹ + h/Δ := add_le_add hei heo
      _ = _ := by ring
  | succ r _ ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact row_bound hn hs (by positivity) ih a

end E713.ExceptionalMarks
