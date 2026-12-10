import Mathlib

/-! # Real lifts and dyadic supports for the true-row coefficient readout -/

namespace Erdos773.RowRead
open Finset
noncomputable section

/-- Near an integer in real turns, not radians. -/
def Close (x ε : ℝ) : Prop := ∃ z : ℤ, |x-(z:ℝ)| ≤ ε

/-- A positive denominator and a numerator for the physical coefficient (not divided). -/
def Approx (Q θ ε : ℝ) : Prop := ∃ d : ℕ, 0<d ∧ (d:ℝ) ≤ Q ∧ Close ((d:ℝ)*θ) ε

/-- Common overshoot for all dense short-coordinate inverses. -/
abbrev cost (K : ℕ) : ℝ := (1024*(K:ℝ))^8

abbrev dyad (M : ℕ) : Finset ℕ := Icc M (2*M)

/-- The long column set at a fixed first coordinate. -/
def col (M : ℕ) (E : Finset (ℕ×ℕ)) (m : ℕ) : Finset ℕ := (dyad M).filter fun n => (m,n) ∈ E

theorem mem_col {M m n : ℕ} {E : Finset (ℕ×ℕ)} : n ∈ col M E m ↔ n ∈ dyad M ∧ (m,n) ∈ E := mem_filter

/-- Reversing the sign changes the chosen integer, not the error. -/
theorem Close.neg {x ε : ℝ} (h : Close x ε) : Close (-x) ε := by
  obtain ⟨z,hz⟩ := h
  exact ⟨-z, by simpa only [Int.cast_neg,neg_sub_neg,abs_sub_comm] using hz⟩

theorem Close.mono {x ε η : ℝ} (h : Close x ε) (h' : ε ≤ η) : Close x η :=
  ⟨h.choose,h.choose_spec.trans h'⟩

theorem Approx.neg {Q θ ε : ℝ} (h : Approx Q θ ε) : Approx Q (-θ) ε := by
  obtain ⟨d,hd,hD,hp⟩ := h
  exact ⟨d,hd,hD, by simpa only [mul_neg] using hp.neg⟩

theorem Approx.mono {Q D θ ε η : ℝ} (h : Approx Q θ ε) (hD : Q ≤ D) (hE : ε ≤ η) : Approx D θ η := by
  obtain ⟨d,hd,hQ,hp⟩ := h
  exact ⟨d,hd,hQ.trans hD,hp.mono hE⟩

/-- Absorbing a pre-existing common denominator costs only its size. -/
theorem Approx.of_mul {Q θ ε : ℝ} {q : ℕ} (hq : 0 < q) (h : Approx Q ((q:ℝ)*θ) ε) :
    Approx ((q:ℝ)*Q) θ ε := by
  obtain ⟨d,hd,hD,hp⟩ := h
  refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
  · simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) q)
  · simpa only [Nat.cast_mul, mul_left_comm,mul_comm,mul_assoc] using hp

end
end Erdos773.RowRead
