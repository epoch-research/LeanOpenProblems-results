import Submission.Proof.Work25.PoissonCRT
import Submission.Proof.Modular2

/-! # The modular bound for a Fourier mode on an aligned dyadic box -/

namespace Erdos970.Work25

open AbelOne CRTPhase2 Finset
open scoped SchwartzMap

/-- Apply the reciprocal box estimate at the reduced conductor, then absorb the
real phase and the Fourier amplitude by partial summation. -/
theorem pqMode_modular {s t : Finset ℕ} {v d P Q : ℕ} [NeZero v] [NeZero d] {a u h : ℤ}
    (hP : 0 < P) (hQ : 0 < Q) (hs : s ⊆ Ico P (2 * P)) (ht : t ⊆ Ico Q (2 * Q))
    (ha : PairAligned s t v d a u) (ψ : 𝓢(ℝ, ℂ)) (hh : h ≠ 0) (X : ℝ) :
    let m := CRTPhase2.conductor (v * d) (h * delta v a u)
    BilinearBound s t (pqMode ψ X d a h)
      (((P : ℝ) * Q * Real.sqrt ((m : ℝ) / ((P : ℝ) * Q) + (1 : ℝ) / P + 1 / Q + 1 / m)) *
        (16 * amplitudeConstant ψ * (1 + |(h : ℝ) * u / ((v : ℝ) * d * P * Q)|) ^ 2 / |(h : ℝ)|)) := by
  intro m
  let c := h * delta v a u
  have hP' : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  refine pqMode_of_modular hP' hQ' ?_ ?_ ha ?_ ψ hh X
  · rw [dyadic_natCast]
    exact hs.trans Ico_subset_Icc_self
  · rw [dyadic_natCast]
    exact ht.trans Ico_subset_Icc_self
  intro α β hα hβ
  -- Pair alignment gives a unit on one axis only after choosing a point on the other.
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp only [sum_empty, norm_zero]
    positivity
  rcases t.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [sum_empty, sum_const_zero, norm_zero]
    positivity
  have hbox := Modular2.reciprocal_box (m := m) (A := P) (B := Q) hP hQ s t
    (by simpa only [two_mul] using hs) (by simpa only [two_mul] using ht)
    (reducedNum (v * d) c : ZMod m) (isUnit_reducedNum (v * d) c) α β
    (fun p hp ↦ (marker_units (ha p hp q₀ hq₀).1 c).1)
    (fun q hq ↦ (marker_units (ha p₀ hp₀ q hq).1 c).2) hα hβ
  exact ((div_le_iff₀ (mul_pos hP' hQ')).mp hbox).trans_eq (mul_comm _ _)

end Erdos970.Work25
