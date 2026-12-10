import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic

/-! # Odd valuations from two coefficients of a field chart

The parity test is on *Laurent* squares, not just on squares represented by
regular functions. The two orientations allow both simple poles and simple zeros. -/
namespace Audit104.ChordDivisor
noncomputable section
open PowerSeries HahnSeries
open scoped LaurentSeries PowerSeries
variable {K : Type*} [Field K]

/-- The specified leading coefficient really is the Laurent order. -/
theorem series_order {p : K⟦X⟧} {n : ℕ} (hn : coeff n p ≠ 0)
    (hl : ∀ i < n, coeff i p = 0) : (p : K⸨X⸩).order = n := by
  have h : (p : K⸨X⸩).coeff (n : ℤ) ≠ 0 := by simpa using hn
  refine le_antisymm (order_le_of_coeff_ne_zero h) ((le_order_iff_forall
    (ne_zero_of_coeff_ne_zero h)).mpr fun i hi ↦ ?_)
  rcases i with i | i
  · change (i : ℤ) < (n : ℤ) at hi
    exact (LaurentSeries.coeff_coe_powerSeries p i).trans (hl i (by exact_mod_cast hi))
  · simp [PowerSeries.coeff_coe]

/-- Different order parity precludes a square after division. Zero series are
excluded because the `order` convention at zero is `0`. -/
theorem not_isSquare_of_orders {p q : K⸨X⸩} (hp : p ≠ 0) (hq : q ≠ 0)
    (odd : ¬ Even (p.order - q.order)) : ¬ IsSquare (p/q) := by
  rintro ⟨w,hw⟩
  have hw' : p = w*w*q := (div_eq_iff hq).mp hw
  have hn : w ≠ 0 := fun h ↦ hp (by simpa [h] using hw')
  have ho := congrArg HahnSeries.order hw'
  rw [order_mul (mul_ne_zero hn hn) hq, order_mul hn hn] at ho
  exact odd ⟨w.order, by omega⟩

/-- Contact `(ord p, ord q)=(0,1)` or `(1,0)`. -/
theorem not_isSquare_of_contact (p q : K⟦X⟧)
    (h : (coeff 0 p ≠ 0 ∧ coeff 0 q = 0 ∧ coeff 1 q ≠ 0) ∨
      (coeff 0 p = 0 ∧ coeff 1 p ≠ 0 ∧ coeff 0 q ≠ 0)) :
    ¬ IsSquare ((p : K⸨X⸩) / (q : K⸨X⸩)) := by
  have h0 (g : K⟦X⟧) (h : coeff 0 g ≠ 0) : (g : K⸨X⸩) ≠ 0 ∧ (g : K⸨X⸩).order = 0 :=
    ⟨ne_zero_of_coeff_ne_zero ((LaurentSeries.coeff_coe_powerSeries g 0).trans_ne h),
      series_order (n := 0) h (fun i hi ↦ (Nat.not_lt_zero i hi).elim)⟩
  have h1 (g : K⟦X⟧) (h : coeff 0 g = 0) (hn : coeff 1 g ≠ 0) :
      (g : K⸨X⸩) ≠ 0 ∧ (g : K⸨X⸩).order = 1 :=
    ⟨ne_zero_of_coeff_ne_zero ((LaurentSeries.coeff_coe_powerSeries g 1).trans_ne hn),
      series_order (n := 1) hn (fun i hi ↦ (Nat.lt_one_iff.mp hi) ▸ h)⟩
  rcases h with ⟨hp,hq,hq'⟩ | ⟨hp,hp',hq⟩
  · obtain ⟨hn,ho⟩ := h0 p hp
    obtain ⟨hn',ho'⟩ := h1 q hq hq'
    apply not_isSquare_of_orders hn hn'; rw [ho,ho']; decide
  · obtain ⟨hn,ho⟩ := h1 p hp hp'
    obtain ⟨hn',ho'⟩ := h0 q hq
    apply not_isSquare_of_orders hn hn'; rw [ho,ho']; decide

end
end Audit104.ChordDivisor
