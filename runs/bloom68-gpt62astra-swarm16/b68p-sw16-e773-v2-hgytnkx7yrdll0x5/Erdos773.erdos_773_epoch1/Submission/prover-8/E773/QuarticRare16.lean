import Submission.E773.QuarticLabels16
import Submission.E773.PythAxes9
import Submission.E773.TailPrice

/-! # The arithmetic `RareOn` input for physical tail scatter

All labels in the original active set are counted, before any maximizing choice of gap
representatives. Off-set moduli are unrestricted. -/

namespace E773.QuarticLabels16
open Finset

/-- Supply only a divisor-function budget on the polynomial-height admissible moduli. -/
theorem rareOn {Y J L : ℕ} (T : Finset (ℕ×ℕ×ℤ)) (q : ℕ×ℕ×ℤ → ℕ)
    (hY : 0<Y) (hJ : rootN Y ≤ J) (hτ : ∀ B ≤ Y^8, B.divisors.card ≤ L)
    (hT : ∀ l∈T, l.1∈palette Y ∧ l.2.1∈palette Y ∧ l.2.2∈intBox (8*gapH Y))
    (hsize : ∀ l∈T, 0<q l ∧ q l≤Y^4)
    (hq : ∀ l∈T, q l ∣ l.1*l.2.1*((l.1:ℤ)^4-(l.2.1:ℤ)^4).natAbs) :
    TailPrice.RareOn T q ((102*L^4:ℕ):ℝ) J Y := by
  apply TailPrice.rareOn_of_nat hY
  intro B hB k hk
  obtain ⟨hB0,hBu⟩ := hB.pos_and_le_sq hsize
  have hτB := hτ B (by simpa only [← pow_mul] using hBu)
  exact (rare_nat T q hY hB0 hk hT hq).trans (by gcongr)

/-- The usual off-diagonal prime labels, with **the actual complementary face period**.
The face may depend on the label. `q` need agree with that period only on `T`, so a chart
extended by arbitrary positive default periods requires no new counting. -/
theorem rareOn_pyth {Y J L : ℕ} (T : Finset (ℕ×ℕ×ℤ)) (q : ℕ×ℕ×ℤ → ℕ)
    (face : ℕ×ℕ×ℤ → Fin 3) (hY : 5≤Y) (hJ : rootN Y ≤ J)
    (hτ : ∀ B ≤ Y^8, B.divisors.card ≤ L)
    (hT : ∀ l∈T, l.1∈palette Y ∧ l.2.1∈palette Y ∧ l.1≠l.2.1 ∧ l.2.2∈intBox (8*gapH Y))
    (hq : ∀ l∈T, q l = PythAxes.q l.1 l.2.1 (face l)) :
    TailPrice.RareOn T q ((102*L^4:ℕ):ℝ) J Y := by
  have hpos : 0<Y := by omega
  apply rareOn T q hpos hJ hτ (fun l hl => ⟨(hT l hl).1,(hT l hl).2.1,(hT l hl).2.2.2⟩)
  · intro l hl
    obtain ⟨hm,hn,hmn,_⟩ := hT l hl
    rw [hq l hl]
    refine ⟨?_, PythAxes.q_le (PythAxes.palette_data hm).2.1 (PythAxes.palette_data hn).2.1 _⟩
    have hmul := PythAxes.b_mul_q l.1 l.2.1 (face l)
    have hp := PythAxes.palette_period_lower hY hm hn (K:=Y)
      (Nat.le_mul_of_pos_right Y (Nat.dist_pos_of_ne hmn))
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    rw [hz,mul_zero] at hmul
    rw [← hmul,mul_zero] at hp
    exact (not_le_of_gt (pow_pos hpos 6)) hp
  · intro l hl
    rw [hq l hl]
    exact PythAxes.q_dvd_quartic_of_palette hY (hT l hl).1 (hT l hl).2.1 _

end E773.QuarticLabels16
