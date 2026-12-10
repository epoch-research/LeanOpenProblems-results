import Submission.E773.MeanDerivEnergy
import Submission.E773.ReciprocalRowsFinish
/-! Adapters checked jointly with the actual f-209 reciprocal-grid modules. -/
noncomputable section
open Finset E773
namespace E773.MeanDerivEnergy

/-- The literal grid energy, including the conjugation and the precise normalizer. -/
theorem E_eq_incEnergy (Y : ℕ) (v : Wave) (h : ℤ) :
    E Y v h = ReciprocalRowsGrid.incEnergy (rootBox Y) (rootN Y : ℝ) v h := E_eq_massSq Y v h

/-- Ordered pairs omitted by the actual grid module. -/
theorem excluded_eq_grid (Y : ℕ) (v : Wave) (M : Finset ℤ) (x : ℤ) (G : ℕ) :
    excluded Y v M x G = ReciprocalRowsFinish.excluded (rootBox Y) (rootN Y) v M x G := by
  simp only [excluded, E_eq_incEnergy, ReciprocalRowsFinish.excluded]

/-- The exact aggregate counting premise for `RowWigner2.physical_lines` at the root chart. -/
theorem grid_budget {Y P K T A G : ℕ} {v : Wave} (hv : Supported Y v)
    (hmass : massSq Y v ≤ (A : ℝ)) (R : Finset (ℤ × ℤ)) (M : ℤ × ℤ → Finset ℤ)
    (hR : PaletteRows Y R) (hd : ∀ r ∈ R, r.2 ≠ 0) (hM : ∀ r ∈ R, M r ⊆ Icc (0 : ℤ) (Y : ℤ))
    (hrich : longU Y ≤ K * R.card) (hT : ∀ a ≤ 2 * rootN Y, a.divisors.card ≤ T)
    (hY : 0 < Y) (hsize : 8 * P ≤ Y) (hG : 0 < G) (hbudget : 3216*P*K*T*A^2 ≤ G) :
    2*P*(∑ r ∈ R, (ReciprocalRowsFinish.excluded (rootBox Y) (rootN Y) v (M r) (2*r.1*r.2) G).card) ≤
      Y^2 * R.card := by
  simpa only [excluded_eq_grid, zstep] using reciprocal_budget hv hmass R M hR hd hM hrich hT hY hsize hG hbudget

end E773.MeanDerivEnergy
