import Submission.E101.Geometry.ClosestScale
import Submission.E101.Geometry.CuspPortsBoard

/-!
# Closest-pair readings for the two port branches

Start with `D.closestPerm` (or supply any `f` satisfying `ClosestAt`). The
ordered root labels `rootLeft`, `rootRight` use the global scalar `D.vel`.
After a common center `p` has been chosen, `lowWire`, `highWire` use the
global scalar `D.magnitude p`, in positions 1 and 2 of `readingPerm`. Both
label pairs identify the row, independently of any ties in the scalars.

`readingBounds` requires the center test only at its argument row.
`normalize_comparable` and `normalize_cuspRoles` consume scale inequalities
only on their argument finset; neither theorem selects or discards rows.
-/
namespace E101.FourDiagram

/-- A common multiplicative gap gives the two cusp ports on the normalized
diagram. No root interval or closestness assumption is needed again: the two
inequalities on the named readings suffice. -/
theorem normalize_cuspRoles {W R : Type*} [Fintype W] (D : FourDiagram W R)
    (f : R → Equiv.Perm (Fin 4)) (p : ℝ) (A : Finset R) {M T : ℝ} (hM : 0 < M) (hT : 0 < T)
    (small : ∀ r ∈ A, D.lowReading f p r ≤ M / T)
    (large : ∀ r ∈ A, T * M ≤ D.highReading f p r) :
    (D.normalizeSpeed p hM).CuspRoles A T (D.readingPerm f p) := by
  intro r hr
  have inner (i : Fin 4) (hi : D.slotMag p r i ≤ D.lowReading f p r) :
      |(D.normalizeSpeed p hM).vel (D.slot r i)| ≤ 1 / T := by
    rw [D.abs_normalizeSpeed, div_le_div_iff₀ hM hT, one_mul]
    exact (le_div_iff₀ hT).mp (hi.trans (small r hr))
  have outer (i : Fin 4) (hi : D.highReading f p r ≤ D.slotMag p r i) :
      T ≤ |(D.normalizeSpeed p hM).vel (D.slot r i)| := by
    rw [D.abs_normalizeSpeed, le_div_iff₀ hM]
    exact (large r hr).trans hi
  have h := D.readingPerm_order f p r
  exact ⟨inner _ h.1, inner _ le_rfl, outer _ le_rfl, outer _ h.2⟩

end E101.FourDiagram
