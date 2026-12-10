import Submission.PinnedBankAPI
import Submission.SeedBox

/-! # Verification of the pinned-component box interface -/
namespace Erdos104.PinnedBank
open CoalescentFrame SeedSnapModel GenericSnap MvPolynomial
noncomputable section

/-- The sparse bank applies to the actual pinned prime even if the rank-testing
auxiliary catalogue is only a proper subset of the complete equation system. -/
theorem verified : Law := by
  intro I J σ R _ _ _ _ _ inc i₀ i₁ j₁ d aux P _ hmin y hy B M hR hau hw
  classical
  let rows := Sum.elim aux (row (inc:=inc) i₀ i₁ j₁ d)
  have sys : Ideal.span (Set.range rows) = system i₀ i₁ j₁ inc d (Set.range aux) := by
    simp only [rows,Set.Sum.elim_range,system]
  let A := GateJacobian.derivMatrix (RingHom.id ℂ) y rows
  have hfull : Fintype.card σ ≤ A.rank + B :=
    hR.trans (Nat.add_le_add_right (A.rank_submatrix_le (Sum.inl (β:=Constraint inc)) id) _)
  apply SeedBox.component_bank rows P (sys.symm ▸ hmin) (RingHom.id ℂ) y hy B M hfull
  intro e
  cases e with
  | inl e => exact hau e
  | inr e => exact hw e

end
end Erdos104.PinnedBank
