import Submission.PinnedShot
import Submission.CircleJacobian

/-! Fixed sparse split score polynomials and width after rational decoding. -/
namespace Erdos104.ScoreCatalog
open CoalescentFrame SeedSnapModel SplitJacobian SeedWidths MvPolynomial Finset
noncomputable section
variable {I J σ : Type*}

/-- Split the six-slot integer score ONCE, then tensor indices become original site labels. -/
def cart (tri : J → Fin 3 → I) (j : J) : SplitJacobian.Poly I ℝ :=
  CircleJacobian.equation (tri j) 0

def raw (tri : J → Fin 3 → I) := split (RingHom.id ℝ) ∘ cart tri

def templateWidth : ℕ := 6 * (split (RingHom.id ℝ) (MvPolynomial.map (Int.castRingHom ℝ) CircleJacobian.template)).totalDegree

theorem raw_width [Fintype I] (tri : J → Fin 3 → I) (j : J) : width (raw tri j) ≤ templateWidth := by
  rw [raw, Function.comp_apply, cart, CircleJacobian.template_eq]
  exact (split_rename_bound (RingHom.id ℝ) (tri j) _)

end
end Erdos104.ScoreCatalog
