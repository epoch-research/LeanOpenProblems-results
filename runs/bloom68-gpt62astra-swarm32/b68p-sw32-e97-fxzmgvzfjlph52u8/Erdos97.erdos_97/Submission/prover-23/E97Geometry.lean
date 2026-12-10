import Submission.E97Sites
import Submission.E97OfComplex

/-! # Turning the product of four factors into the counterexample -/

open EuclideanGeometry
namespace E97D

theorem geometry {n : ℕ} {c : ℝ} {dst : Fin n → Fin 4 → Fin n}
    (hn : 0 < n) (hc : 0 < c) (F : FourFactors n c dst) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep (A : Set ℝ²) ∧
      ∀ p ∈ A, ∃ r : ℝ, 0 < r ∧ 4 ≤ (A.filter fun q ↦ dist p q = r).card := by
  classical
  letI : Nonempty (ProductSites.Site n) := ProductSites.site_nonempty hn
  letI : Fintype (ProductSites.Site n) := Fintype.ofFinite _
  exact of_complex (ProductSites.site F) (ProductSites.site_ne F hc) (ProductSites.site_sep F hc)
    (ProductSites.site_witness F hc)

end E97D
