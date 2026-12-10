import Submission.E97Sites
import Submission.E97OfComplex

/-! # Produce the polygon from four finite factors -/

namespace E97D

open EuclideanGeometry ProductSites

theorem exists_polygon {n : ℕ} {c : ℝ} {dst : Fin n → Fin 4 → Fin n}
    (hn : 0 < n) (hc : 0 < c) (f : FourFactors n c dst) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep (A : Set ℝ²) ∧
      ∀ q ∈ A, ∃ r : ℝ, 0 < r ∧ 4 ≤ (A.filter fun q' ↦ dist q q' = r).card := by
  classical
  let _ := site_nonempty hn
  exact of_complex (site f) (site_ne f hc) (site_sep f hc) (site_witness f hc)

end E97D
