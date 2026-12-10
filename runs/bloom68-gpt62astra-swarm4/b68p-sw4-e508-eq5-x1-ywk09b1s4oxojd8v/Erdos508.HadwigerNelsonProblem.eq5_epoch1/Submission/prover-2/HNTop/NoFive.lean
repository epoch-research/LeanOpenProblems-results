import Submission.HNTop.CutoffPort

/-! # No proper dense-open plane five-coloring

Only the openness, density of the union, and unit-distance independence of
the five classes are assumed. In particular no disjointness, regularity of
the boundaries, or coloring of the complement of the opens is required.
-/

namespace HNTop

/-- Five unit-distance-independent open subsets of the complex plane cannot
have dense union. All labels refer to the original, unrescaled unit distance. -/
theorem no_dense_open_five (O : Fin 5 → Set ℂ) (isOpen : ∀ i, IsOpen (O i))
    (dense : Dense (⋃ i, O i)) (proper : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) : False := by
  let C : Arc.FiveColoring := ⟨O, isOpen, fun i _ hx _ hy ↦ proper i _ hx _ hy, dense⟩
  obtain ⟨z,v,e,H⟩ := exists_fourLink O isOpen dense proper (Arc.SATPort.no_full_center C)
  obtain ⟨_,_,_,hL,D | D⟩ := Sectors.fourLink_sectors isOpen dense proper H
  · exact Cutoff.fourLink_sector_obstruction C H ![0,2,1,3] (by decide) hL D
  · exact Cutoff.fourLink_sector_obstruction C H ![1,3,0,2] (by decide) hL D

end HNTop
