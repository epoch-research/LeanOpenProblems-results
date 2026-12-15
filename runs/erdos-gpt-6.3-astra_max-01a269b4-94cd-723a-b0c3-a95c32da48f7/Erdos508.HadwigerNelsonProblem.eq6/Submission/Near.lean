import Submission.Near.Assembly

/-!
# A necessary condition on a six-coloring of the Euclidean plane

Every open interval of positive distances contains a monochromatic distance.
In particular, six colors cannot avoid a neighborhood of the unit distance.
The proof has no measurability assumptions.

* `Near.Angular` obtains the mod-two winding parity by the 60-degree rotation.
* `Near.Disk`, `Near.Stokes` transfer boundary parity to a lattice triangulation.
* `Near.Start` finds a small tricolored face by a second parity argument.
* `Near.Geometry`, `Near.Assembly` collect the tricolored faces into finite packets.
* `Near.Link`, `Near.Hamilton` prove that the nonzero packets give Hamiltonian
  cycles on five labels, and these cycles force contradictory parities.
-/

namespace Near508

/-- Every six-coloring realizes a monochromatic distance strictly between any
prescribed positive lower and upper bounds. -/
theorem dense_mono (c : EuclideanSpace ℝ (Fin 2) → Fin 6) {l u : ℝ}
    (hl : 0 < l) (hu : l < u) :
    ∃ x y, c x = c y ∧ l < dist x y ∧ dist x y < u ∧
      ‖x‖ ≤ 10*(l+u) ∧ ‖y‖ ≤ 10*(l+u) := by
  obtain ⟨t,ht,ht'⟩ := exists_between (show 0 < min ((l+u)/202) ((u-l)/40) by
    apply lt_min <;> linarith)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  let r := (l+u)/(2*t)
  have eq : r * (2*t) = l+u := div_mul_cancel₀ _ (by positivity)
  have hr : 100 < r := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*t by positivity)
    rw [eq]; linarith
  let E := Complex.orthonormalBasisOneI.repr
  by_contra h
  apply noAvoids (f := fun z => c (t • E z)) hr
  intro x y bx by' d e
  rw [abs_lt] at d
  apply h
  refine ⟨_,_,e,?_⟩
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ht,E.isometry.dist_eq]
  have bound (z : ℂ) (hz : ‖z‖ ≤ 20*r) : ‖t • E z‖ ≤ 10*(l+u) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,E.norm_map]
    nlinarith
  exact ⟨by nlinarith,by nlinarith,bound x bx,bound y by'⟩

/-- In particular this applies to arbitrarily small neighborhoods of 1. -/
theorem near_one (c : EuclideanSpace ℝ (Fin 2) → Fin 6) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y, c x = c y ∧ |dist x y - 1| < ε := by
  obtain ⟨x,y,eq,hlo,hhi,_⟩ := dense_mono c (show (0 : ℝ) < 1 by norm_num)
    (show 1 < 1 + ε by linarith)
  exact ⟨x,y,eq,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

end Near508
