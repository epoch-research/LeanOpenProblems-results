import Submission.CoreNearBridge
import Submission.CoreGraph

/-!
# The supporting halfspaces of the finite configuration

`near_expose_all` provides the strict supporting functional at the central copy of
any phase label. Rotating this functional gives a strict supporting functional at
every index. Transport the functionals to the Euclidean plane by the standard
real-linear isometry from `ℂ` to `ℝ²`.
-/

namespace E97Core
open EuclideanGeometry
noncomputable section

/-- Pull a central supporting functional back by the inverse sector rotation. -/
def orbitFace (p : Idx) : ℂ →ₗ[ℝ] ℝ :=
  (Complex.reLm + nearSlope p.1 • Complex.imLm).comp (LinearMap.mulLeft ℝ (rotZ (-p.2)))

private theorem orbitFace_point (z : Row → ℝ) (p q : Idx) :
    orbitFace p (point z q) = nearVal p.1 (point z (q.1,-p.2 + q.2)) := by
  change nearVal p.1 (rotZ (-p.2) * point z (q.1,q.2)) = _
  rw [point_add]

theorem orbitFace_strict {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (p q : Idx) (hne : q ≠ p) : orbitFace p (point z q) < orbitFace p (point z p) := by
  rw [orbitFace_point, orbitFace_point, neg_add_cancel]
  have hz : point z (p.1,0) = atom z p.1 := by
    change rotZ 0 * atom z p.1 = _
    rw [rotZ_zero,one_mul]
  rw [hz]
  apply RotBound.near_expose_all hx
  by_contra! h
  apply hne (Prod.ext h.1 _)
  simpa only [← add_assoc, add_neg_cancel, zero_add, add_zero] using congrArg (p.2 + ·) h.2

private theorem exposed_witness {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ²) (face : ι → (ℝ² →ₗ[ℝ] ℝ))
    (hface : ∀ p q, q ≠ p → face p (f q) < face p (f p))
    (nb : ∀ p, ∃ T : Finset ι, T.card = 4 ∧ ∀ q ∈ T, dist (f p) (f q) = 1) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ a ∈ A, 4 ≤ (A.filter fun w => dist a w = 1).card := by
  classical
  have inj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have h := hface q p hne
    rw [hpq] at h
    exact lt_irrefl _ h
  let j : ι ↪ ℝ² := ⟨f,inj⟩
  let A : Finset ℝ² := Finset.univ.map j
  refine ⟨A, Finset.univ_nonempty.map, ?_, ?_⟩
  · intro a ha hHull
    change a ∈ Finset.univ.map j at ha
    obtain ⟨p,-,rfl⟩ := (Finset.mem_map (f := j) (s := Finset.univ)).mp ha
    have sub : (A : Set ℝ²) \ {j p} ⊆ {w | face p w < face p (j p)} := by
      intro w hw
      have hwA : w ∈ Finset.univ.map j := hw.1
      obtain ⟨q,-,rfl⟩ := (Finset.mem_map (f := j) (s := Finset.univ)).mp hwA
      apply hface
      rintro rfl
      exact hw.2 rfl
    have bad : face p (j p) < face p (j p) := convexHull_min sub (convex_halfSpace_lt (face p).isLinear _) hHull
    exact lt_irrefl _ bad
  · intro a ha
    change a ∈ Finset.univ.map j at ha
    obtain ⟨p,-,rfl⟩ := (Finset.mem_map (f := j) (s := Finset.univ)).mp ha
    obtain ⟨T,hT,hN⟩ := nb p
    have sub : T.map j ⊆ A.filter (fun w => dist (j p) w = 1) := by
      intro w hw
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩, ?_⟩
      exact hN q hq
    simpa only [Finset.card_map,hT] using Finset.card_le_card sub

/-- Transport the sites and their strict functionals to the plane. Unit edges
survive the isometry, and no sites coalesce because each is strictly exposed. -/
theorem hull_witness {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (hb : ∀ e, barF z e = 0) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ a ∈ A, 4 ≤ (A.filter fun w => dist a w = 1).card := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let f (p : Idx) : ℝ² := e (point z p)
  let face (p : Idx) : ℝ² →ₗ[ℝ] ℝ := (orbitFace p).comp e.symm.toLinearEquiv.toLinearMap
  have hface (p q) (h : q ≠ p) : face p (f q) < face p (f p) := by
    change orbitFace p (e.symm (e (point z q))) < orbitFace p (e.symm (e (point z p)))
    simpa only [LinearIsometryEquiv.symm_apply_apply] using orbitFace_strict hx p q h
  apply exposed_witness f face hface
  intro p
  obtain ⟨T,hT,hN⟩ := point_neighbors z hb p
  refine ⟨T,hT,fun q hq => ?_⟩
  change dist (e (point z p)) (e (point z q)) = 1
  rw [e.dist_map, hN q hq]

end
end E97Core
