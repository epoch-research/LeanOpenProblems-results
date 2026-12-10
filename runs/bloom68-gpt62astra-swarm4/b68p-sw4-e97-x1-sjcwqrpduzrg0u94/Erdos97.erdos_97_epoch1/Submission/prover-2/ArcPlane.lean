import Submission.ArcMetric
import Submission.ArcFlip
import Submission.ArcDigits
import Submission.ArcSeed

/-!
# The unit-distance realization in the Euclidean plane

Each state gives a point in polar coordinates. Distinct states are allowed to have the
same image, but this cannot happen when their types differ. Strict radial support gives
convex independence and preserves the four distinct neighbors at every marked state.
-/

namespace Arc97
open EuclideanGeometry Real

noncomputable section

private def polar (r a : ℝ) : ℝ² := !₂[r * cos a, r * sin a]

private def radial (a : ℝ) : ℝ² →ₗ[ℝ] ℝ :=
  (cos a) • (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).toLinearMap +
    (sin a) • (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).toLinearMap

private theorem radial_polar (r a b : ℝ) : radial a (polar r b) = r * cos (b-a) := by
  change cos a * (r * cos b) + sin a * (r * sin b) = _
  rw [cos_sub]; ring

private theorem radial_self (r a : ℝ) : radial a (polar r a) = r := by simp [radial_polar]

private theorem dist_polar_sq (r s a b : ℝ) : dist (polar r a) (polar s b) ^ 2 =
    r^2 + s^2 - 2*r*s*cos (b-a) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, cos_sub]
  change (r * cos a - s * cos b)^2 + (r * sin a - s * sin b)^2 = _
  linear_combination r^2 * sin_sq_add_cos_sq a + s^2 * sin_sq_add_cos_sq b

private def point {S V E : Type} {G : Base V E} {D : Deco S G} (M : Metric D) (s : S) : ℝ² :=
  polar (M.r (D.typ s)) (M.ang s)

private theorem typ_of_point_eq {S V E : Type} {G : Base V E} {D : Deco S G} (M : Metric D)
    {s z : S} (he : point M s = point M z) : D.typ s = D.typ z := by
  by_contra hn
  have hl := M.exposed s z hn
  have he' := congrArg (radial (M.ang s)) he
  simp only [point, radial_self, radial_polar] at he'
  linarith

private theorem point_separates {S V E : Type} {G : Base V E} {D : Deco S G} (M : Metric D)
    {s z : S} (hn : point M s ≠ point M z) : radial (M.ang s) (point M z) < M.r (D.typ s) := by
  rw [point, radial_polar]
  by_cases h : D.typ s = D.typ z
  · have hdist := sq_pos_of_pos (dist_pos.mpr hn)
    simp only [point, dist_polar_sq, h] at hdist
    rw [h]
    apply lt_of_mul_lt_mul_left (a := M.r (D.typ z)) _ (M.pos _).le
    linarith only [hdist]
  · exact M.exposed s z h

private theorem dist_of_move {S V E : Type} {G : Base V E} {D : Deco S G} (M : Metric D)
    {s z : S} {e : E} (h : D.Move s z e) : dist (point M s) (point M z) = 1 := by
  have hd : dist (point M s) (point M z) ^ 2 = 1 := (dist_polar_sq ..).trans (M.unitDist s z e h)
  nlinarith [dist_nonneg (x := point M s) (y := point M z)]

/-- The finite image, with support and unit-neighbor bounds in the ambient plane. -/
theorem exists_unit_four : ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
    ∀ p ∈ A, 4 ≤ (A.filter fun q ↦ dist p q = 1).card := by
  classical
  obtain ⟨V, E, fv, fe, G, ⟨seed⟩, ⟨digits⟩⟩ := baseExists
  let _ := fv
  let _ := fe
  obtain ⟨S, fs, ⟨L⟩⟩ := liftOf seed
  let _ := fs
  let M : Metric L.toDeco := metricOf (shapeOf digits) L.toDeco
  let A := Finset.univ.image (point M)
  have mem (s : S) : point M s ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨A, ⟨_, mem L.start⟩, ?_, ?_⟩
  · intro p hp hHull
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hp
    let ℓ := radial (M.ang s)
    have inside : (A : Set ℝ²) \ {point M s} ⊆ {q | ℓ q < M.r (L.typ s)} := by
      rintro q ⟨hq, hne⟩
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hq
      exact point_separates M (Ne.symm (Set.notMem_singleton_iff.mp hne))
    have h := convexHull_min inside (convex_halfSpace_lt ℓ.isLinear _) hHull
    change radial (M.ang s) (polar (M.r (L.typ s)) (M.ang s)) < M.r (L.typ s) at h
    simp only [radial_self, lt_self_iff_false] at h
  · intro p hp
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨f, hi, hm⟩ := L.closedMoves s
    have hdist (i : Fin 4) : dist (point M s) (point M (f i)) = 1 := by
      obtain ⟨e, h|h⟩ := hm i
      · exact dist_of_move M h
      · rw [dist_comm]; exact dist_of_move M h
    have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 4)))
      (t := A.filter fun q ↦ dist (point M s) q = 1) (fun i => point M (f i))
      (fun i _ => Finset.mem_filter.mpr ⟨mem _, hdist i⟩)
      (fun i _ j _ hij => hi (typ_of_point_eq M hij))
    simpa using hcard

end

end Arc97
