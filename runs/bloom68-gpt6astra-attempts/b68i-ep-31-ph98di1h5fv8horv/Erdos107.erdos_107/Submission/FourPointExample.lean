import Submission.GeometryReduction

/-!
# A sharp four-point lower-bound example

The three points (0,0), (3,0), (0,3) and their barycenter (1,1)
are in general position but do not form a convex quadrilateral.
-/

open EuclideanGeometry

namespace Erdos107.Geometry

private def fourPoint (i : Fin 4) : ℝ² :=
  if i = 0 then WithLp.toLp 2 ![0, 0]
  else if i = 1 then WithLp.toLp 2 ![3, 0]
  else if i = 2 then WithLp.toLp 2 ![0, 3]
  else WithLp.toLp 2 ![1, 1]

private lemma fourPoint_injective : Function.Injective fourPoint := by
  intro i j hij
  have h0 := congrArg (fun p : ℝ² ↦ p 0) hij
  have h1 := congrArg (fun p : ℝ² ↦ p 1) hij
  fin_cases i <;> fin_cases j <;> norm_num [fourPoint, Fin.ext_iff] at *

private lemma determinant_zero_of_collinear {a b c : ℝ²}
    (hc : Collinear ℝ ({a, b, c} : Set ℝ²)) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show a ∈ ({a, b, c} : Set ℝ²) by simp)).mp hc
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  change (r * v 0 + a 0 - a 0) * (s * v 1 + a 1 - a 1) -
    (r * v 1 + a 1 - a 1) * (s * v 0 + a 0 - a 0) = 0
  ring

private lemma fourPoint_general : NonTrilinear (Set.range fourPoint) := by
  rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ z ⟨k, rfl⟩ hxy hyz hxz hc
  have hd := determinant_zero_of_collinear hc
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [fourPoint, Fin.ext_iff] at *

private lemma fourPoint_barycenter :
    fourPoint 3 ∈ convexHull ℝ ({fourPoint 0, fourPoint 1, fourPoint 2} : Set ℝ²) := by
  let S : Set ℝ² := {fourPoint 0, fourPoint 1, fourPoint 2}
  have ha : fourPoint 0 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have hb : fourPoint 1 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have hc : fourPoint 2 ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
  have hbc : (1 / 2 : ℝ) • fourPoint 1 + (1 / 2 : ℝ) • fourPoint 2 ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) hb hc (by norm_num) (by norm_num) (by norm_num)
  have hd : (1 / 3 : ℝ) • fourPoint 0 + (2 / 3 : ℝ) •
      ((1 / 2 : ℝ) • fourPoint 1 + (1 / 2 : ℝ) • fourPoint 2) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) ha hbc (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 3 : ℝ) • fourPoint 0 + (2 / 3 : ℝ) •
      ((1 / 2 : ℝ) • fourPoint 1 + (1 / 2 : ℝ) • fourPoint 2) = fourPoint 3 := by
    ext i
    fin_cases i <;> norm_num [fourPoint, Fin.ext_iff]
  rwa [heq] at hd

/-- Four points in general position without a convex quadrilateral. -/
theorem four_point_counterexample : ∃ pts : Finset ℝ²,
    pts.card = 4 ∧ NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon 4 pts := by
  classical
  let pts : Finset ℝ² := Finset.univ.image fourPoint
  have hcard : pts.card = 4 := by
    simp [pts, Finset.card_image_of_injective _ fourPoint_injective]
  have hset : (pts : Set ℝ²) = Set.range fourPoint := by simp [pts]
  refine ⟨pts, hcard, hset ▸ fourPoint_general, ?_⟩
  rintro ⟨s, hs, hsub, hc⟩
  have heq : s = pts := Finset.eq_of_subset_of_card_le (by simpa using hsub) (by omega)
  subst s
  apply hc (fourPoint 3) (by simp [pts])
  apply convexHull_mono ?_ fourPoint_barycenter
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  all_goals
    constructor
    · simp [pts]
    · simp only [Set.mem_singleton_iff]
      exact fourPoint_injective.ne (by decide)

end Erdos107.Geometry
