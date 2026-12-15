import Submission.HN.Core
import Submission.HN.PlanarCover
import Submission.HN.PlanarDiameter

/-!
# Small covers near closed supports

The square covering obstruction and the compact diameter bound combine to rule out a
multiplicity-two approximation by open sets lying near finitely many small-component supports.
-/

open Set Metric Topology

namespace HN.Planar

/-- If connected pieces of each closed support in a square have a common distance bound `D`
strictly below the side length, every sufficiently close open cover by those supports
has a triple overlap. The covering members themselves need not be connected. -/
theorem exists_thickening_cover_triple {ι : Type*} [Finite ι] {o v : ℂ} {D : ℝ}
    (hv : v ≠ 0) (hD : D < ‖v‖) (F : ι → Set ℂ) (hF : ∀ i, IsClosed (F i))
    (hsmall : ∀ i, ∀ K ⊆ complexSquare o v ∩ F i, IsPreconnected K →
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ U : ι → Set (complexSquare o v),
      (∀ i, IsOpen (U i)) → (∀ x : complexSquare o v, ∃ i, x ∈ U i) →
      (∀ i, (Subtype.val : complexSquare o v → ℂ) '' U i ⊆ thickening ε (F i)) →
      ∃ x : complexSquare o v, ∃ i j k,
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ U i ∧ x ∈ U j ∧ x ∈ U k := by
  classical
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  choose r hr hconn using fun i =>
    exists_thickening_preconnected_diam_lt (isCompact_complexSquare o v) (hF i) hv' hD (hsmall i)
  -- Take a positive minimum, including a default radius in case the index type is empty.
  let R (i : Option ι) := i.elim 1 r
  let : Fintype (Option ι) := Fintype.ofFinite _
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ R Finset.univ_nonempty
  have hjpos : 0 < R j := by cases j <;> simp [R, hr]
  refine ⟨R j, hjpos, fun U ho hcover hnear => ?_⟩
  apply complexSquare_component_small_cover_triple hv U ho hcover
  intro i x _
  apply hconn i
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, thickening_mono (hj (some i) (Finset.mem_univ _)) _
      (hnear i (mem_image_of_mem _ (connectedComponentIn_subset _ _ hy)))⟩
  · exact isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn

end HN.Planar

namespace HN

open Planar

/-- On any square of side length greater than one, a continuous family of label coordinates
that stays sufficiently close to the closed supports of a dense-open painting must have
three positive coordinates somewhere, provided that some coordinate is positive everywhere. -/
theorem Paint.exists_thickening_tolerance_triple_positive (P : Paint) {o v : ℂ} (hside : 1 < ‖v‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : complexSquare o v → Label → ℝ, Continuous g →
      (∀ x, ∃ i, 0 < g x i) →
      (∀ x i, 0 < g x i → (x : ℂ) ∈ thickening ε (P.F i)) →
      ∃ x, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < g x i ∧ 0 < g x j ∧ 0 < g x k := by
  have hv : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hside)
  obtain ⟨ε, hε, hcover⟩ := exists_thickening_cover_triple hv hside P.F P.isClosed_F
    (fun i K hK hc x hx y hy => P.support_dist_le_one (i := i) hc
      (hK.trans inter_subset_right) hx hy)
  refine ⟨ε, hε, fun g hg hpos hnear => ?_⟩
  exact hcover (fun i => {x | 0 < g x i})
    (fun i => isOpen_lt continuous_const ((continuous_apply i).comp hg)) hpos
    (by rintro i _ ⟨x, hx, rfl⟩; exact hnear x i hx)

end HN
