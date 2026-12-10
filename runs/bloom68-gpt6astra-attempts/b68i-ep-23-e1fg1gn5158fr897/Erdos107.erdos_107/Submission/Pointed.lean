import Submission.Pointed.Normalize
import Submission.Pointed.Cup

/-! # Pointed-chart reduction for finite Erdős–Szekeres counterconfigurations

Every **nonempty** finite general-position plane set without a convex `n`-gon
admits a pointed chart with one fewer point, still in general position, with
distinct horizontal coordinates, still without a convex `n`-gon, and with every
cup of size at most `n - 2`.  The cups are `ErdosSzekeresLower.Cup` and polygons
use the actual `EuclideanGeometry.ConvexIndep` definition.

No sharp-threshold assertion, conjectural Erdős–Szekeres result, or upper-bound
module is imported or used.
-/
open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower

namespace ErdosSzekeresPointed
noncomputable section

/-- Pointed-chart reduction, in its hereditary cup-cardinality form. -/
theorem pointed_reduction (n : ℕ) (hn : 3 ≤ n) (P : Finset ℝ²)
    (hne : P.Nonempty) (hg : NonTrilinear (P : Set ℝ²))
    (hno : ¬ HasConvexNGon n P) :
    ∃ Q : Finset ℝ², Q.card + 1 = P.card ∧
      NonTrilinear (Q : Set ℝ²) ∧ DistinctX Q ∧ ¬ HasConvexNGon n Q ∧
      ∀ C ⊆ Q, Cup C → C.card ≤ n - 2 := by
  classical
  obtain ⟨R, hRcard, hroot, hpos, hRgp, hRno⟩ := exists_normalized hne hg hno
  let Y := R.erase 0
  have hYR : Y ⊆ R := Finset.erase_subset 0 R
  have hYpos : ∀ p ∈ Y, 0 < p 0 := by
    intro p hp
    exact hpos p (hYR hp) (Finset.mem_erase.mp hp).1
  have hYinj : Set.InjOn chart (Y : Set ℝ²) := chart_injOn.mono hYpos
  have hYgp : NonTrilinear (Y : Set ℝ²) :=
    Set.Triplewise.mono (Finset.coe_subset.mpr hYR) hRgp
  have hYno : ¬ HasConvexNGon n Y := by
    rintro ⟨S, hScard, hSY, hci⟩
    exact hRno ⟨S, hScard, hSY.trans (Finset.coe_subset.mpr hYR), hci⟩
  have hrootY : NonTrilinear (insert 0 Y : Set ℝ²) := by
    have he : insert (0 : ℝ²) Y = R := Finset.insert_erase hroot
    simpa only [← Finset.coe_insert, he] using hRgp
  have hx := distinctX_chart hYpos hrootY
  refine ⟨Y.image chart, ?_, nonTrilinear_chart hYpos hYgp, hx,
    noConvexNGon_chart hYpos hYno, ?_⟩
  · rw [Finset.card_image_of_injOn hYinj, Finset.card_erase_add_one hroot, hRcard]
  · intro C hCY hcup
    obtain ⟨S, hSY, hSC⟩ := Finset.subset_image_iff.mp hCY
    have hSpos : ∀ p ∈ S, 0 < p 0 := fun p hp => hYpos p (hSY hp)
    have hSx : DistinctX (S.image chart) := by
      intro a ha b hb hab
      exact hx a (Finset.image_subset_image hSY ha) b
        (Finset.image_subset_image hSY hb) hab
    have hSconv : ConvexIndep (↑(insert (0 : ℝ²) S) : Set ℝ²) :=
      cup_insert_root_convex hSpos hSx (by simpa only [hSC] using hcup)
    have hsub : insert (0 : ℝ²) S ⊆ R :=
      Finset.insert_subset_iff.mpr ⟨hroot, hSY.trans hYR⟩
    have hlt := card_lt_of_noConvexNGon hRno hsub hSconv
    have hzero : (0 : ℝ²) ∉ S := by
      intro hz
      have := hSpos 0 hz
      simp at this
    have hCC : C.card = S.card := by
      rw [← hSC]
      exact Finset.card_image_of_injOn (hYinj.mono (Finset.coe_subset.mpr hSY))
    rw [Finset.card_insert_of_notMem hzero] at hlt
    omega

/-- The same reduction stated as absence of an `(n-1)`-cup, with subtraction cardinality. -/
theorem pointed_reduction_no_cup (n : ℕ) (hn : 3 ≤ n) (P : Finset ℝ²)
    (hne : P.Nonempty) (hg : NonTrilinear (P : Set ℝ²))
    (hno : ¬ HasConvexNGon n P) :
    ∃ Q : Finset ℝ², Q.card = P.card - 1 ∧
      NonTrilinear (Q : Set ℝ²) ∧ DistinctX Q ∧ ¬ HasConvexNGon n Q ∧
      ¬ ∃ C ⊆ Q, C.card = n - 1 ∧ Cup C := by
  obtain ⟨Q, hcard, hgp, hx, hnoQ, hcups⟩ := pointed_reduction n hn P hne hg hno
  refine ⟨Q, by omega, hgp, hx, hnoQ, ?_⟩
  rintro ⟨C, hCQ, hCcard, hcup⟩
  have := hcups C hCQ hcup
  omega

end
end ErdosSzekeresPointed
