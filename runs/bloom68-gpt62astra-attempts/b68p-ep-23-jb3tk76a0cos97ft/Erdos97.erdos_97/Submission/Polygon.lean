import Submission.Bounds
import Submission.Expose
import Submission.Rows

/-!
# The planar counterexample

The coordinates in `Coords` are written as complex numbers to take advantage of
threefold rotation and multiplication by a common factor. Here we take their real
orthonormal coordinates. The strict supports give both injectivity and convex
independence, while the exact squared-distance rows supply the witnesses.
-/

open EuclideanGeometry

namespace E97Cert
noncomputable section

def planeVertex (i : Fin 672) : ℝ² := Complex.orthonormalBasisOneI.repr (vertex i)

theorem strictlyExposed (i : Fin 672) : ∃ L : ℝ² →ₗ[ℝ] ℝ,
    ∀ j, j ≠ i → L (planeVertex j) < L (planeVertex i) := by
  obtain ⟨a, b, h⟩ := exposes gridBound i i.isLt
  let l : ℂ →ₗ[ℝ] ℝ := a • Complex.reLm + b • Complex.imLm
  refine ⟨l.comp (Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toLinearMap), ?_⟩
  intro j hj
  change l (Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr _)) <
    l (Complex.orthonormalBasisOneI.repr.symm (Complex.orthonormalBasisOneI.repr _))
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (show l (vertex j) < l (vertex i) from h j j.isLt (fun hv => hj (Fin.ext hv)))

theorem planeVertex_injective : Function.Injective planeVertex := by
  intro i j hij
  by_contra hne
  obtain ⟨l, hl⟩ := strictlyExposed j
  exact (hl i hne).ne (congrArg l hij)

def pointEmb : Fin 672 ↪ ℝ² := ⟨planeVertex, planeVertex_injective⟩
def polygon : Finset ℝ² := Finset.univ.map pointEmb

theorem planeVertex_mem (i : Fin 672) : planeVertex i ∈ polygon :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem polygon_nonempty : polygon.Nonempty := ⟨_, planeVertex_mem 0⟩

theorem polygon_card : polygon.card = 672 := by simp [polygon]

theorem polygon_convexIndep : ConvexIndep (polygon : Set ℝ²) := by
  intro p hp hm
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (show p ∈ polygon from hp)
  obtain ⟨l, hl⟩ := strictlyExposed i
  have hs : (polygon : Set ℝ²) \ {pointEmb i} ⊆ {z | l z < l (pointEmb i)} := by
    rintro z ⟨hz, hne⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (show z ∈ polygon from hz)
    exact hl j (fun e => hne (congrArg pointEmb e))
  exact (lt_irrefl (l (pointEmb i)))
    (convexHull_min hs (convex_halfSpace_lt l.isLinear _) hm)

theorem polygon_row (p : ℝ²) (hp : p ∈ polygon) :
    ∃ r : ℝ, 0 < r ∧ 4 ≤ (polygon.filter fun q => dist p q = r).card := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (show p ∈ polygon from hp)
  obtain ⟨t, hne, hq⟩ := quartet i
  refine ⟨dist (planeVertex i) (planeVertex (t 0)), dist_pos.mpr ?_, ?_⟩
  · exact fun e => hne 0 (planeVertex_injective e.symm)
  · have hs : Finset.univ.map (t.trans pointEmb) ⊆
        polygon.filter (fun q => dist (pointEmb i) q = dist (planeVertex i) (planeVertex (t 0))) := by
      intro q h
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
      refine Finset.mem_filter.mpr ⟨planeVertex_mem (t j), ?_⟩
      change dist (Complex.orthonormalBasisOneI.repr _) (Complex.orthonormalBasisOneI.repr _) =
        dist (Complex.orthonormalBasisOneI.repr _) (Complex.orthonormalBasisOneI.repr _)
      simp only [LinearIsometryEquiv.dist_map, Complex.dist_eq]
      have e := hq j
      simpa only [← Complex.sq_norm, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (norm_nonneg _)] using e
    simpa using Finset.card_le_card hs

end
end E97Cert
