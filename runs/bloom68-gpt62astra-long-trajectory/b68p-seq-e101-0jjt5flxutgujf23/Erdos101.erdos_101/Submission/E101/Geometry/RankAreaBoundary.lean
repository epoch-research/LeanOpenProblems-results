import Submission.E101.Geometry.RankAreaBasic

/-!
# Boundaries and finite physical-area accounts

Only the *interiors* of the rank rectangles need to be disjoint. At a tied
height a meeting can have many addresses. A point strictly inside both bands,
however, has **all** its addresses strictly between the respective endpoints.
The exceptional boundaries have zero product Lebesgue measure, by their vertical
sections, not by an area formula for the rank-to-physical map.
-/

namespace E101.WireBank
noncomputable section
open Set MeasureTheory

variable {n m : ℕ} {lo hi lo' hi' : ℝ} (P : WireBank n lo hi) (Q : WireBank m lo' hi')
variable (gap : hi < lo')

/-- The physical interior uses strict height inequalities, including at ties. -/
theorem interior_rankBand (u v : ℝ) : interior (P.rankBand u v) =
    {z | z.2 ∈ Ioo (P.realY u z.1) (P.realY v z.1)} := by
  apply Subset.antisymm
  · intro z hz
    have hf : Continuous (Prod.mk z.1 : ℝ → ℝ × ℝ) := Continuous.prodMk_right _
    have h := preimage_interior_subset_interior_preimage (t := P.rankBand u v) hf
      (a := z.2) hz
    change z.2 ∈ interior (Icc (P.realY u z.1) (P.realY v z.1)) at h
    rwa [interior_Icc] at h
  · exact interior_maximal (fun _ h => ⟨h.1.le, h.2.le⟩)
      ((isOpen_lt ((P.continuous_realY_time u).comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd ((P.continuous_realY_time v).comp continuous_fst)))

theorem mem_interior_rankImage_iff (R : RankRect) (z : ℝ × ℝ) :
    z ∈ interior (P.rankImage Q gap R) ↔
      z.2 ∈ Ioo (P.realY R.xLo z.1) (P.realY R.xHi z.1) ∧
      z.2 ∈ Ioo (Q.realY R.yLo z.1) (Q.realY R.yHi z.1) := by
  rw [rankImage_eq_inter, interior_inter, interior_rankBand, interior_rankBand]
  rfl

/-- A single boundary quantile is a closed graph with singleton vertical sections. -/
theorem volume_rankBand_self (u : ℝ) : volume (P.rankBand u u) = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null (P.isClosed_rankBand u u).measurableSet]
  apply Filter.Eventually.of_forall
  intro t
  change volume (Icc (P.realY u t) (P.realY u t)) = 0
  simp

theorem frontier_rankBand_subset (u v : ℝ) : frontier (P.rankBand u v) ⊆
    P.rankBand u u ∪ P.rankBand v v := by
  rw [(P.isClosed_rankBand u v).frontier_eq, interior_rankBand]
  rintro z ⟨⟨hl, hu⟩, hn⟩
  rcases hl.eq_or_lt with he | hs
  · exact Or.inl ⟨hl, he.ge⟩
  · exact Or.inr ⟨le_of_not_gt (fun h => hn ⟨hs, h⟩), hu⟩

theorem volume_frontier_rankBand (u v : ℝ) : volume (frontier (P.rankBand u v)) = 0 :=
  measure_mono_null (P.frontier_rankBand_subset u v)
    (measure_union_null (P.volume_rankBand_self _) (P.volume_rankBand_self _))

theorem volume_frontier_rankImage (R : RankRect) : volume (frontier (P.rankImage Q gap R)) = 0 := by
  rw [rankImage_eq_inter]
  exact measure_mono_null (frontier_inter_subset _ _) (measure_union_null
    (measure_mono_null inter_subset_left (P.volume_frontier_rankBand _ _))
    (measure_mono_null inter_subset_right (Q.volume_frontier_rankBand _ _)))

/-- The image of a rank edge is compact like every `rankImage` and has zero area. -/
theorem volume_rankImage_of_flat (R : RankRect) (h : R.xLo = R.xHi ∨ R.yLo = R.yHi) :
    volume (P.rankImage Q gap R) = 0 := by
  rw [rankImage_eq_inter]
  rcases h with h | h
  · rw [h]; exact measure_mono_null inter_subset_left (P.volume_rankBand_self _)
  · rw [h]; exact measure_mono_null inter_subset_right (Q.volume_rankBand_self _)

/-- **Every** preimage of a physical interior point is in the rank interior. The
    converse can fail, for example for repeated wires. -/
theorem mem_interior_carrier_of_meetPoint_mem_interior (R : RankRect) {r : ℝ × ℝ}
    (hr : P.meetPoint Q gap r ∈ interior (P.rankImage Q gap R)) : r ∈ interior R.carrier := by
  have h := (P.mem_interior_rankImage_iff Q gap R _).mp hr
  obtain ⟨hP, hQ⟩ := (P.meetPoint_eq_iff Q gap r _).mp rfl
  rw [R.interior_carrier]
  exact ⟨⟨(P.monotone_realY _).reflect_lt (h.1.1.trans_eq hP.symm),
    (P.monotone_realY _).reflect_lt (hP.trans_lt h.1.2)⟩,
    ⟨(Q.monotone_realY _).reflect_lt (h.2.1.trans_eq hQ.symm),
    (Q.monotone_realY _).reflect_lt (hQ.trans_lt h.2.2)⟩⟩

theorem disjoint_interior_rankImage {R S : RankRect}
    (hd : Disjoint (interior R.carrier) (interior S.carrier)) :
    Disjoint (interior (P.rankImage Q gap R)) (interior (P.rankImage Q gap S)) := by
  apply disjoint_left.mpr
  intro z hR hS
  obtain ⟨r, _, rfl⟩ := (interior_subset hR : z ∈ P.meetPoint Q gap '' R.carrier)
  exact disjoint_left.mp hd (P.mem_interior_carrier_of_meetPoint_mem_interior Q gap R hR)
    (P.mem_interior_carrier_of_meetPoint_mem_interior Q gap S hS)

/-- Closed rectangles with disjoint interiors may share closed edges (or tied
    quantiles), but their physical overlap always has Lebesgue area zero. -/
theorem aedisjoint_rankImage {R S : RankRect}
    (hd : Disjoint (interior R.carrier) (interior S.carrier)) :
    AEDisjoint volume (P.rankImage Q gap R) (P.rankImage Q gap S) :=
  (P.disjoint_interior_rankImage Q gap hd).aedisjoint.congr
    (interior_ae_eq_of_null_frontier (P.volume_frontier_rankImage Q gap R)).symm
    (interior_ae_eq_of_null_frontier (P.volume_frontier_rankImage Q gap S)).symm

/-- Pack any finite family of exposed *pieces* of rank rectangles into a common
    physical window. Only the pieces, not the entire images, need to lie in it.
    Nothing requires the ranks to be integer, the side lengths equal, or the
    collection to cover its parent. -/
theorem sum_area_exposed_le {ι : Type*} (F : Finset ι) (R : ι → RankRect)
    (hd : (F : Set ι).PairwiseDisjoint fun i => interior (R i).carrier)
    (E : ι → Set (ℝ × ℝ)) (hE : ∀ i ∈ F, NullMeasurableSet (E i) volume)
    (hin : ∀ i ∈ F, E i ⊆ P.rankImage Q gap (R i))
    {W : Set (ℝ × ℝ)} (hw : ∀ i ∈ F, E i ⊆ W) (hfin : volume W ≠ ⊤) :
    ∑ i ∈ F, volume.real (E i) ≤ volume.real W := by
  have hd' : (F : Set ι).Pairwise (fun i j => AEDisjoint volume (E i) (E j)) :=
    fun i hi j hj hij => (P.aedisjoint_rankImage Q gap (hd hi hj hij)).mono (hin i hi) (hin j hj)
  rw [← measureReal_biUnion_finset₀ hd' hE (fun i hi => measure_ne_top_of_subset (hw i hi) hfin)]
  exact measureReal_mono (iUnion₂_subset hw) hfin

/-- Full-image version in a parent rank rectangle, directly in real area units. -/
theorem sum_area_rankImage_le {ι : Type*} (F : Finset ι) (R : ι → RankRect)
    (hd : (F : Set ι).PairwiseDisjoint fun i => interior (R i).carrier)
    (S : RankRect) (hin : ∀ i ∈ F, (R i).carrier ⊆ S.carrier) :
    ∑ i ∈ F, volume.real (P.rankImage Q gap (R i)) ≤ volume.real (P.rankImage Q gap S) :=
  P.sum_area_exposed_le Q gap F R hd _
    (fun i _ => (P.measurableSet_rankImage Q gap (R i)).nullMeasurableSet) (fun _ _ => Subset.rfl)
    (fun i hi => image_mono (hin i hi)) (P.volume_rankImage_lt_top Q gap S).ne

end
end E101.WireBank
