import Submission.HN.ResearchDense4.CrossingSquare
import Submission.HN.ResearchDense4.CrossingCompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UrysohnsLemma


namespace HN4.Crossing
open Set Metric
open scoped unitInterval Topology


theorem crosses_inter_of_closed_cover {P Q : Set Square} (hP : IsClosed P) (hQ : IsClosed Q)
    (hc : ∀ x, x ∈ P ∨ x ∈ Q) (hl : leftSide ⊆ P) (hr : rightSide ⊆ Q) :
    Crosses (P ∩ Q) bottomSide topSide := by
  by_contra h
  obtain ⟨A, B, hA, hB, hab, hd, ha, hb⟩ := closed_partition_of_not_crosses
    (hP.inter hQ).isCompact isClosed_bottomSide isClosed_topSide h
  have hd' : Disjoint (A ∪ bottomSide) (B ∪ topSide) := by
    apply disjoint_left.mpr
    rintro x (hx|hx) (hy|hy)
    · exact disjoint_left.mp hd hx hy
    · exact disjoint_left.mp ha hx hy
    · exact disjoint_left.mp hb hy hx
    · exact zero_ne_one ((show x.2 = 0 from hx).symm.trans (show x.2 = 1 from hy))
  obtain ⟨g, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    (hA.union isClosed_bottomSide) (hB.union isClosed_topSide) hd'
  let f := fun x => infDist x P - infDist x Q
  obtain ⟨x, hfx, hgx⟩ := poincare_miranda f (fun x => g x - 1/2)
    ((continuous_infDist_pt P).sub (continuous_infDist_pt Q)) (g.continuous.sub continuous_const)
    (fun x hx => by simp [f, infDist_zero_of_mem (hl hx), infDist_nonneg])
    (fun x hx => by simp [f, infDist_zero_of_mem (hr hx), infDist_nonneg])
    (fun x hx => by rw [show g x = 0 from h0 (Or.inr hx)]; norm_num)
    (fun x hx => by rw [show g x = 1 from h1 (Or.inr hx)]; norm_num)
  have hdist := sub_eq_zero.mp hfx
  have hp : P.Nonempty := ⟨(0, 0), hl rfl⟩
  have hq : Q.Nonempty := ⟨(1, 0), hr rfl⟩
  have hx : x ∈ P ∩ Q := by
    rcases hc x with hx | hx
    · exact ⟨hx, (hQ.mem_iff_infDist_zero hq).mpr (hdist.symm.trans (infDist_zero_of_mem hx))⟩
    · exact ⟨(hP.mem_iff_infDist_zero hp).mpr (hdist.trans (infDist_zero_of_mem hx)), hx⟩
  rw [← hab] at hx
  rcases hx with hx | hx
  · rw [show g x = 0 from h0 (Or.inl hx)] at hgx
    norm_num at hgx
  · rw [show g x = 1 from h1 (Or.inl hx)] at hgx
    norm_num at hgx


def HorizontalPath (U : Set Square) : Prop :=
  ∃ x ∈ leftSide, ∃ y ∈ rightSide, JoinedIn U x y


theorem closed_crossing_or_path {A : Set Square} (hA : IsClosed A) :
    Crosses A bottomSide topSide ∨ HorizontalPath Aᶜ := by
  classical
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1 : Convex ℝ _).locallyPathConnectedSpace
  by_cases h : HorizontalPath Aᶜ
  · exact Or.inr h
  left
  let L : Set Square := {x | ∃ a ∈ leftSide, JoinedIn Aᶜ a x}
  let R : Set Square := Aᶜ \ L
  have hopL : IsOpen L := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨a, ha, hax⟩
    apply Filter.mem_of_superset ((hA.isOpen_compl.pathComponentIn a).mem_nhds hax)
    exact fun y hy => ⟨a, ha, hy⟩
  have hopR : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hnx⟩
    apply Filter.mem_of_superset ((hA.isOpen_compl.pathComponentIn x).mem_nhds
      (mem_pathComponentIn_self hx))
    intro y hy
    refine ⟨pathComponentIn_subset hy, ?_⟩
    rintro ⟨a, ha, hay⟩
    exact hnx ⟨a, ha, hay.trans (JoinedIn.symm hy)⟩
  apply Crosses.mono (carrier := Rᶜ ∩ Lᶜ) (crosses_inter_of_closed_cover hopR.isClosed_compl
    hopL.isClosed_compl (fun x => by by_cases hx : x ∈ L; exact Or.inl (fun hr => hr.2 hx); exact Or.inr hx)
    (fun x hx hr => hr.2 ⟨x, hx, JoinedIn.refl hr.1⟩)
    (by rintro y hy ⟨a, ha, hay⟩; exact h ⟨a, ha, y, hy, hay⟩))
  intro x hx
  by_contra hx'
  exact hx.1 ⟨hx', hx.2⟩


theorem rectangle_crossing {Y : Type*} [TopologicalSpace Y] (e : Square → Y) (he : Continuous e)
    (A : Set Y) (hA : IsClosed (e ⁻¹' A)) :
    Crosses (range e ∩ A) (e '' bottomSide) (e '' topSide) ∨
      ∃ l ∈ e '' leftSide, ∃ r ∈ e '' rightSide, JoinedIn (range e \ A) l r := by
  rcases closed_crossing_or_path hA with ⟨K,hk,hcon,hsub,⟨x,hx,hx'⟩,y,hy,hy'⟩ | ⟨x,hx,y,hy,hxy⟩
  · exact Or.inl ⟨e '' K, hk.image he, hcon.image _ he.continuousOn,
      subset_inter (image_subset_range ..) (image_subset_iff.mpr hsub),
      ⟨e x, mem_image_of_mem _ hx, mem_image_of_mem _ hx'⟩,
      ⟨e y, mem_image_of_mem _ hy, mem_image_of_mem _ hy'⟩⟩
  · refine Or.inr ⟨e x,mem_image_of_mem _ hx,e y,mem_image_of_mem _ hy,(hxy.map he).mono ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨mem_range_self z,hz⟩

end HN4.Crossing
