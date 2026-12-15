import Submission.HN.PairCutProjection
import Submission.HN.PairCutMenu
import Submission.HN.PlanarNonseparation
import Submission.HN.PlanarCompact

/-! # Simultaneous deletion of the root pair cuts

Near a fixed root the finite union of its deleted pair loci is relatively
closed and totally disconnected. Planar nonseparation turns this into graph
connectivity: a label cut with no surviving crossing would separate the
complement of that union into two nonempty closed pieces.
-/

open Set Metric

namespace HN.Rim

/-- The simultaneous obstacle consisting of all pair loci cut out at the root. -/
def rootPairObstacles (P : Paint) (p : ℂ) : Set ℂ :=
  ⋃ E : rootMenu P p, supportMeet P E

@[simp] theorem mem_rootPairObstacles (P : Paint) {p x : ℂ} :
    x ∈ rootPairObstacles P p ↔ ∃ E ∈ rootMenu P p, E ⊆ P.labels x := by
  simp only [rootPairObstacles, mem_iUnion, mem_supportMeet, Subtype.exists]; tauto

theorem isClosed_rootPairObstacles (P : Paint) (p : ℂ) : IsClosed (rootPairObstacles P p) :=
  isClosed_iUnion_of_finite fun E ↦ isClosed_supportMeet P E

/-- Each menu type admits a zero-dimensional window at the root. -/
theorem rootMenu_totallyDisconnected (P : Paint) {p : ℂ} {E : Finset Label}
    (hE : E ∈ rootMenu P p) : ∃ r > 0, IsTotallyDisconnected (ball p r ∩ supportMeet P E) := by
  obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp hE.1
  rw [supportMeet_pair]
  exact rootPair_totallyDisconnected P hE

/-- There is a single ceiling ball on which the entire obstacle is totally disconnected. -/
theorem rootPairObstacles_window (P : Paint) (p : ℂ) :
    ∃ r > 0, (∀ x ∈ ball p r, P.labels x ⊆ P.labels p) ∧
      IsTotallyDisconnected (ball p r ∩ rootPairObstacles P p) := by
  classical
  have hex (E : rootMenu P p) := rootMenu_totallyDisconnected P E.property
  choose ρ hρ hTD using hex
  let V := {x : ℂ | P.labels x ⊆ P.labels p} ∩ ⋂ E : rootMenu P p, ball p (ρ E)
  have hV : IsOpen V := (isOpen_ceilingLocus P _).inter (isOpen_iInter_of_finite fun _ ↦ isOpen_ball)
  have hp : p ∈ V := ⟨Finset.Subset.refl _, mem_iInter.mpr fun E ↦ mem_ball_self (hρ E)⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV p hp
  let B := closedBall p (r / 2)
  have hB : B ⊆ V := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hS : IsTotallyDisconnected (⋃ E : rootMenu P p, B ∩ supportMeet P E) := by
    apply Planar.isTotallyDisconnected_iUnion_finite
    · exact fun E ↦ isClosed_closedBall.inter (isClosed_supportMeet P E)
    · intro E T hT hc
      exact hTD E T (hT.trans fun _ hx ↦ ⟨mem_iInter.mp (hB hx.1).2 E, hx.2⟩) hc
  refine ⟨r / 2, half_pos hr, fun _ hx ↦ (hB (ball_subset_closedBall hx)).1, ?_⟩
  intro T hT hc
  refine hS T (hT.trans ?_) hc
  rintro x ⟨hx, hxZ⟩
  obtain ⟨E, hE, hxE⟩ := (mem_rootPairObstacles P).mp hxZ
  exact mem_iUnion.mpr ⟨⟨E, hE⟩, ball_subset_closedBall hx, (mem_supportMeet P E).mpr hxE⟩

private theorem clopen_basis_inter {O Z : Set ℂ} (hO : IsOpen O) (hZ : IsClosed Z)
    (hTD : IsTotallyDisconnected (O ∩ Z)) :
    TopologicalSpace.IsTopologicalBasis {U : Set ↥(O ∩ Z) | IsClopen U} := by
  have hLC : IsLocallyClosed (O ∩ Z) := ⟨O,Z,hO,hZ,rfl⟩
  have : LocallyCompactSpace ↥(O ∩ Z) := hLC.locallyCompactSpace
  have : TotallyDisconnectedSpace ↥(O ∩ Z) := totallyDisconnectedSpace_subtype_iff.mpr hTD
  exact loc_compact_Haus_tot_disc_of_zero_dim

/-- A single root pair cut is zero-dimensional in the clopen-basis sense as well. -/
theorem rootMenu_clopen_basis (P : Paint) {p : ℂ} {E : Finset Label} (hE : E ∈ rootMenu P p) :
    ∃ r > 0, TopologicalSpace.IsTopologicalBasis {U : Set ↥(ball p r ∩ supportMeet P E) | IsClopen U} := by
  obtain ⟨r,hr,hTD⟩ := rootMenu_totallyDisconnected P hE
  exact ⟨r,hr,clopen_basis_inter isOpen_ball (isClosed_supportMeet P E) hTD⟩

/-- The whole simultaneous cut has a relative clopen basis in a root window. -/
theorem rootPairObstacles_clopen_basis (P : Paint) (p : ℂ) :
    ∃ r > 0, TopologicalSpace.IsTopologicalBasis {U : Set ↥(ball p r ∩ rootPairObstacles P p) | IsClopen U} := by
  obtain ⟨r,hr,_,hTD⟩ := rootPairObstacles_window P p
  exact ⟨r,hr,clopen_basis_inter isOpen_ball (isClosed_rootPairObstacles P p) hTD⟩

/-- The local cut complement is path connected, with no restriction on the root palette. -/
theorem rootPairObstacles_pathConnected (P : Paint) (p : ℂ) :
    ∃ r > 0, (∀ x ∈ ball p r, P.labels x ⊆ P.labels p) ∧
      IsPathConnected (ball p r \ rootPairObstacles P p) := by
  obtain ⟨r, hr, hceil, htd⟩ := rootPairObstacles_window P p
  exact ⟨r, hr, hceil, Planar.isPathConnected_ball_diff_of_totallyDisconnected hr
    (isOpen_ball.sdiff (isClosed_rootPairObstacles P p)) htd⟩

private theorem mem_closed_support_union (P : Paint) (I : Finset Label) {x : ℂ} :
    x ∈ ⋃ i : I, P.F i ↔ ∃ i ∈ I, i ∈ P.labels x := by
  simp only [mem_iUnion, ← Paint.mem_labels, Subtype.exists]; tauto

/-- Two-guard reciprocity supplies the planar input to the surviving-graph cut condition. -/
theorem survivingConnected (P : Paint) (p : ℂ) : SurvivingConnected P p := by
  classical
  intro I hI hsub hJ
  by_contra! hcut
  let J := P.labels p \ I
  obtain ⟨r, hr, hceil, hpconn⟩ := rootPairObstacles_pathConnected P p
  let W := ball p r \ rootPairObstacles P p
  let A := ⋃ i : I, P.F i
  let B := ⋃ j : J, P.F j
  have hA : IsClosed A := isClosed_iUnion_of_finite fun i ↦ P.isClosed_F i
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j ↦ P.isClosed_F j
  have hcover : W ⊆ A ∪ B := by
    intro x hx
    obtain ⟨i, hi⟩ := P.labels_nonempty x
    by_cases hiI : i ∈ I
    · exact Or.inl ((mem_closed_support_union P I).2 ⟨i, hiI, hi⟩)
    · have hiJ : i ∈ J := Finset.mem_sdiff.mpr ⟨hceil x hx.1 hi, hiI⟩
      exact Or.inr ((mem_closed_support_union P J).2 ⟨i, hiJ, hi⟩)
  have hsep : W ∩ (A ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxW, hxA, hxB⟩
    obtain ⟨i, hiI, hi⟩ := (mem_closed_support_union P I).1 hxA
    obtain ⟨j, hjJ, hj⟩ := (mem_closed_support_union P J).1 hxB
    exact hxW.2 ((mem_rootPairObstacles P).2 ⟨{i,j}, hcut i hiI j hjJ,
      by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hi hj⟩)
  have hwitness {i : Label} (hi : i ∈ P.labels p) : ∃ x ∈ W, P.labels x = {i} := by
    obtain ⟨x, hx, hxi⟩ := _root_.mem_closure_iff.mp ((P.mem_labels _ _).mp hi)
      (ball p r) isOpen_ball (mem_ball_self hr)
    have hxl := P.labels_eq_singleton hxi
    refine ⟨x, ⟨hx, ?_⟩, hxl⟩
    intro hxZ
    obtain ⟨E, hE, hEx⟩ := (mem_rootPairObstacles P).1 hxZ
    have he := Finset.card_le_card hEx
    rw [hE.1, hxl, Finset.card_singleton] at he
    omega
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (IsPathConnected.isConnected hpconn).isPreconnected A B hA hB hcover hsep
    with hWA | hWB
  · obtain ⟨j, hj⟩ := hJ
    obtain ⟨x, hx, he⟩ := hwitness (Finset.mem_sdiff.mp hj).1
    obtain ⟨i, hi, hil⟩ := (mem_closed_support_union P I).1 (hWA hx)
    rw [he, Finset.mem_singleton] at hil
    exact (Finset.mem_sdiff.mp hj).2 (hil ▸ hi)
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨x, hx, he⟩ := hwitness (hsub hi)
    obtain ⟨j, hj, hjl⟩ := (mem_closed_support_union P J).1 (hWB hx)
    rw [he, Finset.mem_singleton] at hjl
    exact (Finset.mem_sdiff.mp hj).2 (hjl.symm ▸ hi)

end HN.Rim

namespace HN.Paint

/-- No point in a dense open painting supports all five labels. -/
theorem no_quintuple (P : Paint) (p : ℂ) : P.labels p ≠ Finset.univ :=
  Rim.no_quintuple P (Rim.survivingConnected P p)

theorem labels_card_le_four (P : Paint) (p : ℂ) : (P.labels p).card ≤ 4 := by
  have hs := Finset.ssubset_univ_iff.mpr (P.no_quintuple p)
  have hc : (P.labels p).card < 5 := by simpa using Finset.card_lt_card hs
  omega

theorem no_singleton_rootMenu (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4)
    {E : Finset Label} (hM : Rim.rootMenu P p = {E}) : False :=
  Rim.no_singleton_rootMenu_of_no_quintuple P hp (fun a ↦ P.no_quintuple (Rim.site p a)) hM

end HN.Paint
