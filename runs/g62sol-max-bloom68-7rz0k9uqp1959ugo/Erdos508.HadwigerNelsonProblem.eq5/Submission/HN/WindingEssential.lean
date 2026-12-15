import Submission.HN.WindingPatch

/-!
# Essential points detected by single-edge winding

The tests are on arbitrary loops. A small ball disjoint from the essential set
at its center has a zero test at every edge. On its cut complement, use a locally
adapted positive threshold (equal to the original threshold on the compact
frontier). The projected triangle has zero winding, hence an actual logarithm.
-/

open Set Metric Topology HN.PairCut HN.Rim
open scoped unitInterval

namespace HN.Winding

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The abelian tests used here are separate characters, each traversing only one
oriented edge. They are not asserted to detect arbitrary loops in the full graph. -/
def ZeroEdgeWinding (f : C(X,globalSkeleton)) : Prop :=
  ∀ (i j : Label) (hij : i ≠ j) (x : X) (γ : Path x x),
    winding (γ.map ((edgeCharacter i j hij).comp f).continuous) = 0

theorem ZeroEdgeWinding.comp {f : C(Y,globalSkeleton)} (h : ZeroEdgeWinding f) (g : C(X,Y)) :
    ZeroEdgeWinding (f.comp g) := by
  intro i j hij x γ
  exact h i j hij (g x) (γ.map g.continuous)

theorem ZeroEdgeWinding.of_homotopic {f g : C(X,globalSkeleton)} (h : ZeroEdgeWinding f)
    (H : f.Homotopic g) : ZeroEdgeWinding g := by
  intro i j hij x γ
  rw [← winding_map_eq_of_homotopic ((ContinuousMap.Homotopic.refl (edgeCharacter i j hij)).comp H) γ]
  exact h i j hij x γ

theorem zeroEdgeWinding_of_nullhomotopic {f : C(X,globalSkeleton)} (hf : f.Nullhomotopic) :
    ZeroEdgeWinding f := fun i j hij _ γ ↦
  winding_map_zero_of_nullhomotopic (hf.comp_right (edgeCharacter i j hij)) γ

/-- The restriction of the support map to a spatial window, still punctured at `T`. -/
def windowMap (P : Paint) (η : ℝ) (hη : 0 < η) (O : Set ℂ) :
    C(↥(O \ tripleSet P),globalSkeleton) := (supportMap P η hη).comp (incl (fun _ h ↦ h.2))

theorem windowMap_homotopic (P : Paint) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (O : Set ℂ) :
    (windowMap P η hη O).Homotopic (windowMap P δ hδ O) :=
  (supportMap_homotopic P hη hδ).comp (ContinuousMap.Homotopic.refl _)

theorem ZeroEdgeWinding.window_mono {P : Paint} {η : ℝ} {hη : 0 < η} {O V : Set ℂ}
    (h : ZeroEdgeWinding (windowMap P η hη O)) (hVO : V ⊆ O) :
    ZeroEdgeWinding (windowMap P η hη V) := h.comp (incl (fun _ hx ↦ ⟨hVO hx.1,hx.2⟩))

/-- Every ball about the point contains a loop with a nonzero single-edge test. -/
def essentialSet (P : Paint) : Set ℂ :=
  {p | ∀ r > 0, ¬ ZeroEdgeWinding (windowMap P 1 zero_lt_one (ball p r))}

theorem mem_essentialSet_iff (P : Paint) {p : ℂ} {η : ℝ} (hη : 0 < η) :
    p ∈ essentialSet P ↔ ∀ r > 0, ∃ (i j : Label) (hij : i ≠ j)
      (x : ↥(ball p r \ tripleSet P)) (γ : Path x x),
      winding (γ.map ((edgeCharacter i j hij).comp (windowMap P η hη (ball p r))).continuous) ≠ 0 := by
  classical
  have he (r : ℝ) : ZeroEdgeWinding (windowMap P 1 zero_lt_one (ball p r)) ↔
      ZeroEdgeWinding (windowMap P η hη (ball p r)) :=
    ⟨fun h ↦ h.of_homotopic (windowMap_homotopic P zero_lt_one hη _),
      fun h ↦ h.of_homotopic (windowMap_homotopic P hη zero_lt_one _)⟩
  change (∀ r > 0, ¬ZeroEdgeWinding (windowMap P 1 zero_lt_one (ball p r))) ↔ _
  refine forall_congr' fun r ↦ forall_congr' fun _ ↦ ?_
  rw [he r]
  simp only [ZeroEdgeWinding, not_forall]

theorem isClosed_essentialSet (P : Paint) : IsClosed (essentialSet P) := by
  apply isOpen_compl_iff.1
  refine Metric.isOpen_iff.2 fun p hp ↦ ?_
  change ¬ (∀ r > 0, ¬ ZeroEdgeWinding (windowMap P 1 zero_lt_one (ball p r))) at hp
  push Not at hp
  obtain ⟨r,hr,hz⟩ := hp
  refine ⟨r,hr,fun q hq hqe ↦ ?_⟩
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.1 isOpen_ball q hq
  exact hqe s hs (hz.window_mono hsub)

theorem essentialSet_subset_tripleSet (P : Paint) : essentialSet P ⊆ tripleSet P := by
  intro p hp
  by_contra hpt
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.1 (isClosed_tripleSet P).isOpen_compl p hpt
  have he : ball p r \ tripleSet P = ball p r := le_antisymm sdiff_subset fun _ hx ↦ ⟨hx,hsub hx⟩
  have : ContractibleSpace ↥(ball p r \ tripleSet P) := by
    rw [he]
    exact (convex_ball p r).contractibleSpace ⟨p,mem_ball_self hr⟩
  apply hp r hr
  apply zeroEdgeWinding_of_nullhomotopic
  simpa using (id_nullhomotopic ↥(ball p r \ tripleSet P)).comp_right (windowMap P 1 zero_lt_one (ball p r))

/-- The support family can be evaluated at a positive continuous threshold
chosen separately at every point of an open complement. -/
def variableSupportMap (P : Paint) {U : Set ℂ} (hU : U ⊆ (tripleSet P)ᶜ)
    (d : C(U,ℝ)) (hd : ∀ x, 0 < d x) : C(U,globalSkeleton) :=
  (supportFamily P).comp ((⟨fun x ↦ ⟨d x,hd x⟩, d.continuous.subtype_mk _⟩ :
    C(U,{η : ℝ // 0 < η})).prodMk (incl hU))

theorem variableSupportMap_homotopic (P : Paint) {U : Set ℂ} (hU : U ⊆ (tripleSet P)ᶜ)
    (d e : C(U,ℝ)) (hd : ∀ x, 0 < d x) (he : ∀ x, 0 < e x) :
    (variableSupportMap P hU d hd).Homotopic (variableSupportMap P hU e he) := by
  let F : I × U → {η : ℝ // 0 < η} := fun z ↦ ⟨AffineMap.lineMap (d z.2) (e z.2) (z.1 : ℝ),
    (convex_Ioi (0:ℝ)).segment_subset (hd z.2) (he z.2) (lineMap_mem_segment ℝ _ _ z.1.2)⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  refine ⟨⟨⟨fun z ↦ supportFamily P (F z,incl hU z.2),
    (supportFamily P).continuous.comp (hF.prodMk ((incl hU).continuous.comp continuous_snd))⟩, ?_, ?_⟩⟩
  · intro x
    have hf : F (0,x) = ⟨d x,hd x⟩ := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
    change supportFamily P (F (0,x),incl hU x) = supportFamily P (⟨d x,hd x⟩,incl hU x)
    rw [hf]
  · intro x
    have hf : F (1,x) = ⟨e x,he x⟩ := Subtype.ext (AffineMap.lineMap_apply_one _ _)
    change supportFamily P (F (1,x),incl hU x) = supportFamily P (⟨e x,he x⟩,incl hU x)
    rw [hf]

/-- Choose a map meeting the clearance tests on an entire (possibly noncompact)
complement, and equal to the fixed-threshold map on a specified compact set. -/
theorem exists_adapted_map (P : Paint) {U K : Set ℂ} (hU : U ⊆ (tripleSet P)ᶜ)
    (hK : IsCompact K) (hKU : K ⊆ U) (J : Set Label) (B : Set (Label × Label))
    (hJ : ∀ i ∉ J, ∀ x ∈ U, x ∉ P.F i)
    (hB : ∀ ij ∈ B, ∀ x ∈ U, x ∉ P.F ij.1 ∩ P.F ij.2) :
    ∃ δ > 0, ∀ (η : ℝ) (hη : 0 < η), η ≤ δ → ∃ f : C(U,globalSkeleton),
      ((supportMap P η hη).comp (incl hU)).Homotopic f ∧
      (∀ x : K, f (incl hKU x) = supportMap P η hη (incl (hKU.trans hU) x)) ∧
      (∀ x i, 0 < (f x).val i → i ∈ J) ∧
      (∀ x i j, (i,j) ∈ B → ¬ (0 < (f x).val i ∧ 0 < (f x).val j)) := by
  classical
  let d (i : Option (TestIndex J B)) : ℂ → ℝ := i.elim (fun _ ↦ 1) (clearanceTest P)
  have hd (i : Option (TestIndex J B)) : Continuous (d i) := by
    cases i with | none => exact continuous_const | some i => exact continuous_clearanceTest P i
  have hp (i : Option (TestIndex J B)) (x : ℂ) (hx : x ∈ U) : 0 < d i x := by
    cases i with
    | none => exact zero_lt_one
    | some i => exact clearanceTest_pos P (fun j hj ↦ hJ j hj x hx) (fun ij hij ↦ hB ij hij x hx) i
  obtain ⟨δ,hδ,_,hδd⟩ := exists_small_threshold hK d hd (fun i x hx ↦ hp i x (hKU hx))
  let s (x : ℂ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d i x)
  have hs : Continuous s := Continuous.finset_inf'_apply _ fun i _ ↦ hd i
  have hsp (x : U) : 0 < s x.val := (Finset.lt_inf'_iff _).2 (fun i _ ↦ hp i x.val x.2)
  have hsle (x : ℂ) (i : Option (TestIndex J B)) : s x ≤ d i x := Finset.inf'_le _ (Finset.mem_univ i)
  refine ⟨δ,hδ,fun η hη hle ↦ ?_⟩
  let e : C(U,ℝ) := ⟨fun x ↦ min η (s x.val), continuous_const.min (hs.comp continuous_subtype_val)⟩
  have he (x : U) : 0 < e x := lt_min hη (hsp x)
  let f := variableSupportMap P hU e he
  have ht (x : U) (i : Label) (hi : 0 < (f x).val i) : supportDist P i x.val < e x :=
    supportMap_dist_lt (P := P) (x := incl hU x) (i := i) (he x) hi
  refine ⟨f,variableSupportMap_homotopic P hU (.const _ η) e (fun _ ↦ hη) he,?_,?_,?_⟩
  · intro x
    have h : e (incl hKU x) = η := min_eq_left (hle.trans ((Finset.le_inf'_iff _ _).2
      (fun i _ ↦ hδd i x.val x.2)))
    change supportFamily P (⟨e (incl hKU x),he _⟩,incl (hKU.trans hU) x) =
      supportFamily P (⟨η,hη⟩,incl (hKU.trans hU) x)
    rw [show (⟨e (incl hKU x),he _⟩ : {η : ℝ // 0 < η}) = ⟨η,hη⟩ from Subtype.ext h]
  · intro x i hi
    by_contra h
    exact (not_lt_of_ge ((min_le_right η (s x.val)).trans (hsle x.val (some (Sum.inl ⟨i,h⟩))))) (ht x i hi)
  · rintro x i j hij ⟨hi,hj⟩
    exact (not_lt_of_ge ((min_le_right η (s x.val)).trans (hsle x.val (some (Sum.inr ⟨(i,j),hij⟩)))))
      (max_lt (ht x i hi) (ht x j hj))

/-- Under the local graph tests, zero edge winding gives a lift of the projected
triangle. The proof first folds a pendant edge, then changes the angular lengths. -/
theorem exists_triangle_lift_of_zeroEdgeWinding [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {P : Paint} {p : ℂ} (T : TriangleReduction P p) (f : C(X,globalSkeleton)) (hz : ZeroEdgeWinding f)
    (hceil : ∀ x i, 0 < (f x).val i → i ∈ P.labels p)
    (hcut : ∀ x i j, ({i,j} : Finset Label) ∈ rootMenu P p → ¬ (0 < (f x).val i ∧ 0 < (f x).val j)) :
    ∃ L : C(X,ℝ), quotient.comp L = triangleCircleMap.comp ((projectTriangle T.project).comp f) := by
  let a : Fin 3 := 0
  let b : Fin 3 := 1
  have hab : a ≠ b := by decide
  have het : T.embed a ≠ T.embed b := T.embed.injective.ne hab
  let f' := (projectTriangle T.project).comp f
  have h := hz.of_homotopic (homotopic_to_triangle_fold T f hceil hcut)
  have hh : ∀ (x : X) (γ : Path x x), winding (γ.map ((edgeCharacter a b hab).comp f').continuous) = 0 := by
    intro x γ
    have hg := h (T.embed a) (T.embed b) het x γ
    have he : (edgeCharacter (T.embed a) (T.embed b) het).comp ((includeTriangle T.embed).comp f') =
        (edgeCharacter a b hab).comp f' := by rw [← ContinuousMap.comp_assoc, edgeCharacter_includeTriangle]
    exact (congrArg (fun F : C(X,Torus) ↦ winding (γ.map F.continuous)) he).symm.trans hg
  apply exists_real_lift
  intro x γ
  rw [← winding_map_eq_of_homotopic (edgeCharacter_homotopic_triangleCircle.comp (ContinuousMap.Homotopic.refl f')) γ]
  exact hh x γ

/-- In a ball with zero edge winding, the entire root-cut complement is the
single domain of the real lift. Its restriction from a compact patch frontier
extends by Tietze; the edge fold is restored in a collar. -/
theorem exists_patchFill_of_zeroEdgeWinding (P : Paint) {p : ℂ} {r ε : ℝ} (hr : 0 < r) (hre : r ≤ ε)
    (hceil : ∀ x ∈ ball p r, P.labels x ⊆ P.labels p)
    (htd : IsTotallyDisconnected (ball p r ∩ rootObstacle P p))
    (hz : ZeroEdgeWinding (windowMap P 1 zero_lt_one (ball p r))) {D : Set ℂ}
    (hD : IsCompact D) (hDB : D ⊆ ball p r) (hDZ : Disjoint (frontier D) (rootObstacle P p)) :
    ∃ P₀ : PatchFill P ε, P₀.body = D := by
  let A := frontier D
  let U := ball p r \ rootObstacle P p
  have hU : U ⊆ (tripleSet P)ᶜ := fun _ hx ht ↦ hx.2 (Or.inl ht)
  have hUo : IsOpen U := isOpen_ball.sdiff (isClosed_rootObstacle P p)
  have hA : IsCompact A := hD.of_isClosed_subset isClosed_frontier hD.isClosed.frontier_subset
  have hAU : A ⊆ U := fun x hx ↦ ⟨hDB (hD.isClosed.frontier_subset hx), Set.disjoint_left.mp hDZ hx⟩
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1
    (HN.Planar.isPathConnected_ball_diff_of_totallyDisconnected hr hUo htd)
  let : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  let B : Set (Label × Label) := {ij | ({ij.1,ij.2} : Finset Label) ∈ rootMenu P p}
  have hB : ∀ ij ∈ B, ∀ x ∈ U, x ∉ P.F ij.1 ∩ P.F ij.2 := by
    intro ij hij x hx hF
    apply hx.2
    exact Or.inr ((mem_rootPairObstacles P).2 ⟨_,hij, by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (P.mem_labels x _).2 hF.1
      · exact (P.mem_labels x _).2 hF.2⟩)
  obtain ⟨δ,hδ,hf⟩ := exists_adapted_map P hU hA hAU (P.labels p : Set Label) B
    (fun i hi x hx hF ↦ hi (hceil x hx.1 ((P.mem_labels x i).2 hF))) hB
  refine ⟨⟨p,D,hD,hDB.trans (ball_subset_ball hre),hAU.trans hU,δ,hδ,?_⟩,rfl⟩
  intro η hη hle
  obtain ⟨f,hhom,hfa,hfceil,hfcut⟩ := hf η hη hle
  have hz' : ZeroEdgeWinding f :=
    (((hz.of_homotopic (windowMap_homotopic P zero_lt_one hη _)).comp
      (incl (show U ⊆ ball p r \ tripleSet P from fun _ hx ↦ ⟨hx.1,hU hx⟩))).of_homotopic hhom)
  have he : ∃ g : C(ℂ,globalSkeleton), g.restrict A = f.comp (incl hAU) := by
    by_cases hT : (survivingGraph P p).IsTree
    · exact exists_extension_of_nullhomotopic_collar isClosed_frontier hUo hAU f
        (nullhomotopic_of_survivingTree P p hT f hfceil hfcut)
    · obtain ⟨T⟩ := exists_triangleReduction P hT
      obtain ⟨L,hL⟩ := exists_triangle_lift_of_zeroEdgeWinding T f hz' hfceil hfcut
      exact exists_extension_of_triangle_fold T isClosed_frontier hUo hAU Subset.rfl f L hL hfceil hfcut
  obtain ⟨g,hg⟩ := he
  refine ⟨(paletteMap P p).comp g, ?_, fun x _ hx ↦ paletteMap_pos P p (g x) hx⟩
  intro x
  have hgx : g x = f (incl hAU x) := congrArg (fun e : C(A,globalSkeleton) ↦ e x) hg
  change paletteMap P p (g x) = supportMap P η hη (incl (hAU.trans hU) x)
  rw [hgx, paletteMap_fixes P p _ (hfceil (incl hAU x)), hfa]

/-- The local no-essential filling rule, in an arbitrarily small prescribed
window. A compact rectangular body is chosen with its frontier clear of both
kinds of zero-dimensional obstacles. -/
theorem exists_patchFill_of_not_essential (P : Paint) {p : ℂ} (hp : p ∉ essentialSet P)
    {O : Set ℂ} (ho : IsOpen O) (hpo : p ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : PatchFill P ε, p ∈ interior F.body ∧ F.body ⊆ O := by
  change ¬ (∀ r > 0, ¬ ZeroEdgeWinding (windowMap P 1 zero_lt_one (ball p r))) at hp
  push Not at hp
  obtain ⟨a,ha,hz⟩ := hp
  obtain ⟨b,hb,hbe,hceil,htd⟩ := exists_root_window P p ε hε
  obtain ⟨c,hc,hco⟩ := Metric.isOpen_iff.1 ho p hpo
  let r := min a (min b c)
  have hr : 0 < r := lt_min ha (lt_min hb hc)
  have hra : r ≤ a := min_le_left ..
  have hrb : r ≤ b := (min_le_right ..).trans (min_le_left ..)
  have hrc : r ≤ c := (min_le_right ..).trans (min_le_right ..)
  have htd' := td_mono htd (inter_subset_inter_left (rootObstacle P p) (ball_subset_ball hrb))
  obtain ⟨D,hD,hpD,hDB,hDZ⟩ := exists_patch_avoiding_totallyDisconnected
    (C₀ := {p}) isCompact_singleton isOpen_ball (singleton_subset_iff.2 (mem_ball_self hr))
    (isClosed_rootObstacle P p) htd'
  obtain ⟨F,hF⟩ := exists_patchFill_of_zeroEdgeWinding P hr (hrb.trans hbe)
    (fun x hx ↦ hceil x (ball_subset_ball hrb hx)) htd' (hz.window_mono (ball_subset_ball hra)) hD hDB hDZ
  exact ⟨F,hF.symm ▸ hpD (mem_singleton p),hF.symm ▸ hDB.trans ((ball_subset_ball hrc).trans hco)⟩

end
end HN.Winding
