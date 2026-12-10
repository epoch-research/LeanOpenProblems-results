import Submission.HN.ResearchDense4.CrossingRect
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Profinite


namespace HN4.Crossing
open Set Metric Filter
open scoped unitInterval Topology

private theorem face_join (a : I) (s t : I) : JoinedIn {x : Square | x.1 = a} (a,s) (a,t) := by
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1 : Convex ℝ _).isPathConnected ⟨0, unitInterval.zero_mem⟩)
  let f : I → Square := fun y => (a,y)
  apply ((isPathConnected_range (f := f) (by dsimp [f]; fun_prop)).joinedIn
    _ (mem_range_self s) _ (mem_range_self t)).mono
  rintro _ ⟨y,rfl⟩; rfl


theorem joinedIn_sdiff_of_convex {D H : Set Plane} (hc : Convex ℝ D)
    (ho : IsOpen (D \ H)) (hd : IsTotallyDisconnected (D ∩ H)) {p q : Plane}
    (hp : p ∈ D \ H) (hq : q ∈ D \ H) : JoinedIn (D \ H) p q := by
  by_cases heq : q = p
  · subst q; exact JoinedIn.refl hp
  let v := q - p
  let off : ℝ → Plane := fun t => (t : ℂ) * Complex.I * v
  have hop : IsOpen {t : ℝ | p + off t ∈ D \ H ∧ q + off t ∈ D \ H} :=
    (ho.preimage (show Continuous (fun t => p + off t) by dsimp [off]; fun_prop)).inter
    (ho.preimage (show Continuous (fun t => q + off t) by dsimp [off]; fun_prop))
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hop 0 (by simpa [off] using And.intro hp hq)
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have short (b : I) : p + off (δ * b) ∈ D \ H ∧ q + off (δ * b) ∈ D \ H := by
    apply hr'
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hδ.le b.property.1)]
    exact (mul_le_of_le_one_right hδ.le b.property.2).trans_lt (half_lt_self hr)
  let e : Square → Plane := fun x => p + ((x.1 : ℝ) + ((δ * (x.2 : ℝ) : ℝ) : ℂ) * Complex.I) * v
  have he : Continuous e := by dsimp [e]; fun_prop
  have ele (x : Square) (hx : x ∈ leftSide) : e x = p + off (δ*x.2) := by
    simp [e, off, show x.1 = 0 from hx]
  have eri (x : Square) (hx : x ∈ rightSide) : e x = q + off (δ*x.2) := by
    simp [e, off, v, show x.1 = 1 from hx]; ring
  have ein (x : Square) : e x ∈ D := by
    convert hc.lineMap_mem (short x.2).1.1 (short x.2).2.1 x.1.property using 1
    rw [AffineMap.lineMap_apply_module', Complex.real_smul]
    dsimp [e, off, v]; ring
  let U := e ⁻¹' (D \ H)
  have hL : leftSide ⊆ U := by
    intro x hx; change e x ∈ D \ H; rw [ele x hx]; exact (short x.2).1
  have hR : rightSide ⊆ U := by
    intro x hx; change e x ∈ D \ H; rw [eri x hx]; exact (short x.2).2
  have no : ¬ Crosses Uᶜ bottomSide topSide := by
    rintro ⟨K, -, hconn, hK, ⟨x,hx,hx'⟩, y,hy,hy'⟩
    have hsub : e '' K ⊆ D ∩ H := by
      rintro _ ⟨w,hw,rfl⟩
      exact ⟨ein w, by by_contra hn; exact hK hw ⟨ein w, hn⟩⟩
    have hh := hd _ hsub (hconn.isPreconnected.image e he.continuousOn)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have hec := (mul_left_inj' (sub_ne_zero.mpr heq)).mp (add_left_cancel hh)
    have hi := congrArg Complex.im hec
    simp [show x.2 = 0 from hx', show y.2 = 1 from hy'] at hi
    exact hδ.ne' hi.symm
  obtain ⟨x,hx,y,hy,hpath⟩ := (closed_crossing_or_path ((ho.preimage he).isClosed_compl)).resolve_left no
  have hpath' : JoinedIn U x y := by simpa [U] using hpath
  have pathL : JoinedIn U ((0,0) : Square) x := by
    obtain ⟨a,t⟩ := x
    change a = 0 at hx; subst a
    exact (face_join 0 0 t).mono hL
  have pathR : JoinedIn U y ((1,0) : Square) := by
    obtain ⟨a,t⟩ := y
    change a = 1 at hy; subst a
    exact (face_join 1 t 0).mono hR
  have hpath'' := (((pathL.trans hpath').trans pathR).map he).mono
    (image_preimage_subset e (D \ H))
  simpa [e, v] using hpath''


theorem subset_closure_sdiff_of_totallyDisconnected {D H : Set Plane}
    (hD : IsOpen D) (hd : IsTotallyDisconnected (D ∩ H)) : D ⊆ closure (D \ H) := by
  intro x hx
  apply _root_.mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp (hU.inter hD) x ⟨hxU,hx⟩
  by_contra hn
  have hsub : ball x r ⊆ D ∩ H := by
    intro y hy
    exact ⟨(hin hy).2, by by_contra hy'; exact hn ⟨y,(hin hy).1,(hin hy).2,hy'⟩⟩
  have hsingle := hd _ hsub isPreconnected_ball
  exact not_isOpen_singleton x ((subsingleton_iff_singleton (mem_ball_self hr)).mp hsingle ▸
    (isOpen_ball : IsOpen (ball x r)))


theorem isPathConnected_sdiff_of_locally_totallyDisconnected {V H : Set Plane}
    (hV : IsOpen V) (hc : IsConnected V) (ho : IsOpen (V \ H))
    (hlocal : ∀ x ∈ V ∩ H, ∃ r > 0, IsTotallyDisconnected (ball x r ∩ H)) :
    IsPathConnected (V \ H) := by
  have localPatch (x : Plane) (hx : x ∈ V) : ∃ B : Set Plane, IsOpen B ∧ x ∈ B ∧ B ⊆ V ∧
      B ⊆ closure (B \ H) ∧ ∀ p ∈ B \ H, ∀ q ∈ B \ H, JoinedIn (V \ H) p q := by
    have localTD : ∃ r > 0, IsTotallyDisconnected (ball x r ∩ H) := by
      by_cases hxH : x ∈ H
      · exact hlocal x ⟨hx,hxH⟩
      obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp ho x ⟨hx,hxH⟩
      have hn : ball x r ∩ H = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => (hin h.1).2 h.2
      exact ⟨r,hr,hn ▸ isTotallyDisconnected_empty⟩
    obtain ⟨r,hr,hd⟩ := localTD
    obtain ⟨s,hs,hs'⟩ := Metric.isOpen_iff.mp hV x hx
    let B := ball x (min r s)
    have hBV : B ⊆ V := (ball_subset_ball (min_le_right ..)).trans hs'
    have htd : IsTotallyDisconnected (B ∩ H) := fun K hK hcon =>
      hd K (hK.trans (inter_subset_inter_left H (ball_subset_ball (min_le_left ..)))) hcon
    have hopen : IsOpen (B \ H) := by
      rw [show B \ H = B ∩ (V \ H) by ext z; exact ⟨fun h => ⟨h.1, hBV h.1, h.2⟩,
        fun h => ⟨h.1, h.2.2⟩⟩]
      exact isOpen_ball.inter ho
    exact ⟨B, isOpen_ball, mem_ball_self (lt_min hr hs), hBV,
      subset_closure_sdiff_of_totallyDisconnected isOpen_ball htd, fun _ hp _ hq =>
      (joinedIn_sdiff_of_convex (convex_ball _ _) hopen htd hp hq).mono
        (fun z hz => ⟨hBV hz.1,hz.2⟩)⟩
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨B,hop,hxB,hBV,hd,-⟩ := localPatch x hx
  obtain ⟨p, -, hpB, hpH⟩ := _root_.mem_closure_iff.mp (hd hxB) B hop hxB
  have hp : p ∈ V \ H := ⟨hBV hpB, hpH⟩
  refine ⟨p, hp, ?_⟩
  let R := pathComponentIn (V \ H) p
  have hR : IsOpen R := ho.pathComponentIn p
  have hRi : R ⊆ interior (closure R) := interior_maximal subset_closure hR
  have hVR : V ⊆ interior (closure R) := by
    apply hc.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨p, hp.1, hRi (mem_pathComponentIn_self hp)⟩
    intro y hy
    have hcy := isClosed_closure.closure_interior_subset hy.1
    obtain ⟨D,hD,hyD,-,hden,hjoin⟩ := localPatch y hy.2
    obtain ⟨q,hqD,hqR⟩ := _root_.mem_closure_iff.mp hcy D hD hyD
    have hsub : D \ H ⊆ R := by
      intro z hz
      exact JoinedIn.trans hqR (hjoin q ⟨hqD, (pathComponentIn_subset hqR).2⟩ z hz)
    exact interior_maximal (hden.trans (closure_mono hsub)) hD hyD
  intro y hy
  have hyR := interior_subset (hVR hy.1)
  obtain ⟨q,hqy,hpq⟩ := _root_.mem_closure_iff.mp hyR _ (ho.pathComponentIn y)
    (mem_pathComponentIn_self hy)
  exact JoinedIn.trans hpq (JoinedIn.symm hqy)


theorem isPathConnected_sdiff_of_locally_clopen_basis {V H : Set Plane}
    (hV : IsOpen V) (hc : IsConnected V) (ho : IsOpen (V \ H))
    (hl : ∀ x ∈ V ∩ H, ∃ r > (0 : ℝ),
      TopologicalSpace.IsTopologicalBasis {s : Set ↥(ball x r ∩ H) | IsClopen s}) : IsPathConnected (V \ H) := by
  apply isPathConnected_sdiff_of_locally_totallyDisconnected hV hc ho
  intro x hx
  obtain ⟨r,hr,h⟩ := hl x hx
  let : TotallySeparatedSpace ↥(ball x r ∩ H) := totallySeparatedSpace_of_t0_of_basis_clopen h
  exact ⟨r,hr,totallyDisconnectedSpace_subtype_iff.mp inferInstance⟩


theorem isPathConnected_sdiff_of_totallyDisconnected {V H : Set Plane} (hV : IsOpen V)
    (hc : IsConnected V) (hH : IsClosed H) (hd : IsTotallyDisconnected H) :
    IsPathConnected (V \ H) :=
  isPathConnected_sdiff_of_locally_totallyDisconnected hV hc (hV.sdiff hH) fun _ _ =>
    ⟨1, zero_lt_one, fun K hK hcon => hd K (hK.trans inter_subset_right) hcon⟩

end HN4.Crossing
