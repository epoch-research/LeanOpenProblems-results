import Submission.HN.PairCutGeometry

/-! # Pair cuts are locally totally disconnected

The projection transverse to the forbidden tangent cones is injective on a
pair set. Even an interval in its image is impossible: its open strip meets
one of the actual open colors, whereas each fiber already has a pair point.
-/

open Set Metric Complex

namespace HN.Rim.PairCut

noncomputable section

private theorem fiber_rigid {P : Paint} {p : ℂ} {a : Circle} {i j : Label} {r : ℝ}
    {L : NNReal} (hL : ∀ x ∈ ball p r, ∀ y ∈ ball p r, x ∈ P.F i → y ∈ P.F j →
      dist (coords p a x).im (coords p a y).im ≤ (L : ℝ) * dist (coords p a x).re (coords p a y).re)
    {x y : ℂ} (hx : x ∈ ball p r) (hy : y ∈ ball p r) (hxi : x ∈ P.F i) (hyj : y ∈ P.F j)
    (h : (coords p a x).re = (coords p a y).re) : x = y := by
  have hd := hL x hx y hy hxi hyj
  rw [h, dist_self, mul_zero, dist_le_zero] at hd
  exact coords_injective p a (Complex.ext h hd)

/-- The local pair locus is on a Lipschitz graph in the rim-normal and rim-tangent
coordinates. Its base has empty interior in `ℝ`, so it contains no nonempty open interval. -/
theorem two_guard_pair_graph (P : Paint) {p : ℂ} {a : Circle} {i j : Label}
    (hij : i ≠ j) (h : P.labels (site p a) ⊆ {i,j}) :
    ∃ r > 0, ∃ (L : NNReal) (f : ℝ → ℝ),
      let S := ball p r ∩ (P.F i ∩ P.F j)
      LipschitzWith L f ∧ (∀ x ∈ S, (coords p a x).im = f (coords p a x).re) ∧
      interior ((fun x ↦ (coords p a x).re) '' S) = ∅ := by
  classical
  obtain ⟨r, hr, L, hL⟩ := two_guard_lipschitz_bound P h
  let S := ball p r ∩ (P.F i ∩ P.F j)
  let R (x : ℂ) := (coords p a x).re
  let T (x : ℂ) := (coords p a x).im
  have hR : Continuous R := continuous_re.comp (continuous_coords p a)
  have hinj : InjOn R S := fun _ hx _ hy h ↦ fiber_rigid hL hx.1 hy.1 hx.2.1 hy.2.2 h
  let B := R '' S
  let g (q : ℝ) : ℝ := if hq : q ∈ B then T hq.choose else 0
  have hg (x : ℂ) (hx : x ∈ S) : g (R x) = T x := by
    have hx' : R x ∈ B := mem_image_of_mem R hx
    change (if hq : R x ∈ B then T hq.choose else 0) = T x
    rw [dif_pos hx']
    exact congrArg T (hinj hx'.choose_spec.1 hx hx'.choose_spec.2)
  have hgL : LipschitzOnWith L g B := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg x hx, hg y hy]
    exact hL x hx.1 y hy.1 hx.2.1 hy.2.2
  obtain ⟨f, hf, hfg⟩ := hgL.extend_real
  refine ⟨r, hr, L, f, hf, fun x hx ↦ (hg x hx).symm.trans (hfg (mem_image_of_mem R hx)), ?_⟩
  change interior B = ∅
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨x, hx, rfl⟩ := interior_subset hu
  let U := ball p r ∩ R ⁻¹' interior B
  have hU : IsOpen U := isOpen_ball.inter (isOpen_interior.preimage hR)
  obtain ⟨y, hy, hyi⟩ := _root_.mem_closure_iff.mp hx.2.1 U hU ⟨hx.1, hu⟩
  obtain ⟨z, hz, hzR⟩ := interior_subset hy.2
  have hyz : y = z := fiber_rigid hL hy.1 hz.1 (P.openColor_subset_F i hyi) hz.2.2 hzR.symm
  exact P.no_other_F_of_openColor hij hyi (hyz ▸ hz.2.2)

private theorem totallyDisconnected_of_real_projection {S : Set ℂ} {f : ℂ → ℝ}
    (hf : Continuous f) (hinj : InjOn f S) (hInt : interior (f '' S) = ∅) :
    IsTotallyDisconnected S := by
  intro K hK hpre x hx y hy
  apply hinj (hK hx) (hK hy)
  have hord := (hpre.image f hf.continuousOn).ordConnected
  have hmono : f '' K ⊆ f '' S := image_mono hK
  have hnotlt {u v : ℝ} (hu : u ∈ f '' K) (hv : v ∈ f '' K) : ¬ u < v := by
    intro hlt
    have hsub : Ioo u v ⊆ f '' S := fun z hz ↦ hmono (hord.out hu hv ⟨hz.1.le, hz.2.le⟩)
    have hint : Ioo u v ⊆ interior (f '' S) := interior_maximal hsub isOpen_Ioo
    have hm : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
    have := hint hm
    rw [hInt] at this
    exact this
  have hfx := mem_image_of_mem f hx
  have hfy := mem_image_of_mem f hy
  exact le_antisymm (le_of_not_gt (hnotlt hfy hfx)) (le_of_not_gt (hnotlt hfx hfy))

/-- Any preconnected subset of the two-guard pair locus in the root window is trivial. -/
theorem two_guard_totallyDisconnected (P : Paint) {p : ℂ} {a : Circle} {i j : Label}
    (hij : i ≠ j) (h : P.labels (site p a) ⊆ {i,j}) :
    ∃ r > 0, IsTotallyDisconnected (ball p r ∩ (P.F i ∩ P.F j)) := by
  obtain ⟨r, hr, _, f, _, hfgraph, hInt⟩ := two_guard_pair_graph P hij h
  refine ⟨r, hr, totallyDisconnected_of_real_projection
    (continuous_re.comp (continuous_coords p a)) ?_ hInt⟩
  intro x hx y hy he
  exact coords_injective p a (Complex.ext he (by
    rw [hfgraph x hx, hfgraph y hy]
    exact congrArg f he))

end
end HN.Rim.PairCut

namespace HN.Rim

/-- Each exact root doubleton cuts out a locally totally disconnected pair locus. -/
theorem rootPair_totallyDisconnected (P : Paint) {p : ℂ} {i j : Label}
    (hE : ({i,j} : Finset Label) ∈ rootMenu P p) :
    ∃ r > 0, IsTotallyDisconnected (ball p r ∩ (P.F i ∩ P.F j)) := by
  have hij : i ≠ j := by
    intro he
    have := hE.1
    simp [he] at this
  obtain ⟨a, ha⟩ := hE.2.2
  change P.labels (site p a) = {i,j} at ha
  exact PairCut.two_guard_totallyDisconnected P hij (a := a) (by rw [ha])

end HN.Rim
