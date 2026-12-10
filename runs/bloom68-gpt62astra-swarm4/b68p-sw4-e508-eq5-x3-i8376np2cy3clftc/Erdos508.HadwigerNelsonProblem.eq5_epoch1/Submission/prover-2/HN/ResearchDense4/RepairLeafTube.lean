import Submission.HN.ResearchDense4.Angular
import Submission.HN.ResearchDense4.Crossing

/-! # Monochrome tubes and the limiting arc at a cut

A connected open region avoiding `F d` can be tested off the high set. If a
low list containing `a` must be its singleton, the region cannot cross from
`F a` to its complement. This works even when the centre curve meets the
high set, and even when the marked point is merely in `F a`.
-/
namespace HN4.Chart
open Set Metric Filter Angular
open scoped Topology
noncomputable section
variable (C : Chart)

private lemma leaf_low_of_core {i : Label} {x : Plane} (hx : x ∈ C.U i) : x ∉ C.highSet := by
  have hs : C.L x ⊆ {i} := by
    intro j hj
    apply Finset.mem_singleton.mpr
    by_contra h
    exact disjoint_left.mp ((C.disj i j (Ne.symm h)).closure_right (C.opened i)) hx (C.mem_L.mp hj)
  have := Finset.card_le_card hs
  change ¬ 3 ≤ (C.L x).card
  simp only [Finset.card_singleton] at this
  omega

/-- An open connected region where every low `a` is open `a` cannot switch
away from `a` if it meets the closed support `F a` at all. -/
theorem leaf_monochrome_tube {V : Set Plane} (ho : IsOpen V) (hc : IsConnected V)
    {a : Label} (cut : ∀ x ∈ V, x ∉ C.highSet → x ∈ C.F a → x ∈ C.U a)
    (hit : (V ∩ C.F a).Nonempty) : V ⊆ C.F a := by
  obtain ⟨x,hx,hxa⟩ := hit
  obtain ⟨s,hs,hsa⟩ := _root_.mem_closure_iff.mp hxa V ho hx
  let W := V \ C.highSet
  have hcW : IsPreconnected W := (C.isPathConnected_sdiff_highSet ho hc).isConnected.isPreconnected
  have cover : W ⊆ C.U a ∪ (C.F a)ᶜ := by
    intro w hw; by_cases h : w ∈ C.F a
    · exact Or.inl (cut w hw.1 hw.2 h)
    · exact Or.inr h
  have low : W ⊆ C.F a := by
    intro w hw; by_contra hn
    obtain ⟨v,_,hva,hvna⟩ := hcW _ _ (C.opened a) isClosed_closure.isOpen_compl cover
      ⟨s,⟨hs,C.leaf_low_of_core hsa⟩,hsa⟩ ⟨w,hw,hn⟩
    exact hvna (subset_closure hva)
  apply (C.dense.open_subset_closure_inter ho).trans
  apply closure_minimal _ isClosed_closure
  rintro z ⟨hz,hz'⟩; obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
  exact low ⟨hz,C.leaf_low_of_core hi⟩

/-- A fixed compact, connected, two-sided arc about `u` in a prescribed
angular neighbourhood. Its size does not depend on the perturbed centre. -/
private lemma leaf_compact_arc (u : Circle) {N : Set Circle} (hN : N ∈ 𝓝 u) :
    ∃ K ∈ 𝓝 u, IsCompact K ∧ IsPreconnected K ∧ K ⊆ N := by
  let f (s : ℝ) := u * Circle.exp s
  have hf : Continuous f := continuous_const.mul Circle.exp.continuous
  have hfo : IsOpenMap f := (isOpenMap_mul_left u).comp isLocalHomeomorph_circleExp.isOpenMap
  have hf0 : f 0 = u := by simp [f]
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.continuousAt.preimage_mem_nhds (hf0.symm ▸ hN))
  refine ⟨f '' closedBall 0 r, hf0 ▸ hfo.image_mem_nhds (closedBall_mem_nhds 0 hr),
    (isCompact_closedBall _ _).image hf, (isConnected_closedBall hr.le).isPreconnected.image f hf.continuousOn,
    image_subset_iff.mpr hsub⟩

/-- If unit circles missing `F d` persist at nearby `F a` sites with limiting
incoming radius `u`, a relatively open arc of the limiting circle through `p`
lies in `F a`. The translated compact arcs live in open components of
`D \\ F d`; these components are the tubes to which nonseparation applies. -/
theorem leaf_arc_limit {D : Set Plane} (hD : IsOpen D) {p : Plane} (hp : p ∈ D)
    {a d : Label}
    (cut : ∀ x ∈ D, x ∉ C.F d → x ∉ C.highSet → x ∈ C.F a → x ∈ C.U a)
    (u : Circle) (bad : ∃ᶠ q : Plane × Circle in 𝓝 (p,u),
      q.1 ∈ C.F a ∧ ¬ ∃ z ∈ C.F d, dist (q.1-(q.2:ℂ)) z = 1) :
    C.F a ∈ 𝓝[sphere (p-(u:ℂ)) 1] p := by
  let y := p-(u:ℂ)
  have yu : y+(u:ℂ) = p := sub_add_cancel ..
  have huD : y+(u:ℂ) ∈ D := by rw [yu]; exact hp
  obtain ⟨K,hKu,hKc,hKconn,hKD⟩ := leaf_compact_arc u
    ((continuous_const.add continuous_subtype_val : Continuous (fun t : Circle => y+(t:ℂ))).continuousAt.preimage_mem_nhds
      (hD.mem_nhds huD))
  have uniform : ∀ᶠ w in 𝓝 y, ∀ t ∈ K, w+(t:ℂ) ∈ D := by
    apply hKc.eventually_forall_of_forall_eventually
    intro t ht
    exact (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).continuousAt.preimage_mem_nhds
      (hD.mem_nhds (hKD ht))
  let cen (q : Plane × Circle) := q.1-(q.2:ℂ)
  have hcen : Continuous cen := continuous_fst.sub (continuous_subtype_val.comp continuous_snd)
  have nearK : ∀ᶠ q : Plane × Circle in 𝓝 (p,u), q.2 ∈ K := continuous_snd.continuousAt.preimage_mem_nhds hKu
  have fits := (hcen.continuousAt (x := (p,u))).tendsto.eventually uniform
  have mono : ∃ᶠ q : Plane × Circle in 𝓝 (p,u), ∀ t ∈ K, cen q+(t:ℂ) ∈ C.F a := by
    apply (bad.and_eventually (nearK.and fits)).mono
    rintro q ⟨⟨ha,hd⟩,hqK,hfit⟩
    let f (t : Circle) := cen q+(t:ℂ)
    have hf : Continuous f := continuous_const.add continuous_subtype_val
    have hinc : f '' K ⊆ D \ C.F d := by
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨hfit t ht,fun h => hd ⟨f t,h,by
        change dist (cen q) (cen q+(t:ℂ)) = 1
        rw [dist_comm]; simp [Circle.norm_coe]⟩⟩
    have hx : q.1 ∈ f '' K := ⟨q.2,hqK,sub_add_cancel ..⟩
    let V := connectedComponentIn (D \ C.F d) q.1
    have hV : V ⊆ D \ C.F d := connectedComponentIn_subset ..
    have harcV : f '' K ⊆ V := (hKconn.image f hf.continuousOn).subset_connectedComponentIn hx hinc
    have H := C.leaf_monochrome_tube (hD.sdiff isClosed_closure).connectedComponentIn
      (isConnected_connectedComponentIn_iff.mpr (hinc hx))
      (fun x hx' => cut x (hV hx').1 (hV hx').2) ⟨q.1,harcV hx,ha⟩
    exact fun t ht => H (harcV (mem_image_of_mem f ht))
  have lim (t : Circle) (ht : t ∈ K) : y+(t:ℂ) ∈ C.F a :=
    isClosed_closure.mem_of_frequently_of_tendsto (mono.mono fun _ h => h t ht)
      (hcen.add continuous_const).continuousAt.tendsto
  have arc : C.F a ∈ 𝓝[sphere y 1] (y+(u:ℂ)) := by
    rw [← map_rim_nhds, Filter.mem_map]
    exact mem_of_superset hKu (fun t ht => lim t ht)
  simpa only [yu] using arc

end
end HN4.Chart
