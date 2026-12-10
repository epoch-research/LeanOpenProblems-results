import Submission.LiftFrame

/-! Lift a partition of the port quotient without adding pieces. Costs are charged
only to the fixed edges of each frame, so disjoint tiling gives the global bounds. -/
namespace E184
namespace Lift

private theorem length_tips (js : List Hole) : (js.flatMap Hole.tips).length = 2 * js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [List.flatMap_cons, List.length_append, Hole.tips, List.length_cons,
      List.length_nil, ih]; omega

private theorem mass_local {v T : Nodes} {cs : List Nodes} {E b : Edges} {M : Model v T cs E}
    {F : Frame} (H : Describes M b F) :
    F.holes.length ≤ (F.fixed \ cut E (actual v T cs) (actual v T cs)).card := by
  classical
  let B := F.fixed \ cut E (actual v T cs) (actual v T cs)
  have sub : (F.holes.flatMap Hole.tips).toFinset ⊆ B.biUnion Sym2.toFinset := by
    intro z hz
    obtain ⟨hl,e,he,hm⟩ := H.incident z (List.mem_toFinset.mp hz)
    refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨he,?_⟩, Sym2.mem_toFinset.mpr hm⟩
    intro hin
    obtain ⟨_,x,hx,y,hy,rfl⟩ := mem_cut.mp hin
    rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact not_actual_of_light hl hx
    · exact not_actual_of_light hl hy
  have h := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul B Sym2.toFinset 2
    (fun e _ => by rw [Sym2.card_toFinset]; split <;> decide))
  rw [List.toFinset_card_of_nodup H.tipsNodup, length_tips] at h
  change F.holes.length ≤ B.card
  omega

private theorem load_local {v T : Nodes} {cs : List Nodes} {E b : Edges} {M : Model v T cs E}
    {F : Frame} (H : Describes M b F) (z : ℕ) :
    (F.holes.flatMap Hole.tips).count z ≤ (F.fixed.filter fun e => z ∈ e).card := by
  by_cases hz : z ∈ F.holes.flatMap Hole.tips
  · obtain ⟨_,e,he,hm⟩ := H.incident z hz
    exact (List.nodup_iff_count_le_one.mp H.tipsNodup z).trans
      (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he,hm⟩⟩)
  · simp [List.count_eq_zero_of_not_mem hz]

private theorem filter_tiles {bs : List Edges} {e : Edges} (ht : Tiles bs e) (p : Edge → Prop)
    [DecidablePred p] : Tiles (bs.map (fun b => b.filter p)) (e.filter p) := by
  refine ⟨List.pairwise_map.mpr (ht.1.imp (fun h => h.mono (Finset.filter_subset ..) (Finset.filter_subset ..))), ?_⟩
  rw [← ht.2]
  ext q
  simp
  exact ⟨fun ⟨b,hb,hq,hp⟩ => ⟨⟨b,hb,hq⟩,hp⟩, fun ⟨⟨b,hb,hq⟩,hp⟩ => ⟨b,hb,hq,hp⟩⟩

private theorem costs {v T : Nodes} {cs : List Nodes} {E : Edges} (M : Model v T cs E)
    {fs : List Frame} (ht : Tiles (fs.map Frame.fixed) E) (info : ∀ F ∈ fs, ∃ b, Describes M b F)
    {τ : ℕ} (deg : ∀ x ∈ light T cs, (nbrs v E x).card ≤ τ) :
    (fs.flatMap Frame.holes).length ≤ 2 * (E \ cut E (actual v T cs) (actual v T cs)).card ∧
    ∀ z, FramesLoad fs z ≤ τ := by
  classical
  constructor
  · let DD := cut E (actual v T cs) (actual v T cs)
    have sum := List.sum_le_sum (l := fs) (g := fun F => (F.fixed \ DD).card)
      (f := fun F => F.holes.length) (fun F hF => mass_local (info F hF).choose_spec)
    have cards := (ht.sdiff DD).sum_card
    simp only [List.map_map, Function.comp_def] at cards
    rw [cards] at sum
    change (fs.flatMap Frame.holes).length ≤ 2 * (E \ DD).card
    rw [List.length_flatMap]
    omega
  · intro z
    by_cases hl : z ∈ light T cs
    · have sum := List.sum_le_sum (l := fs) (g := fun F => (F.fixed.filter fun e => z ∈ e).card)
        (f := fun F => (F.holes.flatMap Hole.tips).count z) (fun F hF => load_local (info F hF).choose_spec z)
      have cards := (filter_tiles ht (fun e => z ∈ e)).sum_card
      simp only [List.map_map, Function.comp_def] at cards
      rw [cards] at sum
      have sub : E.filter (fun e => z ∈ e) ⊆ (nbrs v E z).image (fun y => s(z,y)) := by
        intro e he
        obtain ⟨he,hm⟩ := Finset.mem_filter.mp he
        obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hm
        exact Finset.mem_image_of_mem _ (mem_nbrs.mpr ⟨(M.graph he).2.1,he⟩)
      rw [FramesLoad, List.flatMap_assoc, List.count_flatMap]
      exact sum.trans (((Finset.card_le_card sub).trans Finset.card_image_le).trans (deg z hl))
    · have h : z ∉ (fs.flatMap Frame.holes).flatMap Hole.tips := by
        rw [List.flatMap_assoc]
        intro hz
        obtain ⟨F,hF,hz⟩ := List.mem_flatMap.mp hz
        exact hl (((info F hF).choose_spec.incident z hz).1)
      simp [FramesLoad, List.count_eq_zero_of_not_mem h]

private theorem blueprint {v T : Nodes} {cs : List Nodes} {E : Edges} (M : Model v T cs E)
    {τ p : ℕ} (deg : ∀ x ∈ light T cs, (nbrs v E x).card ≤ τ) (hp : HasParts M.edges p) :
    Nonempty (Blueprint E (PlainHoles cs) p (2 * (E \ cut E (actual v T cs) (actual v T cs)).card)
      τ (T.card + 3) cs.length) := by
  classical
  obtain ⟨bs, ht, pieces, price⟩ := hp
  let _ : Nonempty Frame := ⟨⟨[],[]⟩⟩
  have step (b : Edges) (hb : b ∈ bs) := frame_of_piece M (pieces b hb) (ht.subset_of_mem hb)
  choose! F hF using step
  let fs := bs.map F
  have info {f : Frame} (hf : f ∈ fs) : ∃ b, Describes M b f := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    exact ⟨b,hF b hb⟩
  have tiles : Tiles (fs.map Frame.fixed) E := by
    change Tiles ((bs.map F).map Frame.fixed) E
    simp only [List.map_map, Function.comp_def]
    rw [List.map_congr_left (g := M.pull) (fun b hb => (hF b hb).fixed)]
    exact M.pull_tiles ht
  obtain ⟨mass, load⟩ := costs M tiles (fun _ hf => info hf) deg
  exact ⟨{ fs := fs
           valid := fun _ hf => (info hf).choose_spec.valid
           tiles := tiles
           good := fun _ hf => (info hf).choose_spec.good
           price := by simpa only [fs, List.length_map] using price
           mass := mass
           load := load
           anchors := fun _ hf j hj => ((info hf).choose_spec.anchors j hj).trans (by omega)
           block := fun _ hf => (info hf).choose_spec.block }⟩

end Lift

/-- Collapse each nonretained core fiber to a fresh port. A quotient partition lifts
one frame per piece; at a port a hole is needed only if the two actual lifts differ. -/
theorem liftPass : LiftPass := by
  intro v T cs E τ S D hg hd sub hT hcut one deg
  obtain ⟨M⟩ := Lift.buildModel v T cs E hg hd sub hT hcut one
  exact ⟨M.w, M.edges, M.isGraph, M.size, M.card_edges.le, fun _ hp => Lift.blueprint M deg hp⟩

end E184
