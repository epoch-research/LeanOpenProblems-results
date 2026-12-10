import Submission.LiftWords

/-! Local certificates for the lift of a quotient piece.  The tips of a frame
are distinct light vertices, each incident to some edge owned by that frame. -/
namespace E184.Lift

variable {v T : Nodes} {cs : List Nodes} {E : Edges}

structure Describes (M : Model v T cs E) (b : Edges) (F : Frame) : Prop where
  valid : F.Valid
  fixed : F.fixed = M.pull b
  good : ∀ j ∈ F.holes, PlainHoles cs j
  tipsNodup : (F.holes.flatMap Hole.tips).Nodup
  incident : ∀ z ∈ F.holes.flatMap Hole.tips, z ∈ light T cs ∧ ∃ e ∈ F.fixed, z ∈ e
  anchors : ∀ j ∈ F.holes, (j.allow ∩ F.body.toFinset).card ≤ T.card + 2
  block : F.holes.length ≤ cs.length

namespace Visits
variable {M : Model v T cs E} {b : List ℕ} (P : Visits M b)

private theorem projected {k : Arc} (hk : k ∈ arcs b) :
    Sym2.map M.proj (bridge P.arrive P.leave k) = arcEdge k := by
  simp only [bridge, arcEdge, Sym2.map_mk, (P.arrived _ (arc_ends hk).2).2, (P.leaving _ (arc_ends hk).1).2]

private theorem pull_bridges : ((arcs b).map (bridge P.arrive P.leave)).toFinset = M.pull (cedges b) := by
  ext e
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact Finset.mem_filter.mpr ⟨P.joins _ hk, by
      rw [P.projected hk, ← arcs_edgeSet]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hk)⟩
  · intro h
    obtain ⟨he, hm⟩ := Finset.mem_filter.mp h
    rw [← arcs_edgeSet] at hm
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have same := M.faithful (P.joins _ hk) he ((P.projected hk).trans eq)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,hk,same⟩)

private theorem proj_chunk {a z : ℕ} (ha : a ∈ b) (hz : z ∈ chunk P.arrive P.leave a) : M.proj z = a := by
  rcases mem_chunk.mp hz with rfl | rfl
  · exact (P.arrived a ha).2
  · exact (P.leaving a ha).2

private theorem touch {a z : ℕ} (ha : a ∈ b) (hz : z ∈ chunk P.arrive P.leave a) :
    ∃ e ∈ ((arcs b).map (bridge P.arrive P.leave)).toFinset, z ∈ e := by
  rcases mem_chunk.mp hz with rfl | rfl
  · obtain ⟨k,hk,rfl⟩ := incoming ha
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hk), Sym2.mem_mk_right ..⟩
  · obtain ⟨k,hk,rfl⟩ := outgoing ha
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hk), Sym2.mem_mk_left ..⟩

/-- Choose a core label at each genuine split; other labels are never used. -/
private theorem domains : ∃ C : ℕ → Nodes, ∀ a ∈ splits P.arrive P.leave b,
    C a ∈ cs ∧ P.arrive a ∈ C a \ T ∧ P.leave a ∈ C a \ T := by
  classical
  have step (a : ℕ) (h : a ∈ splits P.arrive P.leave b) :
      ∃ c ∈ cs, P.arrive a ∈ c \ T ∧ P.leave a ∈ c \ T := by
    obtain ⟨ha, hn⟩ := mem_splits.mp h
    obtain ⟨hx, eqx⟩ := P.arrived a ha
    obtain ⟨hy, eqy⟩ := P.leaving a ha
    exact M.collision hx hy (eqx.trans eqy.symm) hn
  choose! C hC hX hY using step
  exact ⟨C, fun a ha => ⟨hC a ha,hX a ha,hY a ha⟩⟩

include P in
theorem frame {hn : b.Nodup} (hl : 3 ≤ b.length) : ∃ F, Describes M (cedges b) F := by
  classical
  let X := P.arrive
  let Y := P.leave
  let A := splits X Y b
  obtain ⟨C, core⟩ := P.domains
  let F := expanded C X Y b
  let H := ((arcs b).map (bridge X Y)).toFinset
  have splitN : A.Nodup := hn.filter _
  have atPort {a : ℕ} (ha : a ∈ A) : M.port (C a) = a :=
    (M.onLight (C a) (core a ha).1 (X a) (core a ha).2.1).symm.trans
      (P.arrived a (mem_splits.mp ha).1).2
  have bodyN : F.body.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun a _ => chunk_nodup X Y a, hn.imp_of_mem ?_⟩
    intro a u ha hu ne z hza hzu
    exact ne ((P.proj_chunk ha hza).symm.trans (P.proj_chunk hu hzu))
  have holeN : (F.holes.map Hole.edge).Nodup := by
    change ((A.map (gap C X Y)).map Hole.edge).Nodup
    rw [List.map_map]
    apply splitN.map_on
    intro a ha u hu h
    have eq := congrArg (Sym2.map M.proj) h
    change s(M.proj (X a), M.proj (Y a)) = s(M.proj (X u), M.proj (Y u)) at eq
    have ha' := (mem_splits.mp ha).1
    have hu' := (mem_splits.mp hu).1
    dsimp only [X,Y] at eq
    rw [(P.arrived a ha').2, (P.leaving a ha').2, (P.arrived u hu').2, (P.leaving u hu').2] at eq
    exact (Sym2.eq_iff.mp eq).elim And.left And.left
  have decomp : cedges F.body = H ∪ (F.holes.map Hole.edge).toFinset := expanded_edges C X Y b
  have gapInfo {j : Hole} (hj : j ∈ F.holes) : ∃ a ∈ A, gap C X Y a = j := List.mem_map.mp hj
  have fixed : F.fixed = H := by
    change cedges F.body \ (F.holes.map Hole.edge).toFinset = H
    rw [decomp, Finset.union_sdiff_cancel_right]
    apply Finset.disjoint_left.mpr
    intro e he h'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨a,ha,rfl⟩ := gapInfo hj
    have inE := (Finset.mem_filter.mp (P.pull_bridges ▸ he : (gap C X Y a).edge ∈ M.pull (cedges b))).1
    have ha' := (mem_splits.mp ha).1
    exact M.noLoop inE ((P.arrived _ ha').2.trans (P.leaving _ ha').2.symm)
  have tipsN := bodyN.sublist (tips_sub C X Y b)
  refine ⟨F, ⟨⟨bodyN, Or.inl (hl.trans (chunk_length X Y b)), holeN, ?_⟩,
    fixed.trans P.pull_bridges, ?_, tipsN, ?_, ?_, ?_⟩⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := gapInfo hj
    refine ⟨?_, (mem_splits.mp ha).2, (Finset.mem_sdiff.mp (core a ha).2.1).1,
      (Finset.mem_sdiff.mp (core a ha).2.2).1, Finset.Subset.rfl⟩
    rw [decomp]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hj))
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := gapInfo hj
    exact ⟨(core a ha).1,rfl⟩
  · intro z hz
    obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨a,ha,rfl⟩ := gapInfo hj
    have hz' : z = X a ∨ z = Y a := by simpa [gap, Hole.tips] using hz
    refine ⟨?_, fixed ▸ P.touch (mem_splits.mp ha).1 (mem_chunk.mpr hz')⟩
    rcases hz' with rfl | rfl
    · exact light_of_core (core a ha).1 (core a ha).2.1
    · exact light_of_core (core a ha).1 (core a ha).2.2
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := gapInfo hj
    have sub : C a ∩ F.body.toFinset ⊆ T ∪ {X a,Y a} := by
      intro z hz
      obtain ⟨hc, hw⟩ := Finset.mem_inter.mp hz
      by_cases ht : z ∈ T
      · exact Finset.mem_union_left _ ht
      · obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
        have hpa := M.onLight (C a) (core a ha).1 z (Finset.mem_sdiff.mpr ⟨hc,ht⟩)
        have eq := (P.proj_chunk hu hm).symm.trans (hpa.trans (atPort ha))
        subst u
        exact Finset.mem_union_right _ (by simpa only [Finset.mem_insert, Finset.mem_singleton] using mem_chunk.mp hm)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_le_two _))
  · have hnC : (A.map C).Nodup := splitN.map_on fun a ha u hu eq =>
      (atPort ha).symm.trans ((congrArg M.port eq).trans (atPort hu))
    have sub : (A.map C).toFinset ⊆ cs.toFinset := by
      intro c hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
      exact List.mem_toFinset.mpr (core a ha).1
    have h := (Finset.card_le_card sub).trans cs.toFinset_card_le
    simpa only [F, expanded, List.length_map, List.toFinset_card_of_nodup hnC] using h

end Visits

/-- Singletons stay singletons, including when one endpoint lies in a port fiber. -/
private theorem single_frame (M : Model v T cs E) {a b : ℕ} (he : s(a,b) ∈ M.edges) :
    ∃ F, Describes M {s(a,b)} F := by
  obtain ⟨x,y,hx,rfl,rfl⟩ := M.lift he
  let F : Frame := ⟨[x,y], []⟩
  have fixed : F.fixed = {s(x,y)} := by simp [F, Frame.fixed, cedges, Sym2.eq_swap (a := y) (b := x)]
  have pull : M.pull {s(M.proj x,M.proj y)} = {s(x,y)} := by
    ext q
    constructor
    · intro h
      obtain ⟨hq,eq⟩ := Finset.mem_filter.mp h
      exact Finset.mem_singleton.mpr (M.faithful hq hx (Finset.mem_singleton.mp eq))
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨hx,Finset.mem_singleton_self _⟩
  exact ⟨F, ⟨⟨by simp [F,(M.graph hx).2.2], Or.inr ⟨rfl,rfl⟩, by simp [F], by simp [F]⟩,
    fixed.trans pull.symm, by simp [F], by simp [F], by simp [F], by simp [F], by simp [F]⟩⟩

theorem frame_of_piece (M : Model v T cs E) {b : Edges} (hp : Piece b) (hb : b ⊆ M.edges) :
    ∃ F, Describes M b F := by
  rcases hp with ⟨w, hn, hl, rfl⟩ | ⟨a,b,_,rfl⟩
  · obtain ⟨P⟩ := liftVisits M hn hb
    exact P.frame (hn := hn) hl
  · exact single_frame M (hb (Finset.mem_singleton_self _))

end E184.Lift
