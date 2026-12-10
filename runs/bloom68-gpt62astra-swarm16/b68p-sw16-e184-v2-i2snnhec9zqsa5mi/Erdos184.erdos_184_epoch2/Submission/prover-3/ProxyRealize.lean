import Submission.ProxyPlan

/-! # Realizing a proxy plan with edge-disjoint routes -/

namespace EGProxy.Model.Plan
open SimpleGraph EGCyclePacking
universe u w
variable {V : Type u} {W : Type w} {M : Model V W}

/-- Every physical representative touches a site, whereas no edge of `p` does. -/
private lemma phys_disjoint_walk {a b : V} (p : M.G.Walk a b)
    (hav : ∀ x ∈ p.support, x ∉ Set.range M.site) (E : Set (Sym2 (Option W))) :
    Disjoint (M.phys E) p.edgeSet := by
  apply Set.disjoint_left.mpr
  rintro e (⟨z, _, rfl⟩ | ⟨t, _, rfl⟩) he
  · cases z using Sym2.ind with
    | h s t => exact hav _ (p.fst_mem_support_of_mem_edges he) ⟨s, rfl⟩
  · exact hav _ (p.snd_mem_support_of_mem_edges he) ⟨t, rfl⟩

variable [Fintype V] [Fintype W] (P : M.Plan)
variable (r : ∀ j : P.Job, M.G.Walk (P.src j) (P.dst j))

/-- The edges assigned to a piece: its representatives and the route of its job, if any. -/
private def liftedEdges (i : P.pieces) : Set (Sym2 V) :=
  M.repr i.val ∪ {e | ∃ j : P.Job, j.val = i ∧ e ∈ (r j).edgeSet}

private lemma liftedPiece (hr : ∀ j, (r j).IsPath)
    (hav : ∀ j x, x ∈ (r j).support → x ∉ Set.range M.site) (i : P.pieces) :
    ∃ L : M.G.Subgraph, Good L ∧ L.edgeSet = P.liftedEdges r i := by
  classical
  cases hbp : P.bp i with
  | done L good he =>
    refine ⟨L, good, ?_⟩
    rw [he]
    ext e
    refine ⟨Or.inl, ?_⟩
    rintro (hei | ⟨j, hji, _⟩)
    · exact hei
    · have ha := P.arc_mem j
      rw [hji, hbp] at ha
      exact False.elim ha
  | arc d =>
    have hi : i ∈ P.jobs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hbp]; trivial⟩
    let j : P.Job := ⟨i, hi⟩
    obtain ⟨L, good, he⟩ := M.arc_lift (P.data j) (r j) (hr j) (hav j)
    refine ⟨L, good, ?_⟩
    rw [he]
    ext e
    exact or_congr Iff.rfl ⟨fun h ↦ ⟨j, rfl, h⟩, fun ⟨k, hk, he⟩ ↦ (Subtype.ext hk : k = j) ▸ he⟩

private lemma liftedEdges_disjoint
    (hav : ∀ j x, x ∈ (r j).support → x ∉ Set.range M.site)
    (hd : Pairwise (fun i j => Disjoint (r i).edgeSet (r j).edgeSet)) :
    Pairwise (fun i k => Disjoint (P.liftedEdges r i) (P.liftedEdges r k)) := by
  intro i k hik
  have hrepr := M.phys_disjoint i.val.edgeSet_subset k.val.edgeSet_subset
    (P.partition.1 i.property k.property (fun h ↦ hik (Subtype.ext h)))
  have hcross (i : P.pieces) (j : P.Job) : Disjoint (M.repr i.val) (r j).edgeSet :=
    phys_disjoint_walk (r j) (hav j) i.val.edgeSet
  apply Set.disjoint_left.mpr
  rintro e (hi | ⟨a, rfl, ha⟩) (hk | ⟨b, rfl, hb⟩)
  · exact Set.disjoint_left.mp hrepr hi hk
  · exact Set.disjoint_left.mp (hcross i b) hi hb
  · exact Set.disjoint_left.mp (hcross k a) hk ha
  · exact Set.disjoint_left.mp (hd (fun h : a = b ↦ hik (congrArg Subtype.val h))) ha hb

private lemma iUnion_liftedEdges : (⋃ i : P.pieces, P.liftedEdges r i) =
    M.phys M.Q.edgeSet ∪ ⋃ j : P.Job, (r j).edgeSet := by
  have hQ : (⋃ i : P.pieces, i.val.edgeSet) = M.Q.edgeSet := by
    rw [Set.iUnion_subtype]
    exact P.partition.2
  rw [← hQ, M.phys_iUnion]
  ext e
  simp only [liftedEdges, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi | ⟨j, _, hj⟩⟩
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨j, hj⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨j.val, Or.inr ⟨j, rfl, hj⟩⟩

/-- Regard an edge-disjoint family as a decomposition of its own union. In changing
ambient graph we retain each piece's vertex set, so its `Good` proof is unchanged. -/
private lemma bounded_union {ι : Type*} [Fintype ι] {G : SimpleGraph V} (L : ι → G.Subgraph)
    (good : ∀ i, Good (L i)) (disj : Pairwise (fun i k => Disjoint (L i).edgeSet (L k).edgeSet)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Bounded H (Fintype.card ι) ∧ H.edgeSet = ⋃ i, (L i).edgeSet := by
  classical
  let H : SimpleGraph V := ⨆ i, (L i).spanningCoe
  have hsub (i : ι) : (L i).spanningCoe ≤ H := le_iSup (fun k ↦ (L k).spanningCoe) i
  let K (i : ι) : H.Subgraph := {
    verts := (L i).verts
    Adj := (L i).Adj
    adj_sub := fun h ↦ hsub i h
    edge_vert := (L i).edge_vert
    symm := (L i).symm }
  have hE : H.edgeSet = ⋃ i, (L i).edgeSet := by
    simp only [H, edgeSet_iSup, Subgraph.edgeSet_spanningCoe]
  refine ⟨H, iSup_le fun i ↦ (L i).spanningCoe_le, ?_, hE⟩
  refine ⟨Finset.univ.image K, ?_, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    exact good i
  · intro X hX Y hY hXY
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
    exact disj (fun h ↦ hXY (congrArg K h))
  · have hK (i : ι) : (K i).edgeSet = (L i).edgeSet := rfl
    simpa [Finset.set_biUnion_finset_image, hK] using hE.symm

/-- Lift the plan to a cycle-or-edge packing, using exactly the represented edges and
 the supplied routes, with no increase in the number of pieces. -/
theorem realize (hr : ∀ j, (r j).IsPath)
    (hav : ∀ j x, x ∈ (r j).support → x ∉ Set.range M.site)
    (hd : Pairwise (fun i j => Disjoint (r i).edgeSet (r j).edgeSet)) :
    ∃ H : SimpleGraph V, H ≤ M.G ∧ Bounded H P.pieces.card ∧
      H.edgeSet = M.phys M.Q.edgeSet ∪ ⋃ j : P.Job, (r j).edgeSet := by
  classical
  choose L good he using P.liftedPiece r hr hav
  have hL : Pairwise (fun i k => Disjoint (L i).edgeSet (L k).edgeSet) := by
    simpa only [he] using P.liftedEdges_disjoint r hav hd
  obtain ⟨H, hsub, hB, hE⟩ := bounded_union L good hL
  exact ⟨H, hsub, by simpa only [Fintype.card_coe] using hB,
    hE.trans ((Set.iUnion_congr he).trans (P.iUnion_liftedEdges r))⟩

end EGProxy.Model.Plan
