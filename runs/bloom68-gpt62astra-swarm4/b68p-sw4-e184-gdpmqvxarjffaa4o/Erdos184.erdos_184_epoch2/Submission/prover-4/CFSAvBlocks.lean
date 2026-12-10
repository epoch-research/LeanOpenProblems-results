import Submission.CFSAvChunk

/-! # Partition into blocks with bounded maximum and total order -/

namespace EG.CFS.Avg

variable {V : Type*} [DecidableEq V]

private theorem vertex_of_mem_edge {E : Finset (Sym2 V)} {e : Sym2 V} {v : V}
    (he : e ∈ E) (hv : v ∈ e) : v ∈ verts E :=
  Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hv⟩

/-- Give every edge touching `S` to this block, including the edges to its boundary. -/
private theorem split_touch (E : Finset (Sym2 V)) (X S : Finset V) (hX : verts E ⊆ X) :
    ∃ F ⊆ E, verts F ⊆ S ∪ boundary E X S ∧ verts (E \ F) ⊆ X \ S := by
  classical
  let F := E.filter (fun e ↦ ∃ a ∈ S, a ∈ e)
  refine ⟨F, Finset.filter_subset _ _, ?_, ?_⟩
  · intro v hv
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨heE,a,ha,hae⟩ := Finset.mem_filter.mp he
    by_cases hvS : v ∈ S
    · exact Finset.mem_union_left _ hvS
    apply Finset.mem_union_right _ ∘ mem_boundary.mpr
    refine ⟨hX (vertex_of_mem_edge heE (Sym2.mem_toFinset.mp hve)), hvS, a, ha, ?_⟩
    obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hve) with rfl|rfl
    · contradiction
    · exact heE
  · intro v hv
    obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨heE,heF⟩ := Finset.mem_sdiff.mp he
    have hve' := Sym2.mem_toFinset.mp hve
    exact Finset.mem_sdiff.mpr ⟨hX (vertex_of_mem_edge heE hve'),
      fun hvS ↦ heF (Finset.mem_filter.mpr ⟨heE,v,hvS,hve'⟩)⟩

/-- Each entry consists of its assigned edges and an ambient finite support. -/
abbrev Block (V : Type*) := Finset (Sym2 V) × Finset V

def allEdges (P : List (Block V)) : Finset (Sym2 V) := P.foldr (fun z E ↦ z.1 ∪ E) ∅

def totalOrder (P : List (Block V)) : ℕ := (P.map fun z ↦ z.2.card).sum

/-- The edge sets partition `E`. Individual orders and the *sum* of the orders
are both controlled, even though boundary vertices can occur in several blocks. -/
structure Blocks (E : Finset (Sym2 V)) (n L : ℕ) (P : List (Block V)) : Prop where
  part : ∀ z ∈ P, z.1 ⊆ E ∧ verts z.1 ⊆ z.2 ∧ z.2.card ≤ 3*(L+1)
  separate : P.Pairwise (fun a b ↦ Disjoint a.1 b.1)
  unite : allEdges P = E
  total : totalOrder P ≤ 2*n

/-- A bounded-circumference graph localizes to blocks of order at most `3*(L+1)`
and total order at most `2*|X|`. Each new boundary is paid for by the vertices peeled. -/
theorem localize (E : Finset (Sym2 V)) (X : Finset V) (L : ℕ)
    (hX : verts E ⊆ X) (hcirc : ShortCycles E L) : ∃ P, Blocks E X.card L P := by
  classical
  induction X using Finset.strongInductionOn generalizing E with
  | _ X ih =>
    by_cases hsmall : X.card ≤ 3*(L+1)
    · refine ⟨[(E,X)], ?_⟩
      constructor
      · intro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact ⟨Finset.Subset.rfl, hX, hsmall⟩
      · simp
      · simp [allEdges]
      · simpa [totalOrder] using (show X.card ≤ 2*X.card by omega)
    obtain ⟨S,hSX,hqS,h2S,hB⟩ := short_boundary_chunk E X L (L+1) (by omega) (by omega) hcirc
    let Z := S ∪ boundary E X S
    have hZ : Z.card ≤ S.card + (L+1) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hB _)
    obtain ⟨F,hFE,hFZ,hrest⟩ := split_touch E X S hX
    let G := E \ F
    have hGE : G ⊆ E := Finset.sdiff_subset
    have hd : Disjoint F G := Finset.disjoint_sdiff
    obtain ⟨P,hP⟩ := ih (X \ S) (Finset.sdiff_ssubset hSX (Finset.card_pos.mp (by omega))) G hrest
      (fun l hn hl he ↦ hcirc l hn hl (he.trans hGE))
    refine ⟨(F,Z) :: P, ?_⟩
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨hFE,hFZ,by dsimp; omega⟩
      · obtain ⟨he,hv,hm⟩ := hP.part z hz
        exact ⟨he.trans hGE,hv,hm⟩
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ hd.mono_right (hP.part z hz).1,hP.separate⟩
    · change F ∪ allEdges P = E
      rw [hP.unite]; exact Finset.union_sdiff_of_subset hFE
    · change Z.card + totalOrder P ≤ 2*X.card
      have := hP.total
      have := Finset.card_sdiff_add_card_eq_card hSX
      omega

end EG.CFS.Avg
