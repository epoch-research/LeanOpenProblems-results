import FormalConjecturesUtil

/-! # Loss of edge expansion under restriction and sparse edge deletions -/

namespace Erdos184.ExpansionLoss
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

/-- Finite-set expansion; definitionally the shared `CutExpands` predicate. -/
abbrev Expands (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (s : ℕ) : Prop :=
  ∀ A ⊆ C, s * min A.card (C \ A).card ≤ (G.interedges A (C \ A)).card

omit [DecidableEq V] in
private theorem card_swap (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (G.interedges A B).card = (G.interedges B A).card := by
  have := G.symm
  exact Rel.card_interedges_comm _ _

/-- It suffices to test a cut from its smaller side. -/
theorem of_small_side {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {s : ℕ}
    (h : ∀ A ⊆ C, A.card ≤ (C\A).card → s*A.card ≤ (G.interedges A (C\A)).card) :
    Expands G C s := by
  intro A hA
  rcases le_total A.card (C\A).card with hle | hle
  · simpa only [min_eq_left hle] using h A hA hle
  · have hd : C \ (C\A) = A := by ext x; simp only [mem_sdiff]; grind
    rw [min_eq_right hle, card_swap]
    simpa only [hd] using h (C\A) sdiff_subset (hd.symm ▸ hle)

/-- A uniform bound on the number of discarded partners in each row gives an
edge-count bound for the entire bipartite cut. -/
private theorem card_le_rows (r : V → V → Prop) [DecidableRel r] (A B : Finset V)
    {h : ℕ} (hcap : ∀ x ∈ A, (B.filter (r x)).card ≤ h) :
    (Rel.interedges r A B).card ≤ h * A.card := by
  rw [Rel.interedges_eq_biUnion]
  apply card_biUnion_le.trans
  calc (∑ x ∈ A, ((B.filter (r x)).map ⟨(x, ·), Prod.mk_right_injective x⟩).card)
      = ∑ x ∈ A, (B.filter (r x)).card := by simp
    _ ≤ ∑ _ ∈ A, h := sum_le_sum hcap
    _ = _ := by simp [Nat.mul_comm]

/-- Simultaneously restrict from `C` to `B` and from `G` to a different ambient graph `K`.
It is enough that at each surviving vertex at most `b` old neighbors were lost, counting both
neighbors outside `B` and neighbors no longer adjacent in `K`. No global graph inclusion needed. -/
theorem of_bounded_loss {G K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel K.Adj]
    {C B : Finset V} {s b : ℕ} (hg : Expands G C s) (hB : B ⊆ C)
    (hlost : ∀ x ∈ B, (C.filter fun y ↦ G.Adj x y ∧ ¬ (y ∈ B ∧ K.Adj x y)).card ≤ b) :
    Expands K B (s-b) := by
  classical
  apply of_small_side
  intro A hA hsmall
  have hbc : B\A ⊆ C\A := by grind
  have hle : A.card ≤ (C\A).card := hsmall.trans (card_le_card hbc)
  have he := hg A (hA.trans hB)
  rw [min_eq_left hle] at he
  let loss (x y : V) : Prop := G.Adj x y ∧ ¬(y ∈ B ∧ K.Adj x y)
  have hsub : G.interedges A (C\A) ⊆ K.interedges A (B\A) ∪ Rel.interedges loss A C := by
    intro e heG
    obtain ⟨hx, hy, hxy⟩ := G.mem_interedges_iff.mp heG
    rcases mem_sdiff.mp hy with ⟨hyC,hya⟩
    by_cases hk : e.2 ∈ B ∧ K.Adj e.1 e.2
    · exact mem_union_left _ <| K.mem_interedges_iff.mpr ⟨hx, mem_sdiff.mpr ⟨hk.1, hya⟩, hk.2⟩
    · exact mem_union_right _ <| Rel.mem_interedges_iff.mpr ⟨hx, hyC, hxy, hk⟩
  have hcost : (Rel.interedges loss A C).card ≤ b * A.card := by
    apply card_le_rows
    intro x hx
    exact hlost x (hA hx)
  have hbd := he.trans <| (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hcost _))
  rw [Nat.sub_mul]
  omega

/-- Deleting `H` costs at most `H.card` units of cut expansion. -/
theorem sdiff_vertices {G : SimpleGraph V} [DecidableRel G.Adj] {C H : Finset V} {s : ℕ}
    (hg : Expands G C s) : Expands G (C\H) (s-H.card) := by
  apply of_bounded_loss hg sdiff_subset
  intro v hv
  apply card_le_card
  intro y hy
  obtain ⟨hyC, hvy, hnot⟩ := mem_filter.mp hy
  by_contra hn
  exact hnot ⟨mem_sdiff.mpr ⟨hyC,hn⟩, hvy⟩

/-- Removing the edges of a graph of maximum degree `b` (on the core) costs at most `b`
in the expansion parameter. -/
theorem sdiff_edges {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {C : Finset V} {s b : ℕ} (hg : Expands G C s)
    (hd : ∀ x ∈ C, (C.filter (H.Adj x)).card ≤ b) : Expands (G\H) C (s-b) := by
  apply of_bounded_loss hg (Subset.rfl)
  intro x hx
  refine (card_le_card (t := C.filter (H.Adj x)) ?_).trans (hd x hx)
  intro y hy
  obtain ⟨hyC, hvy, hnot⟩ := mem_filter.mp hy
  apply mem_filter.mpr
  refine ⟨hyC, by_contra fun hn ↦ hnot ⟨hyC, (G.sdiff_adj H x y).mpr ⟨hvy,hn⟩⟩⟩

/-- Special case for the union of used walk-edge finsets, measured by incidence counts. -/
theorem deleteEdges {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {s b : ℕ}
    (hg : Expands G C s) (E : Finset (Sym2 V))
    (hd : ∀ x ∈ C, (E.filter (fun e ↦ x ∈ e)).card ≤ b) :
    Expands (G.deleteEdges (E : Set (Sym2 V))) C (s-b) := by
  apply of_bounded_loss hg (Subset.rfl)
  intro x hx
  refine (Finset.card_le_card_of_injOn (fun y ↦ s(x,y)) ?_ ?_).trans (hd x hx)
  · intro y hy
    obtain ⟨hyC, hxy, hnot⟩ := mem_filter.mp hy
    have he : s(x,y) ∈ E := by
      by_contra hn
      exact hnot ⟨hyC, SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hn⟩⟩
    exact mem_filter.mpr ⟨he, Sym2.mem_mk_left x y⟩
  · intro y _ z _ h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1

/-- The induced graph on a set of expanding vertices satisfies the same cut condition on its
whole (subtype) universe. -/
theorem induce_univ {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V} {s : ℕ}
    (hg : Expands G C s) : Expands (G.induce (C : Set V)) Finset.univ s := by
  classical
  let f : ↥C ↪ V := .subtype _
  have hfull : (univ : Finset ↥C).map f = C := by simpa [f] using (attach_map_val (s := C))
  intro A hA
  have hmap : A.map f ⊆ C := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := mem_map.mp hy
    exact z.property
  have h := hg (A.map f) hmap
  have hcompl : (univ \ A).map f = C \ A.map f := by rw [Finset.map_sdiff, hfull]
  rw [← hcompl, card_map, card_map] at h
  convert h using 1
  apply Finset.card_bij (fun (p : ↥C × ↥C) _ ↦ (f p.1, f p.2))
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := (G.induce (C : Set V)).mem_interedges_iff.mp hp
    exact G.mem_interedges_iff.mpr ⟨mem_map_of_mem f h1, mem_map_of_mem f h2, h3⟩
  · intro a ha b hb hab
    exact Prod.ext (f.injective (congrArg Prod.fst hab)) (f.injective (congrArg Prod.snd hab))
  · intro z hz
    obtain ⟨hm1,hm2,hadj⟩ := G.mem_interedges_iff.mp hz
    obtain ⟨a, ha, ha'⟩ := mem_map.mp hm1
    obtain ⟨b, hb, hb'⟩ := mem_map.mp hm2
    refine ⟨(a,b), (G.induce (C : Set V)).mem_interedges_iff.mpr ⟨ha,hb,?_⟩, Prod.ext ha' hb'⟩
    exact SimpleGraph.induce_adj.mpr (show G.Adj (f a) (f b) by simpa only [ha', hb'] using hadj)

end Erdos184.ExpansionLoss
