import Submission.Piece

/-!
# Completing a port packing

First append the solved pieces and the routed pieces. Once this pack covers every
edge internal to `B`, only uncovered edges of the cut between `B` and its
complement are needed. A bipartite packing oracle deals with that cut in one call.
-/

namespace EG184

open SimpleGraph

variable {V : Type*}

/-- Append two edge-disjoint packs, with exact coverage and additive length.
The edge union uses the caller's equality decision procedure. -/
theorem port_glue_packs [DecidableEq (Sym2 V)] {G : SimpleGraph V} {L M : List (Piece G)}
    (hL : IsPack L) (hM : IsPack M) (hdis : Disjoint (covered L) (covered M)) :
    IsPack (L ++ M) ∧ covered (L ++ M) = covered L ∪ covered M ∧
      (L ++ M).length = L.length + M.length := by
  refine ⟨isPack_append.mpr ⟨hL, hM, hdis⟩, ?_, List.length_append⟩
  ext e
  simp only [covered_append, Finset.mem_union]

/-- Glue a solved prefix to a disjoint routed pack. Routing need only *contain*
`dem`: its additional connector edges need not belong to the old target. -/
theorem port_glue_routed [DecidableEq (Sym2 V)] {G : SimpleGraph V}
    {pre M : List (Piece G)} {dem target : Finset (Sym2 V)}
    (hpre : IsPack pre) (hM : IsPack M) (hdis : Disjoint (covered pre) (covered M))
    (hBB : covered pre ∪ dem = target) (hroute : dem ⊆ covered M) :
    IsPack (pre ++ M) ∧ target ⊆ covered (pre ++ M) := by
  obtain ⟨hp, hcov, _⟩ := port_glue_packs hpre hM hdis
  refine ⟨hp, ?_⟩
  rw [← hBB, hcov]
  exact Finset.union_subset_union_right hroute

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable (bip : ∀ (S : Finset (Sym2 V)) (t : Finset V) (c : V → Bool),
  (∀ u v, s(u,v) ∈ S → G.Adj u v) →
  (∀ u v, s(u,v) ∈ S → u ∈ t ∧ v ∈ t) →
  (∀ u v, s(u,v) ∈ S → c u ≠ c v) →
  ∃ M : List (Piece G), IsPack M ∧ covered M = S ∧ M.length ≤ 2 * t.card)

include bip

/-- The actual extension is `L ++ M`. The suffix costs at most twice the vertex
count and covers *exactly* those crossing edges not already used by `L`. -/
theorem port_cleanup_append (B : Finset V) (L : List (Piece G)) (hp : IsPack L)
    (hcov : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → s(u,v) ∈ covered L) :
    ∃ M : List (Piece G), IsPack (L ++ M) ∧
      (∀ u ∈ B, ∀ v, G.Adj u v → s(u,v) ∈ covered (L ++ M)) ∧
      M.length ≤ 2 * Fintype.card V ∧
      (∀ u v, s(u,v) ∈ covered M ↔ G.Adj u v ∧
        (u ∈ B ∧ v ∉ B ∨ u ∉ B ∧ v ∈ B) ∧ s(u,v) ∉ covered L) := by
  classical
  let S := (G.between (B : Set V) (B : Set V)ᶜ).edgeFinset \ covered L
  have hS (u v : V) : s(u,v) ∈ S ↔ G.Adj u v ∧
      (u ∈ B ∧ v ∉ B ∨ u ∉ B ∧ v ∈ B) ∧ s(u,v) ∉ covered L := by
    simp only [S, Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, between_adj,
      Set.mem_compl_iff, Finset.mem_coe, and_assoc]
  obtain ⟨M, hpM, hM, hn⟩ := bip S Finset.univ (fun u => decide (u ∈ B))
    (fun u v h => ((hS u v).mp h).1) (fun u v _ => ⟨Finset.mem_univ u, Finset.mem_univ v⟩) (by
      intro u v h
      rcases ((hS u v).mp h).2.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv])
  have hdis : Disjoint (covered L) (covered M) := by
    rw [hM]
    exact Finset.disjoint_sdiff
  refine ⟨M, isPack_append.mpr ⟨hp, hpM, hdis⟩, ?_, by simpa only [Finset.card_univ] using hn, ?_⟩
  · intro u hu v huv
    simp only [covered_append, Finset.mem_union]
    by_cases he : s(u,v) ∈ covered L
    · exact Or.inl he
    · have hv : v ∉ B := fun h => he (hcov u hu v h huv)
      exact Or.inr (hM ▸ (hS u v).mpr ⟨huv, Or.inl ⟨hu, hv⟩, he⟩)
  · intro u v
    rw [hM]
    exact hS u v

/-- Complete coverage of `B`, retaining the original pieces and paying a single
linear allowance for all missing edges incident to `B`. -/
theorem port_cleanup (B : Finset V) (L : List (Piece G)) (hp : IsPack L)
    (hcov : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → s(u,v) ∈ covered L) :
    ∃ N : List (Piece G), IsPack N ∧
      (∀ u ∈ B, ∀ v, G.Adj u v → s(u,v) ∈ covered N) ∧
      N.length ≤ L.length + 2 * Fintype.card V := by
  obtain ⟨M, hpack, hinc, hlen, _⟩ := port_cleanup_append G bip B L hp hcov
  exact ⟨L ++ M, hpack, hinc, List.length_append ▸ Nat.add_le_add_left hlen L.length⟩

/-- One-call version for a preprocessing target covering the internal edges of
`B` and a routed pack containing the outstanding demand. No condition on extra
routed edges is needed beyond disjointness from `pre`. -/
theorem port_cleanup_glue [DecidableEq (Sym2 V)] (B : Finset V) (pre M : List (Piece G))
    {dem target : Finset (Sym2 V)}
    (hpre : IsPack pre) (hM : IsPack M) (hdis : Disjoint (covered pre) (covered M))
    (hBB : covered pre ∪ dem = target) (hroute : dem ⊆ covered M)
    (hinside : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → s(u,v) ∈ target) :
    ∃ N : List (Piece G), IsPack N ∧
      (∀ u ∈ B, ∀ v, G.Adj u v → s(u,v) ∈ covered N) ∧
      N.length ≤ pre.length + M.length + 2 * Fintype.card V := by
  obtain ⟨hp, htarget⟩ := port_glue_routed hpre hM hdis hBB hroute
  simpa only [List.length_append] using port_cleanup G bip B (pre ++ M) hp
    (fun u hu v hv huv => htarget (hinside u hu v hv huv))

end EG184
