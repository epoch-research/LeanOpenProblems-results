import Submission.HostSchedule

/-! # Scheduling the three inputs produced by a dense contraction

The three job names are disjoint sums in the order `(internal + paired) + proxy`;
physical vertices and the routing graph are shared, not summed or copied.
-/
open SimpleGraph EGJobs EGShell EGScale EGScale.Scale
open scoped Classical

namespace EGHost.Data
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S U : Finset V} {A : ℕ}
  {I J K β γ δ : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem schedule_triple (t : EGHost.Data G S A)
    (o : LocalOracle G t.B t.Z U (hits S.card t.L) (t.L^2))
    {f : Family V I β} {g : Family V J γ} {h : Family V K δ}
    {m ni ne np : ℕ}
    (hm : m ≤ S.card * tier S.card t.L 256)
    (hni : ni ≤ 4 * t.B.card) (hne : ne ≤ m) (hnp : np ≤ S.card)
    (hf : Limits f ni 8 1 0) (hg : Limits g ne (2 * D S.card t.L) (D S.card t.L) 0)
    (hh : Limits h np (2 * D S.card t.L) 1 0)
    (hf' : f.Compatible) (hg' : g.Compatible) (hh' : h.Compatible)
    (hf'' : f.Inside ↑(t.B \ t.Z)) (hg'' : g.Inside ↑(t.B \ t.Z)) (hh'' : h.Inside ↑(t.B \ t.Z)) :
    Nonempty (Schedule (reserveGraph G (t.B \ t.Z) U) ((f.sum g).sum h) ↑U) := by
  have hs : Scale S.card t.L := ⟨t.large,t.room⟩
  have hd : 0 < D S.card t.L := hs.posTier (by decide)
  have hb := Finset.card_le_card t.block_sub
  exact t.schedule o _ hm (by omega) (by omega) (by omega) (limits_triple hf hg hh hd)
    ((hf'.sum hg').sum hh') ((hf''.sum hg'').sum hh'')
end EGHost.Data

namespace EGJobs.Schedule
variable {V I J K β γ δ : Type*} {G : SimpleGraph V} {C U : Finset V}
  {f : Family V I β} {g : Family V J γ} {h : Family V K δ}

/-- The edge relations of different families in a joint schedule are disjoint;
this form feeds the `hd` parameter of the three-pack assembly. -/
theorem triple_separate {A : SimpleGraph V} {F : Set V} (p : Schedule A ((f.sum g).sum h) F) (a b : V) :
    ((∃ i, s(a,b) ∈ (p.left.left.path i).edgeSet) →
      (¬ ∃ j, s(a,b) ∈ (p.left.right.path j).edgeSet) ∧ ¬ ∃ k, s(a,b) ∈ (p.right.path k).edgeSet) ∧
    ((∃ j, s(a,b) ∈ (p.left.right.path j).edgeSet) → ¬ ∃ k, s(a,b) ∈ (p.right.path k).edgeSet) := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨fun ⟨j,hj⟩ ↦ Set.disjoint_left.mp (p.left.left_right_edges i j) hi hj,
      fun ⟨k,hk⟩ ↦ Set.disjoint_left.mp (p.left_right_edges (.inl i) k) hi hk⟩
  · rintro ⟨j,hj⟩ ⟨k,hk⟩; exact Set.disjoint_left.mp (p.left_right_edges (.inr j) k) hj hk

/-- Even a one-edge scheduled path between terminals uses a reserve vertex,
since it is a path in the reserve *graph*. -/
theorem reserve_band {F : Set V} (p : Schedule (reserveGraph G C U) f F) {a b : V}
    (hp : ∃ i, s(a,b) ∈ (p.path i).edgeSet) : a ∈ C ∧ b ∈ C ∧ (a ∈ U ∨ b ∈ U) := by
  obtain ⟨i,hi⟩ := hp
  exact (reserve_adj.mp ((p.path i).adj_of_mem_edges hi)).2

/-- Graph-disjointness and physical side classification for all three scheduled packs. -/
theorem triple_band {F : Set V} (p : Schedule (reserveGraph G C U) ((f.sum g).sum h) F) (a b : V) :
    ((∃ i, s(a,b) ∈ (p.left.left.path i).edgeSet) ∨
     (∃ j, s(a,b) ∈ (p.left.right.path j).edgeSet) ∨ ∃ k, s(a,b) ∈ (p.right.path k).edgeSet) →
    a ∈ C ∧ b ∈ C ∧ (a ∈ U ∨ b ∈ U) := by
  rintro (hi | hw | hq)
  · exact p.left.left.reserve_band hi
  · exact p.left.right.reserve_band hw
  · exact p.right.reserve_band hq
end EGJobs.Schedule
