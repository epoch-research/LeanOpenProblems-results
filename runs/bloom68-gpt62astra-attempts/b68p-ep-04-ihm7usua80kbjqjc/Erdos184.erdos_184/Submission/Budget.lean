import Submission.Peel
import Submission.Localize

/-!
# A linear budget for cycle and edge partitions

There are two charges in the recursion. Removing a cycle of weight at least
one pays for its one piece by decreasing a summable degree potential. In the
absence of such a cycle, longest-path rotations localize a light set `S`
whose closed neighborhood has at most three times its order.

For small `S` the incident edges can be paid for individually. At the large
scales, `Clusters` constructs disjoint expanding sets in its neighborhood;
`Bridges` reserves edges for transitions between these sets and selects a
positive fraction `A` of `S`. `Prep` partitions the internal graph into
paths with bounded endpoint load. Following loop-erased label sequences
(`Blueprint`) and linking inside the expanding sets (`Link`, `Return`)
closes those paths without reusing edges. The remaining edges incident to
`A` are bipartite, where ordering the turns of a trail gives a separate
linear partition (`Bip`). Thus the entire peel costs a constant times
`A.card` *once*: the next active vertex set excludes `A`.
-/

namespace EG
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

open Classical in
private theorem budget_aux (m : ℕ) (G : SimpleGraph V) (U : Finset V)
    (measure_eq : G.edgeFinset.card + U.card = m)
    (supp : ∀ e ∈ G.edgeFinset, ∀ v ∈ e, v ∈ U) :
    ∃ b : ℕ, Pack G.edgeFinset b ∧ (b : ℝ) ≤ potential G + (peelRate : ℝ)*U.card := by
  classical
  induction m using Nat.strong_induction_on generalizing G U with
  | h m ih =>
    rcases G.edgeFinset.eq_empty_or_nonempty with hzero | nonempty
    · refine ⟨0, hzero ▸ Pack.empty, ?_⟩
      exact_mod_cast add_nonneg (potential_nonneg G) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rcases localize G U (wt G) nonempty supp (wt_pos G) (wt_lt_one G) with
      ⟨v, p, hcycle, heavy⟩ | ⟨S, W, hS, hSW, hWU, hN, hW, light⟩
    · -- The cycle is one piece; its vertices lose at least their original weights.
      let C := p.toSubgraph.spanningCoe
      let H := G \ C
      have hle : C ≤ G := p.toSubgraph.spanningCoe_le
      have edges : C.edgeFinset = p.edges.toFinset := by
        ext e; simp [C, Subgraph.edgeSet_spanningCoe]
      have hCH {f : Fintype H.edgeSet} : @edgeFinset V H f = G.edgeFinset \ C.edgeFinset := by ext e; simp [H]
      have Csub : C.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hle
      have nonzero : C.edgeFinset.Nonempty := edges ▸
        ((List.toFinset_nonempty_iff _).mpr (Walk.edges_eq_nil.not.mpr hcycle.not_nil))
      have hcard := card_sdiff_add_card_eq_card Csub
      have lt : (G.edgeFinset \ C.edgeFinset).card + U.card < m := by
        have := nonzero.card_pos; omega
      obtain ⟨b, hp, hb⟩ := ih _ lt H U (by rw [hCH]) (fun e he => supp e
        (mem_sdiff.mp (hCH ▸ he)).1)
      have pc : Pack C.edgeFinset 1 := edges ▸ Pack.cycle hcycle
      rw [hCH] at hp
      have hall := Pack.union hp pc sdiff_disjoint
      rw [sdiff_union_of_subset Csub] at hall
      have pay := potential_drop p hcycle
      change potential H + _ ≤ potential G at pay
      exact ⟨b+1, hall, by push_cast; linarith⟩
    · -- Pay the complete peel, and remove the charged vertices from `U`.
      obtain ⟨A, hAS, hA, F, hFG, hpack, paid⟩ := peel G S W hS hSW hN hW light
      let H := G.deleteEdges (F : Set (Sym2 V))
      have edges {f : Fintype H.edgeSet} : @edgeFinset V H f = G.edgeFinset \ F := by ext e; simp [H]
      have hAU := hAS.trans (hSW.trans hWU)
      have hcard := card_sdiff_add_card_eq_card hAU
      have suppH {f : Fintype H.edgeSet} : ∀ e ∈ @edgeFinset V H f, ∀ v ∈ e, v ∈ U \ A := by
        intro e he v hv
        obtain ⟨heG, heF⟩ := mem_sdiff.mp (edges ▸ he)
        exact mem_sdiff.mpr ⟨supp e heG v hv, fun ha => heF (paid e heG ⟨v,hv,ha⟩)⟩
      have lt : (G.edgeFinset \ F).card + (U \ A).card < m := by
        have hle : (G.edgeFinset \ F).card ≤ G.edgeFinset.card := card_le_card sdiff_subset
        have := hA.card_pos
        omega
      obtain ⟨b, hp, hb⟩ := ih _ lt H (U \ A) (by rw [edges]) suppH
      rw [edges] at hp
      have hall := Pack.union hp hpack sdiff_disjoint
      rw [sdiff_union_of_subset hFG] at hall
      have pay : potential H ≤ potential G := potential_mono (G.deleteEdges_le _)
      have orders : ((U \ A).card : ℝ) + (A.card : ℝ) = U.card := by exact_mod_cast hcard
      refine ⟨b + peelRate*A.card, hall, ?_⟩
      push_cast
      rw [← orders, mul_add]
      linarith

open Classical in
/-- Specialize the amortized bound to the initial active set of all vertices. -/
theorem linearPack (G : SimpleGraph V) :
    ∃ b : ℕ, Pack G.edgeFinset b ∧
      (b : ℝ) ≤ (series + peelRate) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨b, hp, hb⟩ := budget_aux _ G univ rfl (fun _ _ _ _ => mem_univ _)
  rw [card_univ] at hb
  exact ⟨b, hp, by rw [add_mul]; linarith [potential_le_series G]⟩

end EG
