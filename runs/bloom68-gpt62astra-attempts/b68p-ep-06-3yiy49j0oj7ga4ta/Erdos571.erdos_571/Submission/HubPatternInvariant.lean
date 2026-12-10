import Submission.HubPatternLift

/-! # Connectivity and the iterated two-active-hub invariant -/

namespace PowerAlgebra.Pattern
open SimpleGraph HubLift

variable {r a b : ℕ} (P : Pattern r a b) (m : ℕ)

/-- No new hub is wasted: there is a moving vertex of each old side. -/
def BothInnerSides : Prop := ∀ c : Bool, ∃ n : Fin a, P.side (.inr n) = c

/-- Connectivity of a whole replacement path, including every intermediate position. -/
theorem hubLift_reachable_point (e : Fin b) (j : Fin (m+2)) :
    (P.hubLift m).graph.Reachable (encode (.branch (P.left e))) (encode (point P m e j)) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih => exact ih.trans (P.hubLift_segment m e j).reachable

/-- Replace each old step in a walk by the full path in the new graph. -/
private theorem hubLift_reachable_branches {v w : Label r a} (p : P.graph.Walk v w) :
    (P.hubLift m).graph.Reachable (encode (.branch v)) (encode (.branch w)) := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    apply Reachable.trans _ ih
    rcases P.graph_adj.mp h with ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · simpa only [point_last] using P.hubLift_reachable_point m e (Fin.last _)
    · simpa only [point_last] using (P.hubLift_reachable_point m e (Fin.last _)).symm

/-- Every old branch is connected by replacement paths, each midpoint is on
one of those paths, and both hubs have a direct spoke to an old nonroot. -/
theorem hubLift_connected (hc : P.graph.Connected) (hs : P.BothInnerSides) :
    (P.hubLift m).graph.Connected := by
  obtain ⟨v₀⟩ := hc.nonempty
  have branch (v : Label r a) := P.hubLift_reachable_branches m (hc v₀ v).some
  apply (P.hubLift m).graph.connected_iff_exists_forall_reachable.mpr
  refine ⟨encode (.branch v₀), fun x => ?_⟩
  obtain ⟨v,rfl⟩ := (labelEquiv (r := r) (a := a) (b := b) (m := m)).surjective x
  rcases v with v | c | ⟨e,j⟩
  · exact branch v
  · obtain ⟨n,rfl⟩ := hs c
    exact (branch (.inr n)).trans (P.hubLift_spoke m n).symm.reachable
  · apply (branch (P.left e)).trans
    simpa only [labelEquiv_apply, point_mid] using P.hubLift_reachable_point m e j.succ.castSucc

/-- For odd length the old moving witnesses keep their colors. For even
length the old nonroots witness `false`, and position one on a link witnesses
`true`. This really is a new nonroot since in this case `m > 0`. -/
theorem hubLift_bothInnerSides (hs : P.BothInnerSides) (hb : 0 < b) : (P.hubLift m).BothInnerSides := by
  intro c
  obtain ⟨n,hn⟩ := hs c
  have old : (P.hubLift m).side (.inr (innerEquiv (.inl n))) = branchSide m c := by
    change (P.hubLift m).side (encode (.branch (.inr n))) = _
    rw [P.hubLift_side_encode]; simp [color, hn]
  cases c with
  | false => exact ⟨_, old⟩
  | true =>
    cases h : (m+1).bodd with
    | true => exact ⟨_, by simpa only [branchSide, h, Bool.true_and] using old⟩
    | false =>
      have hm : 0 < m := by cases m <;> simp_all
      let e : Fin b := ⟨0,hb⟩
      let j : Fin m := ⟨0,hm⟩
      refine ⟨innerEquiv (.inr (j,e)), ?_⟩
      change (P.hubLift m).side (encode (.mid e j)) = true
      rw [P.hubLift_side_encode]; simp [color, j]

/-- A nonempty root set, connectivity, and a moving representative on each side. -/
structure HubInvariant : Prop where
  root_pos : 0 < r
  connected : P.graph.Connected
  bothInnerSides : P.BothInnerSides

namespace HubInvariant
variable {P : Pattern r a b}

theorem inner_pos (h : P.HubInvariant) : 0 < a := (h.bothInnerSides false).choose.pos

theorem edges_pos (h : P.HubInvariant) : 0 < b :=
  h.inner_pos.trans_le (P.interior_le_edges_of_connected h.connected h.root_pos)

/-- In particular no root (retained or new) is isolated. -/
theorem not_isIsolated (h : P.HubInvariant) : ∀ v, ¬ P.graph.IsIsolated v :=
  (P.interior_pos_iff_no_isolates h.connected h.root_pos).mp h.inner_pos

theorem root_degree_pos (h : P.HubInvariant) [DecidableRel P.graph.Adj] (u : Fin r) : 0 < P.graph.degree (.inl u) :=
  (P.graph.degree_pos_iff_exists_adj _).mpr (exists_adj_iff_not_isIsolated.mpr (h.not_isIsolated _))

/-- The same hypotheses hold for the next rooted operation with *any* path length. -/
theorem hubLift (h : P.HubInvariant) (m : ℕ) : (P.hubLift m).HubInvariant where
  root_pos := by omega
  connected := P.hubLift_connected m h.connected h.bothInnerSides
  bothInnerSides := P.hubLift_bothInnerSides m h.bothInnerSides h.edges_pos

end HubInvariant

/-- The two-edge path rooted at one end. Unlike the singly rooted one-edge
seed, this linear-density seed already has moving labels on *both* sides. -/
def hubSeed : Pattern 1 2 2 where
  side := Sum.elim (fun _ => false) (fun n => decide (n = 0))
  left e := if e = 0 then .inl 0 else .inr 1
  right _ := .inr 0
  left_side e := by fin_cases e <;> decide
  right_side _ := rfl
  simple := by intro e f h; fin_cases e <;> fin_cases f <;> first | rfl | contradiction
  root_independent _ := Or.inr ⟨0,rfl⟩

theorem hubSeed_invariant : hubSeed.HubInvariant where
  root_pos := by decide
  connected := by
    apply hubSeed.graph.connected_iff_exists_forall_reachable.mpr
    refine ⟨.inr 0, ?_⟩
    rintro (u | n)
    · fin_cases u; exact (hubSeed.graph_edge 0).symm.reachable
    · fin_cases n
      · rfl
      · exact (hubSeed.graph_edge 1).symm.reachable
  bothInnerSides := by
    intro c; cases c
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

/-- Each positive clean power of the seed is a tree (a star with subdivided arms). -/
theorem hubSeed_powerGraph_isTree (t : ℕ) (ht : 0 < t) : (hubSeed.powerGraph t).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hubSeed.powerGraph_connected hubSeed_invariant.connected (by decide) ht, ?_⟩
  simp only [Nat.card_coe_set_eq, powerGraph_edgeSet_ncard, PowerLabel, Nat.card_sum, Nat.card_fin, Nat.card_prod]
  omega

end PowerAlgebra.Pattern
