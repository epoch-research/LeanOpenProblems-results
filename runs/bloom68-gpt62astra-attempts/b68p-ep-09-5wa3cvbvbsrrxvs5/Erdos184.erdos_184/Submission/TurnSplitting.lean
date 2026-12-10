import Submission.FirstReturn

/-! ## Splitting the routing at a repeated vertex
Close the simple segment by interchanging two successors, and recurse on its
edge complement. The only altered comparisons exchange their right endpoints.
Two new descents cannot replace two ascents. If the segment was already a
closed orbit the exchange is the identity and costs nothing.
-/
namespace SortedTurn
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

private theorem two_turns [LinearOrder V] (a b c d : V) :
    fall a d + fall c b ≤ fall a b + fall c d + 1 := by
  unfold fall
  split_ifs <;> first | omega | order

private theorem sum_swap {E : Type*} [DecidableEq E] [LinearOrder V]
    (S : Finset E) (u v : E → V) {a b : E} (ha : a ∈ S) (hb : b ∈ S) :
    ∑ e ∈ S, fall (u e) (v (Equiv.swap a b e)) ≤
      (∑ e ∈ S, fall (u e) (v e)) + (if a = b then 0 else 1) := by
  classical
  by_cases h : a = b
  · subst b; simp
  rw [if_neg h]
  let f e := fall (u e) (v e)
  let g e := fall (u e) (v (Equiv.swap a b e))
  have hb' : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm h, hb⟩
  have same : ∑ e ∈ (S.erase a).erase b, g e = ∑ e ∈ (S.erase a).erase b, f e := by
    apply sum_congr rfl
    intro e he
    rw [mem_erase, mem_erase] at he
    simp [g, f, Equiv.swap_apply_of_ne_of_ne he.2.1 he.1]
  have hpair : g a + g b ≤ f a + f b + 1 := by simpa [g, f] using two_turns (u a) (v a) (u b) (v b)
  change ∑ e ∈ S, g e ≤ (∑ e ∈ S, f e) + 1
  have := S.sum_erase_add f ha
  have := S.sum_erase_add g ha
  have := (S.erase a).sum_erase_add f hb'
  have := (S.erase a).sum_erase_add g hb'
  omega

/-- Reserve a unit when there is still a nonempty collection of closed trails. -/
def occupied {E : Type*} (S : Finset E) : ℕ := if S.Nonempty then 1 else 0

def Routing.turn [LinearOrder V] (R : Routing G) (e : G.edgeSet) : ℕ :=
  fall (R.arc e).fst (R.arc (R.succ e)).snd

namespace Segment
variable {R : Routing G} {S : Finset G.edgeSet} (P : Segment R S)

private abbrev lastEdge := P.q (Fin.last (P.extra+2))
private abbrev predEdge := R.succ.symm (P.q 0)

private theorem same_head : (R.arc P.predEdge).snd = (R.arc P.lastEdge).snd := by
  rw [R.joins, Equiv.apply_symm_apply, P.arrive, Fin.last_add_one]

private theorem not_pred {j} (hj : j ≠ Fin.last (P.extra+2)) : P.q j ≠ P.predEdge := by
  intro h
  have h' := P.follow j hj
  rw [h, predEdge, Equiv.apply_symm_apply] at h'
  have hz := P.injective h'
  exact hj (add_right_cancel (hz.symm.trans (Fin.last_add_one _).symm))

/-- Interchange the continuations of the edge before the segment and its last edge. -/
private def cut : Routing G where
  arc := R.arc
  edge_eq := R.edge_eq
  succ := (Equiv.swap P.predEdge P.lastEdge).trans R.succ
  joins e := by
    change (R.arc e).snd = (R.arc (R.succ (Equiv.swap P.predEdge P.lastEdge e))).fst
    by_cases ha : e = P.predEdge
    · subst e; rw [Equiv.swap_apply_left, P.same_head, R.joins]
    by_cases hb : e = P.lastEdge
    · subst e; rw [Equiv.swap_apply_right, ← P.same_head, R.joins]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb, R.joins]

private theorem cut_step (j) : P.cut.succ (P.q j) = P.q (j+1) := by
  change R.succ (Equiv.swap P.predEdge P.lastEdge (P.q j)) = _
  by_cases hj : j = Fin.last (P.extra+2)
  · subst j; rw [Fin.last_add_one, ← show P.lastEdge = P.q (Fin.last _) from rfl,
      Equiv.swap_apply_right, predEdge, Equiv.apply_symm_apply]
  · rw [Equiv.swap_apply_of_ne_of_ne (P.not_pred hj) (P.injective.ne hj), P.follow j hj]

private theorem pred_inside (stable : Stable R S) : P.predEdge ∈ S :=
  (stable _).mp (by simpa only [predEdge, Equiv.apply_symm_apply] using P.inside 0)

private theorem cut_stable (stable : Stable R S) : Stable P.cut (S \ P.cycle.edges) := by
  have hc (e) : P.cut.succ e ∈ P.cycle.edges ↔ e ∈ P.cycle.edges := by
    simp only [P.edges_eq, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j-1,P.cut.succ.injective ?_⟩
      rw [P.cut_step, sub_add_cancel, hj]
    · rintro ⟨j,rfl⟩; exact ⟨_, (P.cut_step j).symm⟩
  intro e
  rw [mem_sdiff, mem_sdiff, hc]
  apply and_congr_left
  intro _
  change R.succ (Equiv.swap P.predEdge P.lastEdge e) ∈ S ↔ e ∈ S
  rw [stable]
  by_cases ha : e = P.predEdge
  · subst e; simp [P.pred_inside stable, P.inside, lastEdge]
  by_cases hb : e = P.lastEdge
  · subst e; simp [P.pred_inside stable, P.inside, lastEdge]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem cut_cost [LinearOrder V] (stable : Stable R S) :
    ∑ e ∈ S, P.cut.turn e ≤ (∑ e ∈ S, R.turn e) + occupied (S \ P.cycle.edges) := by
  have hh := sum_swap S (fun e ↦ (R.arc e).fst) (fun e ↦ (R.arc (R.succ e)).snd)
    (P.pred_inside stable) (P.inside (Fin.last (P.extra+2)))
  refine le_trans (show ∑ e ∈ S, P.cut.turn e ≤ (∑ e ∈ S, R.turn e) + (if P.predEdge = P.lastEdge then 0 else 1) from hh) ?_
  apply Nat.add_le_add_left
  split_ifs with h
  · exact Nat.zero_le _
  have hm : P.predEdge ∉ P.cycle.edges := by
    rw [P.edges_eq]; rintro he
    obtain ⟨j,_,hj⟩ := mem_image.mp he
    by_cases hj' : j = Fin.last (P.extra+2)
    · subst j; exact h hj.symm
    · exact P.not_pred hj' hj
  have hn : (S \ P.cycle.edges).Nonempty := ⟨P.predEdge, mem_sdiff.mpr ⟨P.pred_inside stable, hm⟩⟩
  simp [occupied, hn]

private theorem cycle_cost [LinearOrder V] : ∑ e ∈ P.cycle.edges, P.cut.turn e = P.cycle.descents := by
  rw [P.edges_eq, sum_image P.injective.injOn]
  apply sum_congr rfl
  intro j _
  change fall _ (R.arc (P.cut.succ (P.q j))).snd = fall _ _
  rw [P.cut_step, P.arrive]; rfl

end Segment

/-- Refinement works for any routing, not just the sorted one. Each extracted
piece is vertex-simple, and every split increases the raw cost by at most one. -/
theorem refine_routing [Fintype V] [LinearOrder V] (S : Finset G.edgeSet) (R : Routing G)
    (stable : Stable R S) : ∃ D : Finset (Cycle G), Partitions D S ∧
      (∑ C ∈ D, (C.descents - 1)) + occupied S ≤ ∑ e ∈ S, R.turn e := by
  classical
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨P⟩ := exists_segment R hs stable
      obtain ⟨D,hD,hbudget⟩ := ih (S \ P.cycle.edges) (sdiff_ssubset P.subset P.cycle.edges_nonempty)
        P.cut (P.cut_stable stable)
      have hnew : P.cycle ∉ D := by
        intro h
        obtain ⟨e,he⟩ := P.cycle.edges_nonempty
        exact (mem_sdiff.mp (hD.subset h he)).2 he
      refine ⟨insert P.cycle D,hD.insert P.subset,?_⟩
      rw [sum_insert hnew, occupied, if_pos hs]
      have hpart := sum_sdiff (f := P.cut.turn) P.subset
      rw [P.cycle_cost] at hpart
      have := P.cut_cost stable
      have := P.cycle.descents_pos
      omega
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅, ⟨by simp, by simp⟩, by simp [occupied]⟩

/-- The sorted-turn partition theorem, including a reserved unit for a nonempty
input. The right side counts only the nonisolated vertices. -/
theorem sorted_turn_partition [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (he : E184Research.EvenDegrees G) : ∃ D : Finset (Cycle G), Partitions D univ ∧
      (∑ C ∈ D, (C.descents - 1)) + occupied (univ : Finset G.edgeSet) ≤ G.support.ncard := by
  obtain ⟨R,hR⟩ := exists_sorted_routing G he
  obtain ⟨D,hD,h⟩ := refine_routing univ R (by simp [Stable])
  exact ⟨D, hD, h.trans hR⟩

end
end SortedTurn
