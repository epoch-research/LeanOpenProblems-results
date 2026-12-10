import Submission.Proof.UnbalancedCycle.LayerBase
import Submission.Proof.UnbalancedCycle.Peeling

/-! No degree-8 core can lie between BFS levels i and i+1 for 1 ≤ i ≤ 3
in a C8-free graph. Peeling turns this into a linear edge bound on those levels. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open SimpleGraph Finset Fintype
namespace UnbalancedCycle
universe u
variable {V : Type u} [Fintype V]
noncomputable section
open scoped Classical

lemma layer_core_no_lower_vertex {G H : SimpleGraph V} (R : RootedLevels G)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hHG : H ≤ G) (hl : Layered H R.depth i)
    (hc : CoreDegree H 8) (hfree : (cycleGraph 8).Free G)
    {x : V} (hx : R.depth x = i) (hdx : 0 < H.degree x) : False := by
  obtain ⟨y, p, hp, hlen, _⟩ := exists_path_avoiding H hc ∅ 6 (by simp) x hdx (by simp)
  have hy : R.depth y = i := hl.even_walk_level p hx (show p.length = 2 * 3 from hlen)
  suffices heq : R.parent x = R.parent y from
    hfree (R.copy8_of_six_parent_eq hHG hl p hp hlen hx hy hi heq)
  interval_cases i
  · exact (R.first x hx).trans (R.first y hy).symm
  · have hfour : ∀ ⦃a b : V⦄ (q : H.Walk a b), q.IsPath → q.length = 4 →
          R.depth a = 2 → R.depth b = 2 → R.parent a = R.parent b := by
      intro a b q hq hql ha hb
      exact R.parent_eq_of_four hHG hl hfree q hq hql ha hb (by decide)
        ((R.grandparent_at_two ha).trans (R.grandparent_at_two hb).symm)
    exact (hl.even_walk_invariant R.parent
      (fun _ _ _ ha hab hbc => two_step_invariant_of_four hc hl R.parent hfour ha hab hbc)
      p hx (show p.length = 2 * 3 from hlen)).2
  · have hgrand : ∀ ⦃a z b : V⦄, R.depth a = 3 → H.Adj a z → H.Adj z b →
          R.parent (R.parent a) = R.parent (R.parent b) :=
      fun _ _ _ ha haz hzb => R.grandparent_eq_of_two hHG hl hfree ha haz hzb
    have hfour : ∀ ⦃a b : V⦄ (q : H.Walk a b), q.IsPath → q.length = 4 →
          R.depth a = 3 → R.depth b = 3 → R.parent a = R.parent b := by
      intro a b q hq hql ha hb
      apply R.parent_eq_of_four hHG hl hfree q hq hql ha hb (by decide)
      exact (hl.even_walk_invariant (fun v => R.parent (R.parent v)) hgrand
        q ha (show q.length = 2 * 2 from hql)).2
    exact (hl.even_walk_invariant R.parent
      (fun _ _ _ ha hab hbc => two_step_invariant_of_four hc hl R.parent hfour ha hab hbc)
      p hx (show p.length = 2 * 3 from hlen)).2

/-- The central fixed-even-cycle lemma. Its conclusion really excludes all
edges in such a core; short cycles are allowed and are never substituted for C8. -/
theorem layer_core_eq_bot {G H : SimpleGraph V} (R : RootedLevels G)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hHG : H ≤ G) (hl : Layered H R.depth i)
    (hc : CoreDegree H 8) (hfree : (cycleGraph 8).Free G) : H = ⊥ := by
  apply le_bot_iff.mp
  intro x y hxy
  rcases hl hxy with ⟨hx, _⟩ | ⟨_, hy⟩
  · exact (layer_core_no_lower_vertex R hi hi' hHG hl hc hfree hx
      ((H.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩)).elim
  · exact (layer_core_no_lower_vertex R hi hi' hHG hl hc hfree hy
      ((H.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩)).elim

/-- Degeneracy bound paid by the actual original support size, not by a new
whole-graph budget each time. -/
theorem layer_edges_le_support {G H : SimpleGraph V} (R : RootedLevels G)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 3) (hHG : H ≤ G) (hl : Layered H R.depth i)
    (hfree : (cycleGraph 8).Free G) : H.edgeFinset.card ≤ 7 * H.support.toFinset.card := by
  let r := H.support.toFinset.card
  let K := Peeling.peelSteps 8 r H
  have hKH : K ≤ H := Peeling.peelSteps_le H 8 r
  have hc : CoreDegree K 8 := by
    have hn : ¬ Peeling.Low K 8 := Peeling.peelSteps_not_low H 8 r le_rfl
    intro v
    by_contra! h
    exact hn ⟨v, Nat.pos_of_ne_zero h.1, h.2⟩
  have hbot : K = ⊥ := layer_core_eq_bot R hi hi' (hKH.trans hHG)
    (fun _ _ h => hl (hKH h)) hc hfree
  have hpaid := Peeling.peelSteps_loss H 8 r
  change H.edgeFinset.card ≤ K.edgeFinset.card + (8 - 1) * r at hpaid
  simp only [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hpaid ⊢
  rw [hbot] at hpaid
  simpa [r] using hpaid

end
end UnbalancedCycle
