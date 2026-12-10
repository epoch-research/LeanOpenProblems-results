import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # A bipartite spanning subgraph with at least half the edges -/

open Finset

namespace SimpleGraph.Densify

variable {V : Type*}

private def cut (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

/-- Flip the color at `u`: exactly half of all Boolean assignments separate `u` and `v`. -/
private lemma twice_card_separating [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) :
    2 * ((univ : Finset (V → Bool)).filter (fun c => c u ≠ c v)).card =
      Fintype.card (V → Bool) := by
  classical
  let flip (c : V → Bool) : V → Bool := Function.update c u (!c u)
  have twice (c : V → Bool) : flip (flip c) = c := by
    ext w
    by_cases h : w = u <;> simp [flip, h, Function.update_of_ne]
  have hcards : (univ.filter (fun c : V → Bool => c u ≠ c v)).card =
      (univ.filter (fun c : V → Bool => ¬ c u ≠ c v)).card := by
    apply card_bij' (fun c _ => flip c) (fun c _ => flip c)
    · intro c hc
      simpa [flip, Function.update_of_ne huv.symm] using Bool.eq_not_of_ne (mem_filter.mp hc).2
    · intro c hc
      simpa [flip, Function.update_of_ne huv.symm] using (by simpa using hc : c u = c v)
    · exact fun c _ => twice c
    · exact fun c _ => twice c
  have h := card_filter_add_card_filter_not (s := (univ : Finset (V → Bool)))
    (fun c => c u ≠ c v)
  rwa [← hcards, ← two_mul, card_univ] at h

/-- No regularity or freeness assumptions: average over all vertex cuts. -/
theorem exists_bicolored_subgraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ F : SimpleGraph V, ∃ _ : DecidableRel F.Adj, F ≤ G ∧ Nonempty (F.Coloring Bool) ∧
      G.edgeFinset.card ≤ 2 * F.edgeFinset.card := by
  classical
  let arcs := (univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2
  let C := (univ : Finset (V → Bool))
  let r (p : V × V) (c : V → Bool) := c p.1 ≠ c p.2
  have below (c : V → Bool) : (arcs.bipartiteBelow r c).card = 2 * (cut G c).edgeFinset.card := by
    rw [(cut G c).two_mul_card_edgeFinset]
    congr 1
    ext p
    rcases p with ⟨x, y⟩
    simp only [mem_bipartiteBelow, arcs, mem_filter, mem_univ, true_and, r]
    rfl
  have above (p : V × V) (hp : p ∈ arcs) : 2 * (C.bipartiteAbove r p).card = C.card :=
    twice_card_separating _ _ ((mem_filter.mp hp).2 : G.Adj p.1 p.2).ne
  suffices ∃ c : V → Bool, G.edgeFinset.card ≤ 2 * (cut G c).edgeFinset.card by
    obtain ⟨c, hc⟩ := this
    exact ⟨cut G c, inferInstance, fun _ _ h => h.1, ⟨Coloring.mk c (fun h => h.2)⟩, hc⟩
  by_contra! h
  have heq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := arcs) (t := C) r
  have hlt : (∑ c ∈ C, (arcs.bipartiteBelow r c).card) < C.card * G.edgeFinset.card := by
    rw [← sum_const_nat (m := G.edgeFinset.card) (s := C) (f := fun _ => G.edgeFinset.card)
      (fun _ _ => rfl)]
    apply sum_lt_sum_of_nonempty (by exact univ_nonempty)
    exact fun c _ => (below c).trans_lt (h c)
  have htotal : 2 * (∑ p ∈ arcs, (C.bipartiteAbove r p).card) = arcs.card * C.card := by
    rw [mul_sum]; exact sum_const_nat above
  rw [← heq] at hlt
  rw [show arcs.card = 2 * G.edgeFinset.card from G.two_mul_card_edgeFinset.symm] at htotal
  nlinarith only [hlt, htotal]

end SimpleGraph.Densify
