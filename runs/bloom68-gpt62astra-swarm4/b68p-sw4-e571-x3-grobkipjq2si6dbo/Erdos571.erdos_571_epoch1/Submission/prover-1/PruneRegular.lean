import Mathlib

/-! # Bipartite subgraphs and minimum-degree cores of finite graphs -/

namespace Erdos571.Regular

open Finset SimpleGraph

variable {V : Type*}

/-- Flipping the color at `u` pairs the colorings that separate `u` and `v` with
those that do not. -/
private theorem twice_card_separating [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    2 * (univ.filter (fun c : V → Bool => c u ≠ c v)).card = Fintype.card (V → Bool) := by
  classical
  let flip : Equiv.Perm (V → Bool) :=
    Equiv.piCongrRight fun w => if w = u then Equiv.boolNot else Equiv.refl Bool
  have h : (univ.filter (fun c : V → Bool => c u ≠ c v)).card =
      (univ.filter (fun c : V → Bool => ¬ c u ≠ c v)).card := by
    apply Finset.card_equiv flip
    intro c
    simp [flip, Equiv.piCongrRight_apply, Pi.map_apply, huv.symm]
    cases c u <;> cases c v <;> decide
  simpa only [two_mul, ← h, card_univ] using
    (card_filter_add_card_filter_not (s := univ) (fun c : V → Bool => c u ≠ c v))

/-- Some spanning bipartite subgraph of `G` contains at least half its edges. -/
theorem exists_bipartite_sub (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ∃ (B : SimpleGraph V) (_ : DecidableRel B.Adj),
      B ≤ G ∧ B.IsBipartite ∧ G.edgeFinset.card ≤ 2 * B.edgeFinset.card := by
  classical
  let side (c : V → Bool) : Set V := {v | c v = true}
  let cut (c : V → Bool) := G.between (side c) (side c)ᶜ
  let R (c : V → Bool) (e : Sym2 V) := e ∈ (cut c).edgeFinset
  have hcut (c) : G.edgeFinset.bipartiteAbove R c = (cut c).edgeFinset := by
    ext e
    simp only [mem_bipartiteAbove, R, and_iff_right_iff_imp]
    exact fun he => edgeFinset_mono (show cut c ≤ G from between_le) he
  -- Each edge of `G` crosses exactly half the cuts.
  have hedge (e) (he : e ∈ G.edgeFinset) :
      2 * (univ.bipartiteBelow R e).card = Fintype.card (V → Bool) := by
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := by simpa using he
      have hsep : univ.bipartiteBelow R s(u, v) =
          univ.filter (fun c : V → Bool => c u ≠ c v) := by
        ext c
        simp only [mem_bipartiteBelow, R, cut, mem_edgeFinset, mem_edgeSet, between_adj, huv,
          side, Set.mem_compl_iff, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]
        cases c u <;> cases c v <;> decide
      rw [hsep]
      exact twice_card_separating huv.ne
  -- Double-count the pairs consisting of a coloring and a crossing edge.
  have hsum : (∑ _c : V → Bool, G.edgeFinset.card) =
      ∑ c : V → Bool, 2 * (cut c).edgeFinset.card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := G.edgeFinset) R
    simp_rw [hcut] at h
    rw [← mul_sum, h, mul_sum, sum_const_nat hedge, sum_const_nat (fun _ _ => rfl),
      card_univ, Nat.mul_comm]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hsum.le
  exact ⟨cut c, inferInstance, between_le, between_isBipartite disjoint_compl_right, hc⟩

/-- The degree of a vertex in an induced subgraph is bounded by its original degree. -/
theorem degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (s : Finset V) (v : s) : (G.induce (s : Set V)).degree v ≤ G.degree (v : V) :=
  (Copy.induce G (s : Set V)).degree_le v

/-- Erasing `v` from an induced vertex set deletes exactly its incident edges. -/
private theorem card_edges_erase_add_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : s) :
    (G.induce (↑(s.erase (v : V)) : Set V)).edgeFinset.card + (G.induce (s : Set V)).degree v =
      (G.induce (s : Set V)).edgeFinset.card := by
  let H : SimpleGraph s := G.induce (s : Set V)
  let I : H.induce ({v}ᶜ : Set s) ≃g G.induce (↑(s.erase (v : V)) : Set V) := {
    toFun x := ⟨x.1.1, mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
    invFun x := ⟨⟨x.1, (mem_erase.mp x.2).2⟩,
      fun h => (mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
    map_rel_iff' := Iff.rfl }
  rw [← I.card_edgeFinset_eq, H.card_edgeFinset_induce_compl_singleton v,
    H.card_edgeFinset_deleteIncidenceSet, Nat.sub_add_cancel (H.degree_le_card_edgeFinset v)]

/-- More than `d` edges per vertex guarantee a nonempty induced subgraph
in which every vertex has degree at least `d`. -/
theorem exists_core {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hd : d * Fintype.card V < G.edgeFinset.card) :
    ∃ s : Finset V, s.Nonempty ∧ ∀ v : s, d ≤ (G.induce (s : Set V)).degree v := by
  classical
  let edges (s : Finset V) := (G.induce (s : Set V)).edgeFinset.card
  -- The maximum excess is positive since the whole graph has positive excess.
  let excess (s : Finset V) := edges s - d * s.card
  obtain ⟨s, hmax⟩ := Finite.exists_max excess
  have huniv : edges univ = G.edgeFinset.card := by
    apply Iso.card_edgeFinset_eq (G := G.induce (↑(univ : Finset V) : Set V)) (G' := G)
    exact { toFun := Subtype.val, invFun := fun v => ⟨v, mem_univ _⟩, map_rel_iff' := Iff.rfl }
  have hpos : 0 < excess s := by
    refine lt_of_lt_of_le ?_ (hmax univ)
    apply Nat.sub_pos_of_lt
    simpa only [card_univ, huniv] using hd
  refine ⟨s, ?_, fun v => ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | h
    · simp [excess, edges] at hpos
      exact (hpos (Subsingleton.elim _ _)).elim
    · exact h
  · -- Erasing a vertex of degree below `d` would strictly increase the excess.
    have he : edges (s.erase (v : V)) + (G.induce (s : Set V)).degree v = edges s :=
      card_edges_erase_add_degree G s v
    have hm : d * (s.erase (v : V)).card + d = d * s.card := by
      simpa only [Nat.mul_add, Nat.mul_one] using congrArg (d * ·) (card_erase_add_one v.2)
    have hmle := hmax (s.erase (v : V))
    dsimp only [excess] at hmle hpos
    omega

end Erdos571.Regular
