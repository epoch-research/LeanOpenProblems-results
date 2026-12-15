import FormalConjecturesUtil

/-!
# Elementary Max-Cut and Mantel Bounds for Erdős Problem 23

This file proves:
1. Every finite graph `G` has a bipartite subgraph `H ≤ G` deleting at most `⌊|E(G)| / 2⌋` edges
   (`exists_bipartite_del_le_half`).
2. Mantel's theorem (`mantel_edgeFinset_le`): any triangle-free graph satisfies
   `4 * |E(G)| ≤ |V|^2`.
3. Every graph on `5 * n` vertices with `|E(G)| ≤ 2 * n^2 + 1` edges satisfies Erdős Problem 23
   (`erdos23_of_card_edgeFinset_le`), covering normalized edge density `ρ ≤ 0.16`.
-/

namespace Erdos23

open SimpleGraph Finset Fintype

section MaxCut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def edgeMonoPred (c : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (c u = c v), fun u v => by simp [eq_comm]⟩

private def monoEdgeFinset (c : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => edgeMonoPred c e = true)

private lemma two_mul_card_filter_eq_of_edge {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    2 * ((univ : Finset (V → Bool)).filter (fun c => edgeMonoPred c e = true)).card =
      Fintype.card (V → Bool) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
    let flip : (V → Bool) → (V → Bool) := fun c => Function.update c u (!c u)
    have hflip_invol : Function.Involutive flip := by
      intro c
      ext w
      by_cases hw : w = u
      · subst hw; simp [flip]
      · simp [flip, hw]
    let S := (univ : Finset (V → Bool)).filter (fun c => edgeMonoPred c s(u, v) = true)
    let T := (univ : Finset (V → Bool)).filter (fun c => edgeMonoPred c s(u, v) = false)
    have hmap : S.card = T.card := by
      refine Finset.card_bij (fun c _ => flip c) ?_ ?_ ?_
      · intro c hc
        simp only [S, T, mem_filter, mem_univ, true_and, edgeMonoPred, Sym2.lift_mk,
          decide_eq_true_eq, decide_eq_false_iff_not] at hc ⊢
        simp [flip, huv.symm, hc]
      · intro c₁ _ c₂ _ h
        simpa [hflip_invol c₁, hflip_invol c₂] using congrArg flip h
      · intro c hc
        refine ⟨flip c, ?_, hflip_invol c⟩
        simp only [S, T, mem_filter, mem_univ, true_and, edgeMonoPred, Sym2.lift_mk,
          decide_eq_true_eq, decide_eq_false_iff_not] at hc ⊢
        simp only [flip, Function.update_self, Function.update_of_ne huv.symm]
        cases hcu : c u <;> cases hcv : c v <;> simp_all
    have hpart : S.card + T.card = (univ : Finset (V → Bool)).card := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (V → Bool))) (p := fun c => edgeMonoPred c s(u, v) = true)
      have hT : (univ : Finset (V → Bool)).filter (fun c => ¬ edgeMonoPred c s(u, v) = true) = T := by
        ext c; simp [T, Bool.not_eq_true]
      rw [hT] at hp
      exact hp
    have hcard : (univ : Finset (V → Bool)).card = Fintype.card (V → Bool) := Finset.card_univ
    dsimp only [S] at hmap hpart
    omega

theorem exists_bipartite_del_le_half :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      2 * (G.edgeFinset \ (letI := Classical.decRel H.Adj; H.edgeFinset)).card ≤
        G.edgeFinset.card := by
  classical
  have hsum :
      2 * ∑ c : V → Bool, (monoEdgeFinset G c).card =
        ∑ _c : V → Bool, G.edgeFinset.card := by
    calc
      2 * ∑ c : V → Bool, (monoEdgeFinset G c).card
          = 2 * ∑ c : V → Bool, ∑ e ∈ G.edgeFinset, if edgeMonoPred c e = true then 1 else 0 := by
              congr 1; refine Finset.sum_congr rfl fun c _ => ?_
              rw [monoEdgeFinset, Finset.card_filter]
      _ = ∑ e ∈ G.edgeFinset,
            2 * ((univ : Finset (V → Bool)).filter (fun c => edgeMonoPred c e = true)).card := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.card_filter]
      _ = ∑ _e ∈ G.edgeFinset, Fintype.card (V → Bool) := by
              refine Finset.sum_congr rfl fun e he => two_mul_card_filter_eq_of_edge G he
      _ = G.edgeFinset.card * Fintype.card (V → Bool) := by simp
      _ = ∑ _c : V → Bool, G.edgeFinset.card := by
              simp [Finset.sum_const, mul_comm]
  have hne : (univ : Finset (V → Bool)).Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
  have hsum' : ∑ c : V → Bool, 2 * (monoEdgeFinset G c).card ≤ ∑ _c : V → Bool, G.edgeFinset.card := by
    rw [← Finset.mul_sum]
    exact hsum.le
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le hne hsum'
  let s : Set V := {v | c v = true}
  let H : SimpleGraph V := G.between s sᶜ
  refine ⟨H, G.between_le, SimpleGraph.between_isBipartite disjoint_compl_right, ?_⟩
  have hsub : G.edgeFinset \ H.edgeFinset ⊆ monoEdgeFinset G c := by
    intro e he
    rw [Finset.mem_sdiff] at he
    obtain ⟨heG, heH⟩ := he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
      rw [H.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heH
      rw [monoEdgeFinset, Finset.mem_filter]
      refine ⟨G.mem_edgeFinset.mpr (by simpa using heG), ?_⟩
      simp only [edgeMonoPred, Sym2.lift_mk, decide_eq_true_eq]
      by_contra hne_c
      apply heH
      rw [SimpleGraph.between_adj]
      refine ⟨heG, ?_⟩
      cases hcu : c u <;> cases hcv : c v <;> simp_all [s]
  have hcard_le : (G.edgeFinset \ (letI := Classical.decRel H.Adj; H.edgeFinset)).card ≤
      (monoEdgeFinset G c).card := by
    convert Finset.card_le_card hsub
  omega

end MaxCut

section Mantel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem disjoint_neighborFinset_of_adj (hcf : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [mem_neighborFinset] at hwu hwv
  exact hcf {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hwu, hwv⟩)

theorem degree_add_degree_le_card (hcf : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ Fintype.card V := by
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint (disjoint_neighborFinset_of_adj G hcf huv)]
  exact Finset.card_le_univ _

theorem mantel_edgeFinset_le (hcf : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
  have h1 : ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) ≤
      ∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
    exact degree_add_degree_le_card G hcf ((mem_neighborFinset G u v).mp hv)
  have hlhs_split :
      (∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)) =
        (∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u) +
        (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v) := by
    simp only [Finset.sum_add_distrib]
  have hleft : (∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u) = ∑ u : V, (G.degree u) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Finset.sum_const, G.card_neighborFinset_eq_degree, sq]
  have hright : (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v) = ∑ v : V, (G.degree v) ^ 2 := by
    have hswap :
        (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v) =
          ∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext v; simp [mem_neighborFinset]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hrow : (∑ u : V, if G.Adj u v then G.degree v else 0) =
        ∑ _u ∈ G.neighborFinset v, G.degree v := by
      rw [← Finset.sum_filter]
      congr 1; ext u; simp [mem_neighborFinset, G.adj_comm]
    rw [hrow]
    simp [Finset.sum_const, G.card_neighborFinset_eq_degree, sq]
  have hrhs : (∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V) =
      2 * G.edgeFinset.card * Fintype.card V := by
    simp only [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul,
      ← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]
  have hsum_sq : ∑ u : V, (G.degree u) ^ 2 ≤ G.edgeFinset.card * Fintype.card V := by
    linarith [h1, hlhs_split, hleft, hright, hrhs]
  have hcs : (∑ u : V, G.degree u) ^ 2 ≤ Fintype.card V * ∑ u : V, (G.degree u) ^ 2 := by
    simpa [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun u => G.degree u))
  rw [G.sum_degrees_eq_twice_card_edges] at hcs
  have hmul : 4 * G.edgeFinset.card * G.edgeFinset.card ≤
      (Fintype.card V) ^ 2 * G.edgeFinset.card := by
    calc
      4 * G.edgeFinset.card * G.edgeFinset.card = (2 * G.edgeFinset.card) ^ 2 := by ring
      _ ≤ Fintype.card V * ∑ u : V, (G.degree u) ^ 2 := hcs
      _ ≤ Fintype.card V * (G.edgeFinset.card * Fintype.card V) := Nat.mul_le_mul_left _ hsum_sq
      _ = (Fintype.card V) ^ 2 * G.edgeFinset.card := by ring
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with h0 | hpos
  · simp [h0]
  · exact Nat.le_of_mul_le_mul_right hmul hpos

end Mantel

theorem erdos23_of_card_edgeFinset_le {n : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) (he : (letI := Classical.decEq V; letI := Classical.decRel G.Adj;
      G.edgeFinset.card) ≤ 2 * n ^ 2 + 1) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (letI := Classical.decEq V; letI := Classical.decRel G.Adj; letI := Classical.decRel H.Adj;
        (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2) := by
  classical
  obtain ⟨H, hle, hbip, hdel⟩ := exists_bipartite_del_le_half G
  refine ⟨H, hle, hbip, ?_⟩
  convert (by omega : (G.edgeFinset \ H.edgeFinset).card ≤ n ^ 2)

end Erdos23
