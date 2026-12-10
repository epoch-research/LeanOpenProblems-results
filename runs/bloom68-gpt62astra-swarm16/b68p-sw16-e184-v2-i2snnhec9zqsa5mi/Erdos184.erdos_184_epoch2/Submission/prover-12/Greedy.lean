import Submission.Parity

/-! # Greedy extraction of long simple cycles from finite graphs. -/
namespace EGGreedy
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- A finite graph without a cycle longer than `k` has a vertex of degree at most `k`. -/
lemma vertex_of_no_long_cycle [Nonempty V] (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (hG : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≤ k) :
    ∃ u, G.degree u ≤ k := by
  classical
  obtain ⟨a, b, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨a, ?_⟩
  have hsub : G.neighborFinset a ⊆ (Finset.range k).image p.getVert := by
    intro x hx
    have hadj := (G.mem_neighborFinset a x).mp hx
    have hmem : x ∈ p.support := by
      by_contra hn
      have := hmax x b (p.cons hadj.symm) (hp.cons hn)
      simp at this
    obtain ⟨i, hix, hip⟩ := p.mem_support_iff_exists_getVert.mp hmem
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, hix⟩
    by_contra! hki
    let q := p.take i
    let c := q.cons (show G.Adj (p.getVert i) a from hix ▸ hadj.symm)
    have hq : q.IsPath := hp.take i
    have hL : c.length = i+1 := by simp [c, q, Nat.min_eq_left hip]
    have hc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [c], by omega⟩
    have := hG _ c hc
    omega
  simpa using (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A `k`-degenerate size bound for graphs with no long cycle. -/
lemma edge_count_of_no_long_cycle (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k)
    (hG : ∀ v (p : G.Walk v v), p.IsCycle → p.length ≤ k) :
    G.edgeFinset.card ≤ k * Fintype.card V := by
  classical
  suffices ∀ n {W : Type u} [Fintype W] (H : SimpleGraph W), Fintype.card W = n →
      (∀ v (p : H.Walk v v), p.IsCycle → p.length ≤ k) → H.edgeFinset.card ≤ k * n from
    this _ G rfl hG
  intro n
  induction n using Nat.strong_induction_on with | h n ih =>
    intro W _ H hc hg
    cases isEmpty_or_nonempty W with
    | inl _ => simpa [← hc] using H.card_edgeFinset_le_card_choose_two
    | inr nonem =>
      obtain ⟨u, hu⟩ := vertex_of_no_long_cycle H hk hg
      let s : Set W := {u}ᶜ
      have hs : Fintype.card s + 1 = n := by
        have hn := Fintype.card_pos (α := W)
        dsimp only [s]; rw [Fintype.card_compl_set]; simp only [Fintype.card_unique]; omega
      have hdel : (H.induce s).edgeFinset.card ≤ k * Fintype.card s := by
        apply ih _ (by omega) (H.induce s) rfl
        intro x p hp
        let e : H.induce s ↪g H := SimpleGraph.Embedding.induce s
        simpa using hg (e x) (p.map e.toHom) (hp.map e.injective)
      have hcard : (H.induce s).edgeFinset.card = H.edgeFinset.card - H.degree u := by
        simpa [s] using (H.card_edgeFinset_induce_compl_singleton u).trans
          (H.card_edgeFinset_deleteIncidenceSet u)
      rw [← hs, Nat.mul_add_one]
      omega

open EGCyclePacking

/-- The graph on the original vertex type whose only edges are those of one good
subgraph (outside vertices isolated) has a one-piece partition. -/
lemma bounded_piece {G : SimpleGraph V} (K : G.Subgraph) (hgood : Good K) :
    Bounded K.spanningCoe 1 := by
  classical
  let K' : K.spanningCoe.Subgraph := {
    verts := K.verts, Adj := K.Adj, symm := K.symm,
    adj_sub := id, edge_vert := K.edge_vert }
  refine ⟨{K'}, ?_, ⟨by simp, ?_⟩, by simp⟩
  · simp only [Finset.mem_singleton, forall_eq]
    unfold Good at hgood ⊢
    convert! hgood using 1
  · simp; rfl

lemma card_spanning_edges_of_cycle {G : SimpleGraph V} {v} {p : G.Walk v v}
    (hp : p.IsCycle) : p.toSubgraph.spanningCoe.edgeFinset.card = p.length := by
  classical
  have h : p.toSubgraph.spanningCoe.edgeFinset = p.edges.toFinset := by
    ext e
    rw [mem_edgeFinset, Subgraph.edgeSet_spanningCoe, p.mem_edges_toSubgraph, List.mem_toFinset]
  rw [h, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]

/-- Peeling off cycles longer than a fixed threshold stops at density `k` and
uses at most `(number of edges) / k` pieces in addition to the residual bound. -/
lemma greedy_step (k b : ℕ) (hk : 2 ≤ k)
    (hsmall : ∀ H : SimpleGraph V, H.edgeFinset.card ≤ k * Fintype.card V → Bounded H b)
    (G : SimpleGraph V) : Bounded G (b + G.edgeFinset.card / k) := by
  classical
  by_cases hm : G.edgeFinset.card ≤ k * Fintype.card V
  · exact (hsmall _ hm).mono (Nat.le_add_right _ _)
  have hlong : ¬ (∀ v (p : G.Walk v v), p.IsCycle → p.length ≤ k) :=
    fun h ↦ hm (edge_count_of_no_long_cycle G hk h)
  push Not at hlong
  obtain ⟨v, p, hp, hL⟩ := hlong
  let K := p.toSubgraph.spanningCoe
  have hKle : K ≤ G := p.toSubgraph.spanningCoe_le
  have hK : Bounded K 1 := bounded_piece p.toSubgraph (cycle_good hp)
  let R := G \ K
  have hdiff : R.edgeFinset.card + p.length = G.edgeFinset.card := by
    dsimp [R]; rw [edgeFinset_sdiff, Finset.card_sdiff_of_subset (edgeFinset_mono hKle),
      ← card_spanning_edges_of_cycle hp]
    exact Nat.sub_add_cancel (Finset.card_le_card (edgeFinset_mono hKle))
  have hR : Bounded R (b + R.edgeFinset.card / k) := by
    convert! greedy_step k b hk hsmall R using 1
    congr 6; exact Subsingleton.elim _ _
  have hadd := hK.sup (H := R) disjoint_sdiff_self_right hR
  dsimp only [R] at hadd
  rw [sup_sdiff_self, sup_of_le_right hKle] at hadd
  apply hadd.mono
  have hsum : R.edgeFinset.card + k ≤ G.edgeFinset.card := by omega
  have hd := Nat.div_le_div_right (c := k) hsum
  rw [Nat.add_div_right _ (by omega)] at hd
  dsimp [R] at hd; omega
termination_by G.edgeFinset.card
decreasing_by
  have ht : R.edgeFinset.card < G.edgeFinset.card := by omega
  convert! ht using 4

theorem greedy_dyadic (t : ℕ) (G : SimpleGraph V)
    (hd : G.edgeFinset.card ≤ 2^(t+1) * Fintype.card V) :
    Bounded G (2 * Fintype.card V * (t+1)) := by
  induction t generalizing G with
  | zero =>
    have h : Bounded G G.edgeFinset.card := exists_edge_decomp G
    apply h.mono; simpa using hd
  | succ t ih =>
    have hk : 2 ≤ 2^(t+1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
    apply (greedy_step _ _ hk ih G).mono
    have he := Nat.div_le_div_right (c := 2^(t+1)) hd
    rw [pow_succ (n := t+1), Nat.mul_assoc, Nat.mul_div_right _ (by omega)] at he
    rw [Nat.mul_succ _ (t+1)]
    omega

/-- Every `n`-vertex graph has an exact cycle/edge partition with at most
`2*n*(1+log₂ n)` pieces. -/
theorem greedy_log_bound (G : SimpleGraph V) :
    Bounded G (2 * Fintype.card V * ((Fintype.card V).log2+1)) := by
  apply greedy_dyadic
  refine (G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow ..)).trans ?_
  rw [pow_two]
  exact Nat.mul_le_mul_right _ Nat.lt_log2_self.le

end EGGreedy
