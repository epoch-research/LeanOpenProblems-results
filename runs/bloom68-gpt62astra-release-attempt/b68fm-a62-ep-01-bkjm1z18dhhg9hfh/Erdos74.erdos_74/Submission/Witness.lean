import Submission.ScaleDefs

/-!
# Bounded witnesses for short odd closed walks

If every deletion set of size at most `k` leaves a short odd closed walk, branch
on the edges of such a walk. The union of the walk supports in this tree is a
bounded vertex set on which no deletion set of size at most `k` permits a two-coloring.
-/

open SimpleGraph

namespace Erdos74.Aux

/-- A node contributes at most `L + 1` vertices, and has at most `L` children
when another edge can be selected. -/
def witnessBound (k L : ℕ) : ℕ :=
  match k with
  | 0 => L + 1
  | r + 1 => (L + 1) + L * witnessBound r L

variable {V : Type*}

/-- If the two colors differ at every step of a walk, the endpoint colors
agree exactly when the length is even. -/
private theorem even_iff_same_color {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (c : V → Fin 2) (hc : ∀ a b, s(a, b) ∈ p.edges → c a ≠ c b) :
    Even p.length ↔ c u = c v := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have huv := hc u v (List.Mem.head _)
    have ht : ∀ a b, s(a, b) ∈ p.edges → c a ≠ c b :=
      fun a b he => hc a b (List.Mem.tail _ he)
    rw [Walk.length_cons, Nat.even_add_one, ih ht]
    exact (by decide : ∀ a b d : Fin 2, a ≠ b → (b ≠ d ↔ a = d)) _ _ _ huv

/-- A short odd walk after deleting `A` supplies a vertex support `T` and a
set of branches `E`. Every local repair on `T` must hit one of these branches. -/
private theorem walk_node (G : SimpleGraph V) (L : ℕ) (A : Finset (Sym2 V))
    (bad : ¬ ShortEven (G.deleteEdges (↑A : Set _)) L) :
    ∃ (T : Finset V) (E : Finset (Sym2 V)),
      T.card ≤ L + 1 ∧ E.card ≤ L ∧ (∀ e ∈ E, e ∉ A) ∧
      ∀ (D : Finset (Sym2 V)) (c : V → Fin 2),
        GoodOn (G.deleteEdges (↑D : Set _)) (· ∈ T) c → ∃ e ∈ E, e ∈ D := by
  classical
  simp only [ShortEven, not_forall] at bad
  obtain ⟨x, p, hlen, hodd⟩ := bad
  refine ⟨p.support.toFinset, p.edges.toFinset, ?_, ?_, ?_, ?_⟩
  · exact p.support.toFinset_card_le.trans (by simpa using Nat.succ_le_succ hlen)
  · exact p.edges.toFinset_card_le.trans (by simpa using hlen)
  · intro e he
    have hm := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [edgeSet_deleteEdges] at hm
    exact hm.2
  · intro D c hc
    by_contra hmiss
    apply hodd
    refine (even_iff_same_color p c ?_).2 rfl
    intro a b hab
    apply hc (List.mem_toFinset.mpr (p.fst_mem_support_of_mem_edges hab))
      (List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges hab))
    exact deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp (p.adj_of_mem_edges hab)).1,
      fun he => hmiss ⟨_, List.mem_toFinset.mpr hab, he⟩⟩

private theorem goodOn_subset {G : SimpleGraph V} {S T : Finset V} {c : V → Fin 2}
    (hc : GoodOn G (· ∈ T) c) (hs : S ⊆ T) : GoodOn G (· ∈ S) c :=
  fun {_ _} hx hy => hc (hs hx) (hs hy)

/-- With `A` already chosen and `r` choices left, one bounded vertex set
rules out every local repair extending `A`. -/
private theorem bounded_witness (G : SimpleGraph V) (k L : ℕ)
    (bad : ∀ A : Finset (Sym2 V), A.card ≤ k → ¬ ShortEven (G.deleteEdges (↑A : Set _)) L)
    (r : ℕ) (A : Finset (Sym2 V)) (hbudget : A.card + r = k) :
    ∃ S : Finset V, S.card ≤ witnessBound r L ∧
      ∀ D : Finset (Sym2 V), A ⊆ D → D.card ≤ k →
        ∀ c : V → Fin 2, ¬ GoodOn (G.deleteEdges (↑D : Set _)) (· ∈ S) c := by
  classical
  induction r generalizing A with
  | zero =>
    obtain ⟨T, E, hT, _, havoid, hhit⟩ := walk_node G L A (bad A (by omega))
    refine ⟨T, hT, ?_⟩
    intro D hAD hD c hc
    have hEq : A = D := Finset.eq_of_subset_of_card_le hAD (by omega)
    obtain ⟨e, he, heD⟩ := hhit D c hc
    exact havoid e he (hEq ▸ heD)
  | succ r ih =>
    obtain ⟨T, E, hT, hE, havoid, hhit⟩ := walk_node G L A (bad A (by omega))
    choose child hsize hfail using fun i : E => ih (insert i.val A)
      (by rw [Finset.card_insert_of_notMem (havoid _ i.property)]; omega)
    let U := E.attach.biUnion child
    have hU : U.card ≤ L * witnessBound r L := calc
      U.card ≤ E.attach.card * witnessBound r L :=
        Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hsize i
      _ ≤ L * witnessBound r L := by
        rw [Finset.card_attach]
        exact Nat.mul_le_mul_right _ hE
    refine ⟨T ∪ U, (Finset.card_union_le _ _).trans (add_le_add hT hU), ?_⟩
    intro D hAD hD c hc
    obtain ⟨e, he, heD⟩ := hhit D c (goodOn_subset hc Finset.subset_union_left)
    let i : E := ⟨e, he⟩
    apply hfail i D (Finset.insert_subset heD hAD) hD c
    exact goodOn_subset hc <| (Finset.subset_biUnion_of_mem child (Finset.mem_attach E i)).trans
      Finset.subset_union_right

/-- A uniform local two-coloring budget on bounded vertex sets yields one
global edge deletion set that eliminates all short odd closed walks. -/
theorem shortEven_of_local {V : Type*} (G : SimpleGraph V) (k L : ℕ)
    (h : LocalBudget G (witnessBound k L) k) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ShortEven (G.deleteEdges (↑D : Set _)) L := by
  classical
  by_contra hn
  obtain ⟨S, hS, hfail⟩ := bounded_witness G k L (fun D hD hs => hn ⟨D, hD, hs⟩) k ∅ (by simp)
  obtain ⟨D, hD, c, hc⟩ := h S hS
  exact hfail D (Finset.empty_subset D) hD c hc

end Erdos74.Aux
