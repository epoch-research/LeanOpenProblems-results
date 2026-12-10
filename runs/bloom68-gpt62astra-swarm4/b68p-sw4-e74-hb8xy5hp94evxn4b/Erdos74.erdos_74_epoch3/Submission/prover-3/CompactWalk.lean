import FormalConjecturesUtil

/-! # Bounded transversal witnesses for short odd closed walks -/

open SimpleGraph Filter

namespace Erdos74

/-- Maximum number of leaves and internal nodes in the bounded search for a
transversal of size `k` for a family of sets of size at most `d`. -/
private def searchSize (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + d * searchSize d k

/-- If every candidate transversal of size at most `k` misses a member of the
family, at most `searchSize d k` members already witness this. At the root
choose a member `b`; any transversal must contain one of its elements `e`.
After guessing `e`, search with the remaining budget on the sets avoiding it. -/
private theorem small_witness {X I : Type*} (W : I → Finset X) (d : ℕ)
    (hW : ∀ i, (W i).card ≤ d) (k : ℕ) (A : Set I)
    (h : ∀ T : Finset X, T.card ≤ k → ∃ i ∈ A, Disjoint (W i) T) :
    ∃ B : Finset I, ↑B ⊆ A ∧ B.card ≤ searchSize d k ∧
      ∀ T : Finset X, T.card ≤ k → ∃ i ∈ B, Disjoint (W i) T := by
  classical
  induction k generalizing A with
  | zero =>
    obtain ⟨b, hb, -⟩ := h ∅ (by simp)
    refine ⟨{b}, by simpa, by simp [searchSize], ?_⟩
    intro T hT
    have h0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    subst T
    exact ⟨b, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb, -⟩ := h ∅ (by simp)
    have branch (e : X) :=
      ih ({i | i ∈ A ∧ e ∉ W i} : Set I) (by
        intro T hT
        have hh : (insert e T).card ≤ k + 1 :=
          (Finset.card_insert_le e T).trans (by omega)
        obtain ⟨i, hiA, hdi⟩ := h (insert e T) hh
        refine ⟨i, ⟨hiA, fun he => Finset.disjoint_left.mp hdi he (by simp)⟩, ?_⟩
        exact hdi.mono_right (Finset.subset_insert e T))
    choose B hBsub hBcard hB using branch
    refine ⟨insert b ((W b).biUnion B), ?_, ?_, ?_⟩
    · intro x hx
      obtain rfl | hx := Finset.mem_insert.mp hx
      · exact hb
      · obtain ⟨e, _, hx⟩ := Finset.mem_biUnion.mp hx
        exact (hBsub e hx).1
    · have hu := Finset.card_biUnion_le_card_mul (W b) B _ (fun e _ => hBcard e)
      have hh : (W b).card * searchSize d k ≤ d * searchSize d k :=
        Nat.mul_le_mul_right _ (hW b)
      have hi := Finset.card_insert_le b ((W b).biUnion B)
      exact (show _ ≤ 1 + d * searchSize d k by omega)
    · intro T hT
      by_cases hbT : Disjoint (W b) T
      · exact ⟨b, Finset.mem_insert_self .., hbT⟩
      · obtain ⟨e, heb, heT⟩ := Finset.not_disjoint_iff.mp hbT
        obtain ⟨i, hi, hd⟩ := hB e (T.erase e) (by rw [Finset.card_erase_of_mem heT]; omega)
        refine ⟨i, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, heb, hi⟩), ?_⟩
        apply Finset.disjoint_left.mpr
        intro a ha hTa
        exact Finset.disjoint_left.mp hd ha (Finset.mem_erase.mpr
          ⟨fun h₁ => (hBsub e hi).2 (h₁ ▸ ha), hTa⟩)


/-- Bipartizations of small vertex subsets witness a single edge deletion set
that kills all short odd closed walks, uniformly on the whole graph. -/
private theorem barrier_of_local {V : Type*} (G : SimpleGraph V) (k d : ℕ)
    (hlocal : ∀ s : Finset V, s.card ≤ searchSize d k * (d + 1) →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧
        ((G.deleteEdges (↑E : Set _)).induce (↑s : Set _)).IsBipartite) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ∀ v (p : (G.deleteEdges (↑E : Set _)).Walk v v), p.length ≤ d → Even p.length := by
  classical
  let I := {q : Σ v : V, G.Walk v v // q.2.length ≤ d ∧ ¬ Even q.2.length}
  let W (q : I) := q.val.2.edges.toFinset
  have hW (q : I) : (W q).card ≤ d :=
    q.val.2.edges.toFinset_card_le.trans (q.val.2.length_edges ▸ q.prop.1)
  by_contra hn
  have miss : ∀ T : Finset (Sym2 V), T.card ≤ k →
      ∃ q ∈ (Set.univ : Set I), Disjoint (W q) T := by
    intro T hT
    have bad : ¬ ∀ v (p : (G.deleteEdges (↑T : Set _)).Walk v v), p.length ≤ d → Even p.length :=
      fun a => hn ⟨T, hT, a⟩
    push Not at bad
    obtain ⟨v, p, hpd, hpodd⟩ := bad
    let w := p.mapLe (G.deleteEdges_le T)
    have hlen : w.length = p.length := p.length_mapLe _
    let q : I := ⟨⟨v, w⟩, hlen ▸ hpd, by simpa only [hlen] using hpodd⟩
    refine ⟨q, Set.mem_univ _, Finset.disjoint_left.mpr ?_⟩
    intro e he
    have hep : e ∈ p.edges := by
      simpa only [q, W, List.mem_toFinset, w, Walk.edges_mapLe_eq_edges] using he
    have hg := p.edges_subset_edgeSet hep
    simpa only [edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe] using
      (show e ∉ (↑T : Set _) from (edgeSet_deleteEdges (G := G) (↑T : Set _) ▸ hg).2)
  obtain ⟨B, _, hB, hmiss⟩ := small_witness W d hW k Set.univ miss
  let verts (q : I) := q.val.2.support.toFinset
  let S := B.biUnion verts
  have hverts (q : I) : (verts q).card ≤ d + 1 :=
    q.val.2.support.toFinset_card_le.trans
      (by rw [Walk.length_support]; exact Nat.succ_le_succ q.prop.1)
  have hS : S.card ≤ searchSize d k * (d + 1) :=
    (Finset.card_biUnion_le_card_mul B verts (d + 1) (fun q _ => hverts q)).trans
      (Nat.mul_le_mul_right _ hB)
  obtain ⟨T, hTk, hbip⟩ := hlocal S hS
  obtain ⟨q, hq, hm⟩ := hmiss T hTk
  let p := q.val.2
  have havoid (e) (he : e ∈ p.edges) : e ∉ (↑T : Set _) :=
    Finset.disjoint_left.mp hm (List.mem_toFinset.mpr he)
  let w := p.toDeleteEdges (↑T : Set _) havoid
  have hsup (x) (hx : x ∈ w.support) : x ∈ (↑S : Set _) :=
    Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr (by
      simpa only [w, Walk.toDeleteEdges, Walk.support_transfer] using hx)⟩
  let w' := w.induce (↑S : Set _) hsup
  have hlen : w'.length = p.length := by
    let inc := (Embedding.induce (G := G.deleteEdges (↑T : Set _)) (↑S : Set _)).toHom
    have eqw : w'.map inc = w := w.map_induce hsup
    rw [← Walk.length_map inc w', eqw]
    exact Walk.length_transfer _ _
  exact q.prop.2 (hlen ▸ two_colorable_iff_forall_loop_even.mp hbip _ w')

/-- The local deletion allowance may grow so slowly that at every prescribed
length scale `r i` the whole graph admits a barrier of at most `i` edges. -/
theorem short_barriers.{u} (r : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ {V : Type u} (G : SimpleGraph V),
      (∀ s : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f s.card ∧
        ((G.deleteEdges (↑E : Set _)).induce (↑s : Set _)).IsBipartite) →
      ∀ i, ∃ E : Finset (Sym2 V), E.card ≤ i ∧
        ∀ x (p : (G.deleteEdges (↑E : Set _)).Walk x x), p.length ≤ r i → Even p.length := by
  classical
  let b (i : ℕ) := i + searchSize (r i) i * (r i + 1)
  have hex (n : ℕ) : ∃ i, n ≤ b i := ⟨n, Nat.le_add_right ..⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro m
    refine ⟨(Finset.range m).sup b + 1, fun n hn => ?_⟩
    by_contra! hlt
    have hl : b (f n) ≤ (Finset.range m).sup b := Finset.le_sup (Finset.mem_range.mpr hlt)
    have hspec : n ≤ b (f n) := Nat.find_spec (hex n)
    omega
  · intro V G hlocal i
    apply barrier_of_local G i (r i)
    intro S hS
    obtain ⟨E, hE, hbip⟩ := hlocal S
    have hSi : S.card ≤ b i := by dsimp [b]; omega
    exact ⟨E, hE.trans (Nat.find_min' (hex S.card) hSi), hbip⟩

end Erdos74
