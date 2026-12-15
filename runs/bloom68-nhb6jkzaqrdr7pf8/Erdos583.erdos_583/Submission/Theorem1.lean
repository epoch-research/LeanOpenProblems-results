import Submission.ArmBijection

/-!
# Theorem 1: Unconditional Path Decomposition of Graphs with at most 1 Even-Degree Vertex

Every graph `G` (connected or disconnected) with at most one vertex of positive even degree can be
decomposed into at most `oddDegCount G / 2` paths (and hence at most `Fintype.card V / 2` paths).
-/

open SimpleGraph

namespace Erdos583

universe u

variable {V : Type u}

lemma neighborFinset_deleteEdges_singleton_left [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    (G.deleteEdges {s(a, b)}).neighborFinset a = (G.neighborFinset a).erase b := by
  ext x
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    Finset.mem_erase]
  have h : G.Adj a x → a ≠ x := G.ne_of_adj
  tauto

lemma degree_deleteEdges_singleton_left [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    (G.deleteEdges {s(a, b)}).degree a = G.degree a - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteEdges_singleton_left]
  exact Finset.card_erase_of_mem ((mem_neighborFinset G a b).mpr hab)

lemma neighborFinset_deleteEdges_singleton_right [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    (G.deleteEdges {s(a, b)}).neighborFinset b = (G.neighborFinset b).erase a := by
  ext x
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    Finset.mem_erase]
  have h : G.Adj b x → b ≠ x := G.ne_of_adj
  tauto

lemma degree_deleteEdges_singleton_right [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    (G.deleteEdges {s(a, b)}).degree b = G.degree b - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteEdges_singleton_right]
  exact Finset.card_erase_of_mem ((mem_neighborFinset G b a).mpr hab.symm)

lemma neighborFinset_deleteEdges_singleton_other [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b x : V} (hxa : x ≠ a) (hxb : x ≠ b)
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    (G.deleteEdges {s(a, b)}).neighborFinset x = G.neighborFinset x := by
  ext y
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  tauto

lemma degree_deleteEdges_singleton_other [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b x : V} (hxa : x ≠ a) (hxb : x ≠ b)
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    (G.deleteEdges {s(a, b)}).degree x = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteEdges_singleton_other hxa hxb]

lemma card_edgeFinset_deleteEdges_singleton [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    (G.deleteEdges {s(a, b)}).edgeFinset.card = G.edgeFinset.card - 1 ∧
    1 ≤ G.edgeFinset.card := by
  have hmem : s(a, b) ∈ G.edgeFinset := by simpa [mem_edgeFinset] using hab
  have heq : (G.deleteEdges {s(a, b)}).edgeFinset = G.edgeFinset.erase s(a, b) := by
    ext e
    simp [mem_edgeFinset, edgeSet_deleteEdges, and_comm]
  rw [heq, Finset.card_erase_of_mem hmem]
  exact ⟨rfl, Finset.card_pos.mpr ⟨s(a, b), hmem⟩⟩

lemma neighborFinset_addLeafGraph_none [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u0 : V) [DecidableRel (addLeafGraph G u0).Adj] :
    (addLeafGraph G u0).neighborFinset none = {some u0} := by
  ext x
  simp [mem_neighborFinset]

lemma degree_addLeafGraph_none [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u0 : V) [DecidableRel (addLeafGraph G u0).Adj] :
    (addLeafGraph G u0).degree none = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_addLeafGraph_none, Finset.card_singleton]

lemma neighborFinset_addLeafGraph_some_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u0 : V)
    [DecidableRel (addLeafGraph G u0).Adj] :
    (addLeafGraph G u0).neighborFinset (some u0) =
      insert none ((G.neighborFinset u0).map ⟨some, Option.some_injective V⟩) := by
  ext z
  cases z with
  | none => simp [mem_neighborFinset]
  | some y => simp [mem_neighborFinset]

lemma degree_addLeafGraph_some_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u0 : V)
    [DecidableRel (addLeafGraph G u0).Adj] :
    (addLeafGraph G u0).degree (some u0) = G.degree u0 + 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_addLeafGraph_some_self,
    Finset.card_insert_of_notMem (by simp), Finset.card_map]

lemma neighborFinset_addLeafGraph_some_other [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u0 x : V} (hx : x ≠ u0)
    [DecidableRel (addLeafGraph G u0).Adj] :
    (addLeafGraph G u0).neighborFinset (some x) =
      (G.neighborFinset x).map ⟨some, Option.some_injective V⟩ := by
  ext z
  cases z with
  | none => simp [mem_neighborFinset, hx]
  | some y => simp [mem_neighborFinset]

lemma degree_addLeafGraph_some_other [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u0 x : V} (hx : x ≠ u0)
    [DecidableRel (addLeafGraph G u0).Adj] :
    (addLeafGraph G u0).degree (some x) = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_addLeafGraph_some_other G hx, Finset.card_map]

lemma sym2_map_some_ne_none_left (e0 : Sym2 V) (z : Option V) :
    Sym2.map some e0 ≠ s(none, z) := by
  induction e0 using Sym2.ind with
  | _ x y => simp

lemma sym2_map_some_ne_none_right (e0 : Sym2 V) (z : Option V) :
    Sym2.map some e0 ≠ s(z, none) := by
  induction e0 using Sym2.ind with
  | _ x y => simp

lemma card_edgeFinset_addLeafGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u0 : V)
    [DecidableRel (addLeafGraph G u0).Adj] :
    (addLeafGraph G u0).edgeFinset.card = G.edgeFinset.card + 1 := by
  let emb : Sym2 V ↪ Sym2 (Option V) :=
    ⟨Sym2.map some, Sym2.map.injective (Option.some_injective V)⟩
  have heq : (addLeafGraph G u0).edgeFinset =
      insert s(none, some u0) (G.edgeFinset.map emb) := by
    ext e
    rw [mem_edgeFinset, Finset.mem_insert, Finset.mem_map]
    induction e using Sym2.ind with
    | _ a b =>
      cases a <;> cases b
      · simp [emb, addLeafGraph, sym2_map_some_ne_none_left]
      · simp [emb, mem_edgeSet, addLeafGraph, addLeafAdj, sym2_map_some_ne_none_left]
      · simp [emb, mem_edgeSet, addLeafGraph, addLeafAdj, sym2_map_some_ne_none_right]
      · simp only [emb, mem_edgeSet, addLeafGraph_adj_some_some, Sym2.eq_iff, reduceCtorEq,
          false_and, and_false, or_false, false_or, Function.Embedding.coeFn_mk, mem_edgeFinset]
        constructor
        · intro hadj
          exact ⟨s(_, _), hadj, rfl⟩
        · rintro ⟨e0, he0, heq0⟩
          have h0 : e0 = s(_, _) :=
            Sym2.map.injective (Option.some_injective V) heq0
          subst h0
          exact he0
  have hnot : s(none, some u0) ∉ G.edgeFinset.map emb := by
    simp [emb, sym2_map_some_ne_none_left]
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map]

/-- The finset of vertices of odd degree in `G`. -/
def oddDegFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v ↦ Odd (G.degree v))

/-- The finset of vertices of positive even degree in `G`. -/
def posEvenDegFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v ↦ 0 < G.degree v ∧ Even (G.degree v))

lemma odd_or_zero_of_not_mem_posEven [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} (hx : x ∉ posEvenDegFinset G) :
    G.degree x = 0 ∨ Odd (G.degree x) := by
  simp only [posEvenDegFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx
  rcases Nat.eq_zero_or_pos (G.degree x) with h0 | hpos
  · exact Or.inl h0
  · exact Or.inr (Nat.not_even_iff_odd.mp (hx hpos))

lemma odd_of_adj_of_not_mem_posEven [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u x : V} (hadj : G.Adj u x) (hx : x ∉ posEvenDegFinset G) :
    Odd (G.degree x) := by
  rcases odd_or_zero_of_not_mem_posEven hx with h0 | hodd
  · exfalso
    have hpos : 0 < G.degree x := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G x u).mpr hadj.symm⟩
    omega
  · exact hodd

/-- Case 1.1 of Theorem 1: if `G` has `m` edges, `(posEvenDegFinset G).card ≤ 1`, and
`v ∈ posEvenDegFinset G`, then `G` reduces in 1 edge deletion to a graph with `< m` edges and at
most 1 positive-even-degree vertex, and absorbs the deleted edge via `absorb_edge_of_odd_neighbors`. -/
lemma exists_decomp_of_mem_posEven (m : ℕ)
    (ih : ∀ (m' : ℕ), m' < m → ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      H.edgeFinset.card = m' → (posEvenDegFinset H).card ≤ 1 →
      ∃ D : List (List W), IsPathListDecomp H D ∧ D.length ≤ (oddDegFinset H).card / 2)
    (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card = m) (hev : (posEvenDegFinset G).card ≤ 1)
    {v : W} (hv : v ∈ posEvenDegFinset G) :
    ∃ D : List (List W), IsPathListDecomp G D ∧ D.length ≤ (oddDegFinset G).card / 2 := by
  have hv_prop : 0 < G.degree v ∧ Even (G.degree v) := by
    simpa [posEvenDegFinset] using hv
  have hnot_posEven_of_ne : ∀ x : W, x ≠ v → x ∉ posEvenDegFinset G := by
    intro x hxv hx
    exact hxv (Finset.card_le_one.mp hev x hx v hv)
  have h_nonempty_nb : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    exact hv_prop.1
  obtain ⟨w, hw_nb⟩ := h_nonempty_nb
  have hvw : G.Adj v w := (mem_neighborFinset G v w).mp hw_nb
  have hwv : G.Adj w v := hvw.symm
  have hw_ne_v : w ≠ v := G.ne_of_adj hwv
  have hw_odd : Odd (G.degree w) :=
    odd_of_adj_of_not_mem_posEven hvw (hnot_posEven_of_ne w hw_ne_v)
  let G' := G.deleteEdges {s(w, v)}
  have hdeg_w : G'.degree w = G.degree w - 1 := degree_deleteEdges_singleton_left hwv
  have hdeg_v : G'.degree v = G.degree v - 1 := degree_deleteEdges_singleton_right hwv
  have hv_odd' : Odd (G'.degree v) := by
    rw [hdeg_v]
    rcases hv_prop.2 with ⟨k, hk⟩
    have hpos := hv_prop.1
    refine ⟨k - 1, ?_⟩
    omega
  have hw_even' : Even (G'.degree w) := by
    rw [hdeg_w]
    rcases hw_odd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hposEven_sub : posEvenDegFinset G' ⊆ {w} := by
    intro z hz
    rw [Finset.mem_singleton]
    by_contra hzw
    simp only [posEvenDegFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_cases hzv : z = v
    · subst hzv
      exact Nat.not_even_iff_odd.mpr hv_odd' hz.2
    · have hdeg_z : G'.degree z = G.degree z := degree_deleteEdges_singleton_other hzw hzv
      rw [hdeg_z] at hz
      have hz_in : z ∈ posEvenDegFinset G := by
        simp [posEvenDegFinset, hz.1, hz.2]
      exact hnot_posEven_of_ne z hzv hz_in
  have hev' : (posEvenDegFinset G').card ≤ 1 :=
    (Finset.card_le_card hposEven_sub).trans (by simp)
  have hodd_eq : oddDegFinset G' = insert v ((oddDegFinset G).erase w) := by
    ext z
    simp only [oddDegFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    by_cases hzv : z = v
    · subst hzv
      simp [hv_odd', Nat.not_odd_iff_even.mpr hv_prop.2]
    · by_cases hzw : z = w
      · subst hzw
        simp [hzv, Nat.not_odd_iff_even.mpr hw_even']
      · have hdeg_z : G'.degree z = G.degree z := degree_deleteEdges_singleton_other hzw hzv
        simp [hzv, hzw, hdeg_z]
  have hw_in_odd : w ∈ oddDegFinset G := by simp [oddDegFinset, hw_odd]
  have hv_not_odd_erase : v ∉ (oddDegFinset G).erase w := by
    simp [oddDegFinset, Nat.not_odd_iff_even.mpr hv_prop.2]
  have hodd_card : (oddDegFinset G').card = (oddDegFinset G).card := by
    rw [hodd_eq, Finset.card_insert_of_notMem hv_not_odd_erase,
      Finset.card_erase_of_mem hw_in_odd]
    have hpos : 1 ≤ (oddDegFinset G).card := Finset.card_pos.mpr ⟨w, hw_in_odd⟩
    omega
  obtain ⟨hcard_G', hm_pos⟩ := card_edgeFinset_deleteEdges_singleton hwv
  have hm'_lt : G'.edgeFinset.card < m := by
    change (G.deleteEdges {s(w, v)}).edgeFinset.card < m
    omega
  obtain ⟨D, hD, hlen⟩ := ih G'.edgeFinset.card hm'_lt W G' rfl hev'
  have hw_nb_odd : ∀ z, G'.Adj w z → Odd (G'.degree z) := by
    intro z hadj_wz
    have hzw : z ≠ w := G'.ne_of_adj hadj_wz.symm
    have hz_not : z ∉ posEvenDegFinset G' := fun hz ↦ hzw (Finset.mem_singleton.mp (hposEven_sub hz))
    exact odd_of_adj_of_not_mem_posEven hadj_wz hz_not
  obtain ⟨D', hD', hlen_eq⟩ := absorb_edge_of_odd_neighbors hD hwv hv_odd' hw_nb_odd
  refine ⟨D', hD', ?_⟩
  rw [hlen_eq, ← hodd_card]
  exact hlen

instance instDecidableRelAddLeafGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u0 : V) : DecidableRel (addLeafGraph G u0).Adj := by
  intro a b
  cases a <;> cases b <;> simp only [addLeafGraph, addLeafAdj] <;> infer_instance

/-- Case 1.2 of Theorem 1: if `G` has `m` edges and `posEvenDegFinset G = ∅`, then `G` decomposes
into at most `(oddDegFinset G).card / 2` paths. -/
lemma exists_decomp_of_posEven_empty (m : ℕ)
    (ih : ∀ (m' : ℕ), m' < m → ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      H.edgeFinset.card = m' → (posEvenDegFinset H).card ≤ 1 →
      ∃ D : List (List W), IsPathListDecomp H D ∧ D.length ≤ (oddDegFinset H).card / 2)
    (W : Type u) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card = m) (hev0 : posEvenDegFinset G = ∅) :
    ∃ D : List (List W), IsPathListDecomp G D ∧ D.length ≤ (oddDegFinset G).card / 2 := by
  have hnot_posEven : ∀ x : W, x ∉ posEvenDegFinset G := by simp [hev0]
  by_cases hall_le_one : ∀ x : W, G.degree x ≤ 1
  · by_cases hempty : G.edgeFinset = ∅
    · refine ⟨[], ⟨by simp, by simp, List.Pairwise.nil, ?_⟩, by simp⟩
      ext e
      simp only [decompEdges_nil, Finset.coe_empty, Set.mem_empty_iff_false, false_iff]
      intro he
      have he' : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
      rw [hempty] at he'
      exact Finset.notMem_empty e he'
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := by simpa [mem_edgeFinset] using he
        have hu_ne_v : u ≠ v := G.ne_of_adj huv
        have hpos_u : 0 < G.degree u := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr huv⟩
        have hpos_v : 0 < G.degree v := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr huv.symm⟩
        have hdeg_u : G.degree u = 1 := by linarith [hall_le_one u]
        have hdeg_v : G.degree v = 1 := by linarith [hall_le_one v]
        let G' := G.deleteEdges {s(u, v)}
        have hdeg_u' : G'.degree u = 0 := by
          change (G.deleteEdges {s(u, v)}).degree u = 0
          rw [degree_deleteEdges_singleton_left huv, hdeg_u]
        have hdeg_v' : G'.degree v = 0 := by
          change (G.deleteEdges {s(u, v)}).degree v = 0
          rw [degree_deleteEdges_singleton_right huv, hdeg_v]
        have hev'_empty : posEvenDegFinset G' = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          simp only [posEvenDegFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          by_cases hzu : z = u
          · subst hzu; omega
          · by_cases hzv : z = v
            · subst hzv; omega
            · have hdeg_z : G'.degree z = G.degree z := degree_deleteEdges_singleton_other hzu hzv
              rw [hdeg_z] at hz
              exact hnot_posEven z (by simp [posEvenDegFinset, hz.1, hz.2])
        have hev' : (posEvenDegFinset G').card ≤ 1 := by simp [hev'_empty]
        have hodd_eq : oddDegFinset G = insert u (insert v (oddDegFinset G')) := by
          ext z
          simp only [oddDegFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hzu : z = u
          · subst hzu; simp [hdeg_u]
          · by_cases hzv : z = v
            · subst hzv; simp [hdeg_v]
            · have hdeg_z : G'.degree z = G.degree z := degree_deleteEdges_singleton_other hzu hzv
              simp [hzu, hzv, hdeg_z]
        have hu_not_odd' : u ∉ insert v (oddDegFinset G') := by
          simp [oddDegFinset, hu_ne_v, hdeg_u']
        have hv_not_odd' : v ∉ oddDegFinset G' := by
          simp [oddDegFinset, hdeg_v']
        have hodd_card : (oddDegFinset G).card = (oddDegFinset G').card + 2 := by
          rw [hodd_eq, Finset.card_insert_of_notMem hu_not_odd',
            Finset.card_insert_of_notMem hv_not_odd']
        obtain ⟨hcard_G', hm_pos⟩ := card_edgeFinset_deleteEdges_singleton huv
        have hm'_lt : G'.edgeFinset.card < m := by
          change (G.deleteEdges {s(u, v)}).edgeFinset.card < m
          omega
        obtain ⟨D, hD, hlen⟩ := ih G'.edgeFinset.card hm'_lt W G' rfl hev'
        have he_not_G' : s(u, v) ∉ G'.edgeSet := by simp [G', edgeSet_deleteEdges]
        have hG_edges : G.edgeSet = insert s(u, v) G'.edgeSet := by
          ext e0
          simp only [G', edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
            Set.mem_insert_iff]
          have huv_mem : s(u, v) ∈ G.edgeSet := by simpa [mem_edgeSet] using huv
          by_cases h : e0 = s(u, v) <;> subst_vars <;> tauto
        have hD_cons := hD.cons_edge hu_ne_v he_not_G' hG_edges
        refine ⟨[u, v] :: D, hD_cons, ?_⟩
        simp only [List.length_cons, hodd_card]
        omega
  · push Not at hall_le_one
    obtain ⟨v, hv_deg2⟩ := hall_le_one
    have hv_odd : Odd (G.degree v) := by
      rcases odd_or_zero_of_not_mem_posEven (hnot_posEven v) with h0 | hodd
      · omega
      · exact hodd
    have h_nonempty_nb : (G.neighborFinset v).Nonempty := by
      rw [← Finset.card_pos, card_neighborFinset_eq_degree]
      omega
    obtain ⟨u0, hu0_nb⟩ := h_nonempty_nb
    have hvu0 : G.Adj v u0 := (mem_neighborFinset G v u0).mp hu0_nb
    have hv_ne_u0 : v ≠ u0 := G.ne_of_adj hvu0
    have hu0_odd : Odd (G.degree u0) :=
      odd_of_adj_of_not_mem_posEven hvu0 (hnot_posEven u0)
    let G1 := G.deleteEdges {s(v, u0)}
    let G2 := addLeafGraph G1 u0
    have hdeg1_v : G1.degree v = G.degree v - 1 := degree_deleteEdges_singleton_left hvu0
    have hdeg1_u0 : G1.degree u0 = G.degree u0 - 1 := degree_deleteEdges_singleton_right hvu0
    have hdeg2_none : G2.degree none = 1 := degree_addLeafGraph_none G1 u0
    have hdeg2_u0 : G2.degree (some u0) = G.degree u0 := by
      change (addLeafGraph G1 u0).degree (some u0) = G.degree u0
      rw [degree_addLeafGraph_some_self, hdeg1_u0]
      rcases hu0_odd with ⟨k, hk⟩
      omega
    have hdeg2_v : G2.degree (some v) = G.degree v - 1 := by
      change (addLeafGraph G1 u0).degree (some v) = G.degree v - 1
      rw [degree_addLeafGraph_some_other G1 hv_ne_u0, hdeg1_v]
    have hdeg2_other : ∀ z : W, z ≠ v → z ≠ u0 → G2.degree (some z) = G.degree z := by
      intro z hzv hzu0
      change (addLeafGraph G1 u0).degree (some z) = G.degree z
      rw [degree_addLeafGraph_some_other G1 hzu0, degree_deleteEdges_singleton_other hzv hzu0]
    have hv_even2 : 0 < G2.degree (some v) ∧ Even (G2.degree (some v)) := by
      rw [hdeg2_v]
      rcases hv_odd with ⟨k, hk⟩
      refine ⟨by omega, ⟨k, by omega⟩⟩
    have hv_mem_posEven2 : some v ∈ posEvenDegFinset G2 := by
      simp [posEvenDegFinset, hv_even2.1, hv_even2.2]
    have hposEven2_sub : posEvenDegFinset G2 ⊆ {some v} := by
      intro a ha
      rw [Finset.mem_singleton]
      simp only [posEvenDegFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases a with _ | z
      · rw [hdeg2_none] at ha
        exact absurd ha.2 (by decide)
      · by_cases hzv : z = v
        · exact congrArg some hzv
        · exfalso
          by_cases hzu0 : z = u0
          · subst hzu0
            rw [hdeg2_u0] at ha
            exact Nat.not_even_iff_odd.mpr hu0_odd ha.2
          · rw [hdeg2_other z hzv hzu0] at ha
            exact hnot_posEven z (by simp [posEvenDegFinset, ha.1, ha.2])
    have hev2 : (posEvenDegFinset G2).card ≤ 1 :=
      (Finset.card_le_card hposEven2_sub).trans (by simp)
    obtain ⟨hcard_G1, hm_pos⟩ := card_edgeFinset_deleteEdges_singleton hvu0
    have hm2 : G2.edgeFinset.card = m := by
      change (addLeafGraph G1 u0).edgeFinset.card = m
      rw [card_edgeFinset_addLeafGraph]
      change (G.deleteEdges {s(v, u0)}).edgeFinset.card + 1 = m
      omega
    let embW : W ↪ Option W := ⟨some, Option.some_injective W⟩
    have hodd2_eq :
        oddDegFinset G2 = insert none (((oddDegFinset G).erase v).map embW) := by
      ext a
      simp only [oddDegFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Finset.mem_erase, embW, Function.Embedding.coeFn_mk]
      rcases a with _ | z
      · simp [hdeg2_none]
      · simp only [reduceCtorEq, false_or]
        constructor
        · intro hz_odd
          refine ⟨z, ⟨?_, ?_⟩, rfl⟩
          · intro hzv
            subst hzv
            exact Nat.not_odd_iff_even.mpr hv_even2.2 hz_odd
          · by_cases hzu0 : z = u0
            · subst hzu0; exact hu0_odd
            · have hzv : z ≠ v := by
                intro hzv; subst hzv
                exact Nat.not_odd_iff_even.mpr hv_even2.2 hz_odd
              rwa [← hdeg2_other z hzv hzu0]
        · rintro ⟨z0, ⟨hz0v, hz0_odd⟩, heq⟩
          have hz : z0 = z := Option.some_injective W heq
          subst hz
          by_cases hzu0 : z0 = u0
          · subst hzu0; rwa [hdeg2_u0]
          · rwa [hdeg2_other z0 hz0v hzu0]
    have hv_in_odd : v ∈ oddDegFinset G := by simp [oddDegFinset, hv_odd]
    have hodd2_card : (oddDegFinset G2).card = (oddDegFinset G).card := by
      rw [hodd2_eq, Finset.card_insert_of_notMem (by simp [embW]), Finset.card_map,
        Finset.card_erase_of_mem hv_in_odd]
      have hpos : 1 ≤ (oddDegFinset G).card := Finset.card_pos.mpr ⟨v, hv_in_odd⟩
      omega
    obtain ⟨D2, hD2, hlen2⟩ :=
      exists_decomp_of_mem_posEven m ih (Option W) G2 hm2 hev2 hv_mem_posEven2
    obtain ⟨D1, D2', p0, hp0, hD1, hlen1, hp0_end⟩ := strip_addLeafGraph_decomp G1 u0 hD2
    have hu0_pos : 1 ≤ decompEndCount (D1 ++ p0 :: D2') u0 :=
      pos_decompEndCount_of_endpoint (by simp) hp0 hp0_end
    have hw_pos : ∀ w, G1.Adj v w → 1 ≤ decompEndCount (D1 ++ p0 :: D2') w := by
      intro w hadj_vw
      have hvw_G : G.Adj v w := (deleteEdges_adj.mp hadj_vw).1
      have hw_ne_v : w ≠ v := G.ne_of_adj hvw_G.symm
      have hw_ne_u0 : w ≠ u0 := by
        intro hwu0
        subst hwu0
        exact (deleteEdges_adj.mp hadj_vw).2 (Set.mem_singleton _)
      have hw_odd1 : Odd (G1.degree w) := by
        change Odd ((G.deleteEdges {s(v, u0)}).degree w)
        rw [degree_deleteEdges_singleton_other hw_ne_v hw_ne_u0]
        exact odd_of_adj_of_not_mem_posEven hvw_G (hnot_posEven w)
      exact pos_decompEndCount_of_odd_degree hD1 hw_odd1
    obtain ⟨D_final, hD_final, hlen_final⟩ :=
      absorb_edge_of_pos_endCount hD1 hvu0 hu0_pos hw_pos
    refine ⟨D_final, hD_final, ?_⟩
    rw [hlen_final, hlen1, ← hodd2_card]
    exact hlen2

/-- Theorem 1: Every graph `G` with at most one vertex of positive even degree has a path-list
decomposition of length at most `(oddDegFinset G).card / 2`. -/
theorem exists_decomp_of_card_posEven_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hev : (posEvenDegFinset G).card ≤ 1) :
    ∃ D : List (List V), IsPathListDecomp G D ∧ D.length ≤ (oddDegFinset G).card / 2 := by
  have hmain : ∀ (m : ℕ) (W : Type u) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      H.edgeFinset.card = m → (posEvenDegFinset H).card ≤ 1 →
      ∃ D : List (List W), IsPathListDecomp H D ∧ D.length ≤ (oddDegFinset H).card / 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W _ _ H _ hm hev_H
      by_cases hne : (posEvenDegFinset H).Nonempty
      · obtain ⟨v, hv⟩ := hne
        exact exists_decomp_of_mem_posEven m ih W H hm hev_H hv
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact exists_decomp_of_posEven_empty m ih W H hm hne
  exact hmain G.edgeFinset.card V G rfl hev

/-- Corollary: Every graph `G` with at most one vertex of positive even degree has a path-list
decomposition of length at most `Fintype.card V / 2`. -/
theorem exists_decomp_le_half_of_card_posEven_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hev : (posEvenDegFinset G).card ≤ 1) :
    ∃ D : List (List V), IsPathListDecomp G D ∧ D.length ≤ Fintype.card V / 2 := by
  obtain ⟨D, hD, hlen⟩ := exists_decomp_of_card_posEven_le_one G hev
  have hcard : (oddDegFinset G).card ≤ Fintype.card V := Finset.card_le_univ _
  exact ⟨D, hD, hlen.trans (Nat.div_le_div_right hcard)⟩

end Erdos583
