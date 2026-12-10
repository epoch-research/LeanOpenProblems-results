import Submission.RainbowForest

/-! Explicit cyclic maps as cycle subgraphs. -/

namespace LongRainbow

open SimpleGraph

variable {V C : Type*} {G : SimpleGraph V} {c : Sym2 V → C} {n : ℕ}

lemma cycleGraph_adj_rotate (hn : 2 ≤ n) {i j : Fin n} :
    (cycleGraph n).Adj i j ↔ i = finRotate n j ∨ j = finRotate n i := by
  match n with
  | 0 | 1 => omega
  | k + 2 =>
    rw [cycleGraph_adj, finRotate_apply, finRotate_apply]
    simp only [sub_eq_iff_eq_add, add_comm]

lemma cycleGraph_edgeSet_eq_range (hn : 2 ≤ n) :
    (cycleGraph n).edgeSet = Set.range (fun i : Fin n => s(i, finRotate n i)) := by
  ext z
  induction z using Sym2.ind with
  | _ i j =>
    constructor
    · intro hij
      rcases (cycleGraph_adj_rotate hn).mp hij with hi | hj
      · change i = finRotate n j at hi
        exact ⟨j, by dsimp; rw [hi, Sym2.eq_swap]⟩
      · change j = finRotate n i at hj
        exact ⟨i, by dsimp; rw [hj]⟩
    · rintro ⟨a, ha⟩
      dsimp at ha
      have hmem : s(a, finRotate n a) ∈ (cycleGraph n).edgeSet :=
        (cycleGraph_adj_rotate hn).mpr (Or.inr rfl)
      rwa [ha] at hmem

/-- The homomorphism induced by a cyclic vertex map. -/
def cyclicHom (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) : cycleGraph n →g G where
  toFun := q
  map_rel' := by
    intro i j hij
    rcases (cycleGraph_adj_rotate (by omega)).mp hij with h | h
    · rw [h]
      exact (ha j).symm
    · rw [h]
      exact ha i

/-- The image subgraph of the cyclic map. -/
def cyclicSubgraph (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) : G.Subgraph :=
  (⊤ : (cycleGraph n).Subgraph).map (cyclicHom hn q ha)

@[simp]
lemma cyclicSubgraph_edgeSet (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (cyclicSubgraph hn q ha).edgeSet =
      Set.range (fun i => s(q i, q (finRotate n i))) := by
  rw [cyclicSubgraph, Subgraph.edgeSet_map, Subgraph.edgeSet_top,
    cycleGraph_edgeSet_eq_range (by omega), ← Set.range_comp]
  rfl

@[simp]
lemma cyclicSubgraph_verts (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (cyclicSubgraph hn q ha).verts = Set.range q := by
  simp [cyclicSubgraph, cyclicHom]

/-- An injective cyclic map identifies its image with the ordinary cycle graph. -/
noncomputable def cyclicIso (hn : 3 ≤ n) (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    cycleGraph n ≃g (cyclicSubgraph hn q ha).coe where
  toEquiv := Equiv.ofBijective (fun i => ⟨q i, by simp⟩) (by
    constructor
    · intro i j h
      exact hq (congrArg Subtype.val h)
    · intro v
      have hv : v.val ∈ Set.range q := by simpa using v.property
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, Subtype.ext hi⟩)
  map_rel_iff' := by
    intro i j
    change (∃ a b, (cycleGraph n).Adj a b ∧ q a = q i ∧ q b = q j) ↔ _
    constructor
    · rintro ⟨a, b, hab, hai, hbj⟩
      simpa only [hq hai, hq hbj] using hab
    · intro hij
      exact ⟨i, j, hij, rfl, rfl⟩

open scoped Classical in
lemma cyclicSubgraph_connected_regular [Fintype V] (hn : 3 ≤ n)
    (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (cyclicSubgraph hn q ha).coe.Connected ∧
      (cyclicSubgraph hn q ha).coe.IsRegularOfDegree 2 := by
  classical
  let e := cyclicIso hn q hq ha
  have hc : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 3 + m = (m + 2) + 1 by omega]
    exact cycleGraph_connected
  have hr : (cycleGraph n).IsRegularOfDegree 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 3 m]
    intro i
    exact cycleGraph_degree_three_le
  refine ⟨e.connected_iff.mp hc, ?_⟩
  intro v
  obtain ⟨i, rfl⟩ := e.surjective v
  rw [e.degree_eq]
  exact hr i

open scoped Classical in
/-- A rainbow cyclic map gives a genuine connected 2-regular subgraph with
exactly its stated number of edges, and its ambient edges have distinct colors. -/
theorem RainbowCycle.exists_subgraph [Fintype V] (h : RainbowCycle G c n) :
    ∃ H : G.Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.coe.edgeFinset.card = n ∧ H.edgeSet.ncard = n ∧ Set.InjOn c H.edgeSet := by
  classical
  obtain ⟨hn, q, hq, ha, hc⟩ := h
  let H := cyclicSubgraph hn q ha
  have he : Function.Injective (fun i => s(q i, q (finRotate n i))) := by
    intro i j hij
    exact hc (congrArg c hij)
  have hcard : H.edgeSet.ncard = n := by
    rw [cyclicSubgraph_edgeSet, Set.ncard_range_of_injective he]
    simp
  have hcoe : H.coe.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
      ← H.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  refine ⟨H, cyclicSubgraph_connected_regular hn q hq ha, hcoe.trans hcard, hcard, ?_⟩
  intro e he f hf hef
  rw [cyclicSubgraph_edgeSet] at he hf
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := hf
  exact congrArg (fun i => s(q i, q (finRotate n i))) (hc hef)

/-- The explicit cyclic-map convention also yields Mathlib's walk convention. -/
theorem RainbowCycle.exists_isCycle (h : RainbowCycle G c n) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = n := by
  obtain ⟨hn, q, hq, ha, _⟩ := h
  apply (cycleGraph_isContained_iff (by omega)).mp
  exact ⟨⟨cyclicHom hn q ha, hq⟩⟩

end LongRainbow
