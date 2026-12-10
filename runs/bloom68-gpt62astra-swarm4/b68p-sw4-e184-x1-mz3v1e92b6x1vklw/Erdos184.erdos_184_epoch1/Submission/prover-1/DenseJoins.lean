import Submission.DenseTypes
import Submission.DenseJoinStep

/-!
# Edge-disjoint within-cell joins

`exists_joins` routes every request, processing one cell at a time. For a
partial routing in that cell, the degree of the union of used edges is
controlled by the internal and terminal loads. Double counting incidences of
internal vertices bounds the number of vertices at the cap. This makes it
possible to apply the single-request lemma and continue the induction.
-/

open SimpleGraph Finset

namespace EGDense

variable {V ρ : Type*} {G : SimpleGraph V}

open Classical in
/-- Vertices appearing on a walk other than its two terminals. -/
noncomputable def joinInterior {x y : V} (p : G.Walk x y) : Finset V :=
  p.support.toFinset.filter fun v ↦ v ≠ x ∧ v ≠ y

@[simp] theorem mem_joinInterior {x y v : V} {p : G.Walk x y} :
    v ∈ joinInterior p ↔ v ∈ p.support ∧ v ≠ x ∧ v ≠ y := by classical simp [joinInterior]

/-- The union of edges already used in a batch `I` of requests. -/
def joinEdges {L R : ρ → V} (I : Finset ρ) (q : ∀ i, G.Walk (L i) (R i)) : Set (Sym2 V) :=
  ⋃ i ∈ I, (q i).edgeSet

open Classical in
/-- Internal load: a request is charged once for each of its internal vertices. -/
noncomputable def joinLoad {L R : ρ → V} (I : Finset ρ) (q : ∀ i, G.Walk (L i) (R i)) (v : V) : ℕ :=
  (I.filter fun i ↦ v ∈ joinInterior (q i)).card

namespace JoinAux

private theorem interior_card_le_length {x y : V} (p : G.Walk x y) :
    (joinInterior p).card ≤ p.length := by
  classical
  calc
    (joinInterior p).card ≤ p.support.tail.toFinset.card := by
      apply card_le_card
      intro v hv
      obtain ⟨hs, hx, _⟩ := mem_joinInterior.mp hv
      exact List.mem_toFinset.mpr (((p.mem_support_iff).mp hs).resolve_left hx)
    _ ≤ p.support.tail.length := List.toFinset_card_le _
    _ = _ := by simp [p.length_support]

variable [Fintype V]

/-- A single simple path consumes at most two neighbors of a given vertex. -/
private theorem path_degree_le_two {x y v : V} {p : G.Walk x y} (hp : p.IsPath)
    (hv : v ∈ p.support) : (joinNeighbors p.edgeSet v).card ≤ 2 := by
  classical
  by_cases hn : p.Nil
  · cases hn; simp [joinNeighbors]
  have eqset : (joinNeighbors p.edgeSet v : Set V) = p.toSubgraph.neighborSet v := by
    ext w
    exact mem_joinNeighbors.trans Walk.adj_toSubgraph_iff_mem_edges.symm
  rw [← Set.ncard_coe_finset, eqset]
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  rcases eq_or_ne k 0 with rfl | hk₀
  · simp [hp.neighborSet_toSubgraph_startpoint hn]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [hp.neighborSet_toSubgraph_endpoint hn]
  · exact (hp.ncard_neighborSet_toSubgraph_internal_eq_two hk₀ hlt).le

variable [Fintype ρ] {L R : ρ → V}

open Classical in
private theorem degree_le_load (I : Finset ρ) (q : ∀ i, G.Walk (L i) (R i))
    (hp : ∀ i ∈ I, (q i).IsPath) (v : V) :
    (joinNeighbors (joinEdges I q) v).card ≤
      (joinLoad I q v + (univ.filter fun i ↦ L i = v ∨ R i = v).card) * 2 := by
  classical
  let active := I.filter fun i ↦ v ∈ (q i).support
  let localNb := fun i ↦ joinNeighbors (q i).edgeSet v
  have sub : joinNeighbors (joinEdges I q) v ⊆ active.biUnion localNb := by
    intro w hw
    obtain ⟨i, hi, he⟩ := Set.mem_iUnion₂.mp (mem_joinNeighbors.mp hw)
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, (q i).fst_mem_support_of_mem_edges he⟩,
      mem_joinNeighbors.mpr he⟩
  have bound : (active.biUnion localNb).card ≤ active.card * 2 :=
    card_biUnion_le_card_mul _ _ _ fun i hi ↦
      path_degree_le_two (hp i (mem_filter.mp hi).1) (mem_filter.mp hi).2
  let interiors := I.filter fun i ↦ v ∈ joinInterior (q i)
  let ends := univ.filter fun i ↦ L i = v ∨ R i = v
  have covered : active ⊆ interiors ∪ ends := by
    intro i hi
    by_cases h : L i = v ∨ R i = v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i, h⟩)
    · obtain ⟨hL, hR⟩ := not_or.mp h
      obtain ⟨hi, hv⟩ := mem_filter.mp hi
      exact mem_union_left _ (mem_filter.mpr ⟨hi, mem_joinInterior.mpr ⟨hv, Ne.symm hL, Ne.symm hR⟩⟩)
  exact (card_le_card sub).trans (bound.trans
    (Nat.mul_le_mul_right 2 ((card_le_card covered).trans (card_union_le _ _))))

private theorem degree_budget {b : ℕ} (hb : 1000 ≤ b) : (b ^ 70 + b ^ 62) * 2 < b ^ 71 := by
  have hb' : 0 < b := by omega
  have h₁ := Nat.pow_le_pow_right hb' (by decide : 62 ≤ 70)
  have h₂ : 0 < b ^ 70 := pow_pos hb' _
  have h₃ : b ^ 70 * 5 ≤ b ^ 71 :=
    (Nat.mul_le_mul_left _ (show 5 ≤ b by omega)).trans_eq (pow_succ b 70).symm
  omega

end JoinAux

variable [Fintype V] [Fintype ρ] {b : ℕ} {L R : ρ → V}

open Classical in
/-- The maximum-degree estimate for a partial or completed family of joins. -/
theorem join_degree_lt (I : Finset ρ) (q : ∀ i, G.Walk (L i) (R i)) (hb : 1000 ≤ b)
    (hp : ∀ i ∈ I, (q i).IsPath) (hcap : ∀ v, joinLoad I q v ≤ b ^ 70)
    (hend : ∀ v, (univ.filter fun i ↦ L i = v ∨ R i = v).card ≤ b ^ 62) (v : V) :
    (joinNeighbors (joinEdges I q) v).card < b ^ 71 :=
  ((JoinAux.degree_le_load I q hp v).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add (hcap v) (hend v)))).trans_lt (JoinAux.degree_budget hb)

namespace JoinAux

private theorem volume_budget (b : ℕ) (hb : 1000 ≤ b) :
    8 * b ^ 100 * (b ^ 6 + 2) ≤ b ^ 40 * b ^ 70 := by
  have hb' : 2 ≤ b := by omega
  have h₂ : 2 ≤ b ^ 6 := (by decide : 2 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hb' 6)
  have h₁₆ : 16 ≤ b ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hb' 4)
  calc
    8 * b ^ 100 * (b ^ 6 + 2) ≤ 8 * b ^ 100 * (2 * b ^ 6) := Nat.mul_le_mul_left _ (by omega)
    _ = 16 * (b ^ 100 * b ^ 6) := by rw [show 16 = 8 * 2 by decide]; ac_rfl
    _ ≤ b ^ 4 * (b ^ 100 * b ^ 6) := Nat.mul_le_mul_right _ h₁₆
    _ = _ := by simp only [← pow_add]

open Classical in
omit [Fintype ρ] in
/-- Double count incidences of saturated vertices with the interiors of the
paths in `I`. The size bound on `I` will be applied within just one cell. -/
private theorem saturated_card (I : Finset ρ) (q : ∀ i, G.Walk (L i) (R i)) (hb : 1000 ≤ b)
    (hI : I.card ≤ 8 * b ^ 100) (hlen : ∀ i ∈ I, (q i).length ≤ b ^ 6 + 2) :
    (univ.filter fun v ↦ b ^ 70 ≤ joinLoad I q v).card ≤ b ^ 40 := by
  classical
  let Z := univ.filter fun v ↦ b ^ 70 ≤ joinLoad I q v
  change Z.card ≤ _
  have count : Z.card * b ^ 70 ≤ I.card * (b ^ 6 + 2) := by
    apply card_mul_le_card_mul (fun (v : V) i ↦ v ∈ joinInterior (q i))
    · exact fun v hv ↦ (mem_filter.mp hv).2
    · intro i hi
      refine (card_le_card ?_).trans ((interior_card_le_length (q i)).trans (hlen i hi))
      intro v hv
      exact ((mem_bipartiteBelow _).mp hv).2
  apply Nat.le_of_mul_le_mul_right
    (count.trans ((Nat.mul_le_mul_right _ hI).trans (volume_budget b hb)))
  exact pow_pos (by omega : 0 < b) _

open Classical in
omit [Fintype V] [Fintype ρ] in
private theorem load_insert {I : Finset ρ} {a : ρ} (ha : a ∉ I) (q : ∀ i, G.Walk (L i) (R i))
    (p : G.Walk (L a) (R a)) (v : V) :
    joinLoad (insert a I) (Function.update q a p) v =
      joinLoad I q v + if v ∈ joinInterior p then 1 else 0 := by
  classical
  have eqold : (I.filter fun j ↦ v ∈ joinInterior (Function.update q a p j)) =
      I.filter fun j ↦ v ∈ joinInterior (q j) := by
    apply filter_congr
    intro j hj
    rw [Function.update_of_ne (fun (h : j = a) ↦ ha (h ▸ hj))]
  simp only [joinLoad, filter_insert, Function.update_self, eqold]
  by_cases h : v ∈ joinInterior p
  · simp only [h, if_true, card_insert_of_notMem (fun hm ↦ ha (mem_filter.mp hm).1)]
  · simp [h]

variable {C : CellData G b} {F : FanData G b C} {T : Finset V}

/-- Inductive invariant. Walks outside `I` are ignored. -/
private structure Batch (s : Sample G b C F T) (I : Finset ρ) (q : ∀ i, G.Walk (L i) (R i)) : Prop where
  geom : ∀ i ∈ I, IsJoin s (q i)
  disj : (I : Set ρ).PairwiseDisjoint (fun i ↦ (q i).edgeSet)
  cap : ∀ v, joinLoad I q v ≤ b ^ 70

open Classical in
private theorem route_batch (s : Sample G b C F T) (L R : ρ → V) (hb : 1000 ≤ b)
    (same : ∀ i, C.lab (L i) = C.lab (R i))
    (hend : ∀ v, (univ.filter fun i ↦ L i = v ∨ R i = v).card ≤ b ^ 62)
    (I : Finset ρ) (hI : I.card ≤ 8 * b ^ 100) :
    ∃ q : ∀ i, G.Walk (L i) (R i), Batch s I q := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    -- These filler walks keep the family total. Only walks at processed
    -- indices count towards any clause of `Batch`.
    have hq (i : ρ) : Nonempty (G.Walk (L i) (R i)) := by
      obtain ⟨p, _⟩ := exists_one s (same i) hb ∅ ∅ (by simp) (by simp [joinNeighbors])
      exact ⟨p⟩
    exact ⟨fun i ↦ Classical.choice (hq i), ⟨by simp, by simp, by simp [joinLoad]⟩⟩
  | @insert a I ha ih =>
    have hI' := (card_le_card (subset_insert a I)).trans hI
    obtain ⟨q, hq⟩ := ih hI'
    let Z := univ.filter fun v ↦ b ^ 70 ≤ joinLoad I q v
    have hZ : Z.card ≤ b ^ 40 := saturated_card I q hb hI' (fun i hi ↦ (hq.geom i hi).short)
    obtain ⟨p, hp, hfree, fresh⟩ := exists_one s (same a) hb Z (joinEdges I q) hZ
      fun v ↦ (join_degree_lt I q hb (fun i hi ↦ (hq.geom i hi).path) hq.cap hend v).le
    let q' := Function.update q a p
    have hnew : q' a = p := Function.update_self ..
    have hold {j : ρ} (hj : j ∈ I) : q' j = q j := Function.update_of_ne (fun (e : j = a) ↦ ha (e ▸ hj)) ..
    have clean {j : ρ} (hj : j ∈ I) : Disjoint p.edgeSet (q j).edgeSet :=
      hfree.mono_right fun _ he ↦ Set.mem_iUnion₂.mpr ⟨j, hj, he⟩
    refine ⟨q', ⟨?_, ?_, ?_⟩⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rwa [hnew]
      · rw [hold hj]; exact hq.geom j hj
    · intro i hi j hj hne
      change Disjoint (q' i).edgeSet (q' j).edgeSet
      rcases mem_insert.mp hi with hia | hi'
      · subst i
        have hj' := (mem_insert.mp hj).resolve_left hne.symm
        rw [hnew, hold hj']; exact clean hj'
      rcases mem_insert.mp hj with hja | hj'
      · subst j; rw [hold hi', hnew]; exact (clean hi').symm
      · rw [hold hi', hold hj']; exact hq.disj hi' hj' hne
    · intro v
      rw [show joinLoad (insert a I) q' v = _ from load_insert ha q p v]
      by_cases hv : v ∈ joinInterior p
      · obtain ⟨hs, hx, hy⟩ := mem_joinInterior.mp hv
        have hout := fresh v hs hx hy
        have hlt : joinLoad I q v < b ^ 70 := lt_of_not_ge fun h ↦ hout (mem_filter.mpr ⟨mem_univ v, h⟩)
        simp only [hv, if_true]; omega
      · simpa [hv] using hq.cap v

end JoinAux

variable {C : CellData G b} {F : FanData G b C} {T : Finset V}

open JoinAux Classical in
/-- Route all requests by edge-disjoint simple paths. The parameter `n` in
the per-cell budget may in particular be `Fintype.card V`. Equal terminals
give the nil walk (`IsJoin.nil_iff`); otherwise the length is in `[2, b^6+2]`.
Vertices in the sample occur only as terminals, and no join uses an S--S edge. -/
theorem exists_joins {n : ℕ} (s : Sample G b C F T) (L R : ρ → V)
    (hb : 1000 ≤ b) (hn : n ≤ b ^ 100) (same : ∀ i, C.lab (L i) = C.lab (R i))
    (hcell : ∀ c, (univ.filter fun i ↦ C.lab (L i) = c).card ≤ 8 * n)
    (hend : ∀ v, (univ.filter fun i ↦ L i = v ∨ R i = v).card ≤ b ^ 62) :
    ∃ q : ∀ i, G.Walk (L i) (R i), (∀ i, IsJoin s (q i)) ∧
      (Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet) ∧
      ∀ v, (univ.filter fun i ↦ v ∈ (q i).support ∧ v ≠ L i ∧ v ≠ R i).card ≤ b ^ 70 := by
  classical
  let label (i : ρ) := C.lab (L i)
  let D (c : Fin (b ^ 4)) := univ.filter fun i ↦ label i = c
  have own (i : ρ) : i ∈ D (label i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have each (c : Fin (b ^ 4)) : ∃ q : ∀ i, G.Walk (L i) (R i), Batch s (D c) q :=
    route_batch s L R hb same hend (D c) ((hcell c).trans (Nat.mul_le_mul_left 8 hn))
  choose paths spec using each
  let q (i : ρ) := paths (label i) i
  have geom (i : ρ) : IsJoin s (q i) := (spec (label i)).geom i (own i)
  refine ⟨q, geom, ?_, ?_⟩
  · intro i j hij
    by_cases h : label i = label j
    · change Disjoint (paths (label i) i).edgeSet (paths (label j) j).edgeSet
      rw [h]
      exact (spec (label j)).disj (mem_filter.mpr ⟨mem_univ _, h⟩) (own j) hij
    · -- An edge common to two cells would have its first vertex in both.
      apply Set.disjoint_left.mpr
      intro e
      induction e using Sym2.inductionOn with | _ u w
      intro hi hj
      have h₁ := (geom i).cell u ((q i).fst_mem_support_of_mem_edges hi)
      have h₂ := (geom j).cell u ((q j).fst_mem_support_of_mem_edges hj)
      exact h (h₁.symm.trans h₂)
  · intro v
    -- All charges to `v` come from the unique batch for its label.
    have sub : (univ.filter fun i ↦ v ∈ (q i).support ∧ v ≠ L i ∧ v ≠ R i) ⊆
        (D (C.lab v)).filter fun i ↦ v ∈ joinInterior (paths (C.lab v) i) := by
      intro i hi
      obtain ⟨hs, hx, hy⟩ := (mem_filter.mp hi).2
      have h : label i = C.lab v := ((geom i).cell v hs).symm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
      rw [← h]
      exact mem_joinInterior.mpr ⟨hs, hx, hy⟩
    exact (card_le_card sub).trans ((spec (C.lab v)).cap v)

end EGDense
