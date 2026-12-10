import Submission.RobustCore

/-!
# Short paths in a robust core after vertex and edge deletion
-/

namespace Erdos184.Router

open SimpleGraph

variable {V : Type*}

/-- Neighborhoods at every third vertex of a geodesic are disjoint. Counting
them bounds the geodesic length in terms of any positive minimum degree. -/
theorem dist_lt_three_mul_card_div [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 0 < d) (hdeg : ∀ v, d ≤ G.degree v) {x y : V} (hxy : G.Reachable x y) :
    G.dist x y < 3 * (Fintype.card V / d) := by
  classical
  obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
  let I := Finset.range (p.length / 3 + 1)
  let N (i : ℕ) := G.neighborFinset (p.getVert (3 * i))
  have hdist {i : ℕ} (hi : i ∈ I) : G.dist x (p.getVert (3 * i)) = 3 * i := by
    have hle : 3 * i ≤ p.length := by
      have := Finset.mem_range.mp hi
      omega
    have h := length_eq_dist_of_subwalk hp (p.isSubwalk_take (3 * i))
    simpa [Walk.take_length, inf_eq_left.mpr hle] using h.symm
  have hdis : (I : Set ℕ).PairwiseDisjoint N := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun w hiw hjw ↦ ?_
    have h1 := ((G.mem_neighborFinset (p.getVert (3 * i)) w).mp hiw).diff_dist_adj (u := x)
    have h2 := ((G.mem_neighborFinset (p.getVert (3 * j)) w).mp hjw).diff_dist_adj (u := x)
    rw [hdist hi] at h1
    rw [hdist hj] at h2
    omega
  have hcount : (p.length / 3 + 1) * d ≤ Fintype.card V := calc
    _ = ∑ _ ∈ I, d := by simp [I]
    _ ≤ ∑ i ∈ I, (N i).card := Finset.sum_le_sum fun i _ ↦ hdeg (p.getVert (3 * i))
    _ = (I.biUnion N).card := (Finset.card_biUnion hdis).symm
    _ ≤ _ := Finset.card_le_univ _
  have := (Nat.le_div_iff_mul_le hd).mpr hcount
  omega

variable [DecidableEq V]

/-- The number of neighbors disqualified by edge use at `v` is at most the
number of used incident edges, with no assumptions on the candidate set `T`. -/
theorem card_le_card_available_add (v : V) (T X : Finset V) (F : Finset (Sym2 V)) :
    T.card ≤ ((T \ X).filter fun w ↦ s(v, w) ∉ F).card + X.card +
      (F.filter fun e ↦ v ∈ e).card := by
  let K := (T \ X).filter fun w ↦ s(v, w) ∉ F
  let D := T.filter fun w ↦ s(v, w) ∈ F
  have hcover : T ⊆ (K ∪ X) ∪ D := by
    intro w hw
    by_cases hx : w ∈ X <;> by_cases he : s(v, w) ∈ F <;> simp [K, D, hw, hx, he]
  have hD : D.card ≤ (F.filter fun e ↦ v ∈ e).card := by
    apply Finset.card_le_card_of_injOn (fun w ↦ s(v, w))
    · intro w hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left ..⟩
    · exact fun _ _ _ _ h ↦ Sym2.congr_right.mp h
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) hD))

/-- An edge has at most two endpoints, even if the forbidden set contains loops. -/
theorem sum_incidence_le_twice (T : Finset V) (F : Finset (Sym2 V)) :
    ∑ v ∈ T, (F.filter fun e ↦ v ∈ e).card ≤ 2 * F.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ F, (T.filter fun v ↦ v ∈ e).card := by simp only [Finset.card_filter]
    _ ≤ ∑ _ ∈ F, 2 := Finset.sum_le_sum fun e _ ↦ calc
      _ ≤ e.toFinset.card := Finset.card_le_card fun _ hv ↦
        Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- There are few vertices with many used incident edges. -/
theorem card_hot_mul_le (T : Finset V) (F : Finset (Sym2 V)) (s : ℕ) :
    (T.filter fun v ↦ s ≤ (F.filter fun e ↦ v ∈ e).card).card * s ≤ 2 * F.card := by
  let hot := T.filter fun v ↦ s ≤ (F.filter fun e ↦ v ∈ e).card
  calc
    _ = ∑ _ ∈ hot, s := by simp [hot]
    _ ≤ ∑ v ∈ hot, (F.filter fun e ↦ v ∈ e).card := Finset.sum_le_sum fun _ hv ↦
      (Finset.mem_filter.mp hv).2
    _ ≤ _ := sum_incidence_le_twice hot F

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Lower-bound the degree still available into `P` by upper-bounding its two losses. -/
theorem card_filter_adj_le_after_delete (P X : Finset V) (F : Finset (Sym2 V)) (v : V) :
    (P.filter (G.Adj v)).card ≤ ((P \ X).filter ((G.deleteEdges F).Adj v)).card + X.card +
      (F.filter fun e ↦ v ∈ e).card := by
  have heq : ((P.filter (G.Adj v) \ X).filter fun w ↦ s(v, w) ∉ F) =
      (P \ X).filter ((G.deleteEdges F).Adj v) := by
    ext w
    simp [and_assoc, and_left_comm, and_comm]
  rw [← heq]
  exact card_le_card_available_add ..

/-- If edge deletion destroys an entire disjoint cut, the cut count is at most
the number of deleted edges (not twice this number). -/
theorem card_interedges_le_deleted {A B : Finset V} (hAB : Disjoint A B) (F : Finset (Sym2 V))
    (hn : ∀ a ∈ A, ∀ b ∈ B, ¬(G.deleteEdges F).Adj a b) : (G.interedges A B).card ≤ F.card := by
  apply Finset.card_le_card_of_injOn (fun e : V × V ↦ s(e.1, e.2))
  · intro e he
    obtain ⟨ha, hb, hadj⟩ := G.mem_interedges_iff.mp he
    by_contra h
    exact hn _ ha _ hb (deleteEdges_adj.mpr ⟨hadj, h⟩)
  · intro e he e' he' heq
    rcases Sym2.mk_eq_mk_iff.mp heq with h | rfl
    · exact h
    · exact False.elim <| Finset.disjoint_left.mp hAB
        (G.mem_interedges_iff.mp he).1 (G.mem_interedges_iff.mp he').2.1

/-- A robust large-cut lower bound implies preconnectedness whenever the
surviving degrees reach the large-side threshold and the lost cut edges fit
in the cut budget. Isolated or empty ambient vertices outside `P` do not matter. -/
theorem preconnected_after_delete {P X : Finset V} {F : Finset (Sym2 V)} {d m : ℕ}
    (hdeg : ∀ v ∈ P \ X, d ≤ ((P \ X).filter ((G.deleteEdges F).Adj v)).card)
    (hcut : ∀ A B : Finset V, Disjoint A B → A ∪ B = P → d ≤ A.card → d ≤ B.card →
      m < (G.interedges A B).card)
    (hbudget : F.card + P.card * X.card ≤ m) :
    ((G.deleteEdges F).induce (↑(P \ X) : Set V)).Preconnected := by
  classical
  let Q := P \ X
  let H := G.deleteEdges (↑F : Set (Sym2 V))
  let K := H.induce (Q : Set V)
  change K.Preconnected
  intro u v
  by_contra huv
  let A := Q.filter fun a ↦ ∃ ha : a ∈ Q, K.Reachable u ⟨a, ha⟩
  let B := Q \ A
  have hAQ : A ⊆ Q := Finset.filter_subset _ _
  have hQP : Q ⊆ P := Finset.sdiff_subset
  have hAP := hAQ.trans hQP
  have memA (z : Q) : (z : V) ∈ A ↔ K.Reachable u z := by
    exact ⟨fun h ↦ (Finset.mem_filter.mp h).2.choose_spec, fun h ↦
      Finset.mem_filter.mpr ⟨z.property, z.property, h⟩⟩
  have noAB : ∀ a ∈ A, ∀ b ∈ B, ¬H.Adj a b := by
    intro a ha b hb hab
    obtain ⟨hbQ, hba⟩ := Finset.mem_sdiff.mp hb
    exact hba ((memA ⟨b, hbQ⟩).mpr (((memA ⟨a, hAQ ha⟩).mp ha).trans
      (Adj.reachable (G := K) hab)))
  have left : Q.filter (H.Adj u) ⊆ A := by
    intro w hw
    obtain ⟨hwQ, huw⟩ := Finset.mem_filter.mp hw
    exact (memA ⟨w, hwQ⟩).mpr (Adj.reachable (G := K) huw)
  have right : Q.filter (H.Adj v) ⊆ P \ A := by
    intro w hw
    obtain ⟨hwQ, hvw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_sdiff.mpr ⟨hQP hwQ, fun hwA ↦ huv (((memA ⟨w, hwQ⟩).mp hwA).trans
      (Adj.reachable (G := K) hvw.symm))⟩
  have hbig := hcut A (P \ A) Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hAP)
    ((hdeg u u.property).trans (Finset.card_le_card left))
    ((hdeg v v.property).trans (Finset.card_le_card right))
  have he : G.interedges A (P \ A) ⊆ G.interedges A X ∪ G.interedges A B := by
    intro e he
    obtain ⟨ha, hb, hab⟩ := G.mem_interedges_iff.mp he
    obtain ⟨hbP, hba⟩ := Finset.mem_sdiff.mp hb
    by_cases hx : e.2 ∈ X
    · exact Finset.mem_union_left _ (G.mem_interedges_iff.mpr ⟨ha, hx, hab⟩)
    · exact Finset.mem_union_right _ (G.mem_interedges_iff.mpr ⟨ha,
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hbP, hx⟩, hba⟩, hab⟩)
  have hcard := (Finset.card_le_card he).trans (Finset.card_union_le _ _)
  have hax := (G.card_interedges_le_mul A X).trans
    (Nat.mul_le_mul_right X.card (Finset.card_le_card hAP))
  have hab := card_interedges_le_deleted G (A := A) (B := B) Finset.disjoint_sdiff F noAB
  omega

/-- The core from `exists_robust_core` routes any surviving terminal pair by a
short simple path, using no forbidden vertex or edge. The first budget counts
local degree loss, and the second counts the loss from any one cut. -/
theorem exists_short_path_avoiding {P X : Finset V} {F : Finset (Sym2 V)} {k : ℕ}
    (hk : 0 < k) (hdeg : ∀ v ∈ P, 8 * k < (P.filter (G.Adj v)).card)
    (hcut : ∀ A B : Finset V, Disjoint A B → A ∪ B = P → 2 * k ≤ A.card → 2 * k ≤ B.card →
      8 * k * k < (G.interedges A B).card)
    (hloss : ∀ v ∈ P \ X, X.card + (F.filter fun e ↦ v ∈ e).card ≤ 6 * k)
    (hbudget : F.card + P.card * X.card ≤ 8 * k * k)
    {x y : V} (hx : x ∈ P \ X) (hy : y ∈ P \ X) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length < 3 * (P.card / (2 * k)) ∧
      (∀ z ∈ p.support, z ∈ P \ X) ∧ Disjoint p.edges.toFinset F := by
  let Q := P \ X
  let H := G.deleteEdges (↑F : Set (Sym2 V))
  let K := H.induce (Q : Set V)
  have hremain (v : V) (hv : v ∈ Q) : 2 * k ≤ (Q.filter (H.Adj v)).card := by
    have h1 := hdeg v (Finset.mem_sdiff.mp hv).1
    have h2 := hloss v hv
    have h3 := card_filter_adj_le_after_delete G P X F v
    change (P.filter (G.Adj v)).card ≤ (Q.filter (H.Adj v)).card + _ + _ at h3
    omega
  have hK : K.Preconnected := preconnected_after_delete G hremain hcut hbudget
  have hxy := hK (⟨x, hx⟩ : Q) (⟨y, hy⟩ : Q)
  have hKdeg (v : Q) : 2 * k ≤ K.degree v := by
    rw [degree_induce_finset H Q]
    exact hremain v v.property
  have hd := dist_lt_three_mul_card_div K (by omega : 0 < 2 * k) hKdeg hxy
  obtain ⟨p, hp, hlen⟩ := hxy.exists_path_of_dist
  let i : K →g H := (SimpleGraph.Embedding.induce (Q : Set V)).toHom
  let q : H.Walk x y := p.map i
  have hq : q.IsPath := hp.map Subtype.val_injective
  let hHG : H ≤ G := G.deleteEdges_le F
  refine ⟨q.mapLe hHG, hq.mapLe hHG, ?_, ?_, ?_⟩
  · rw [Walk.length_mapLe, show q.length = p.length from Walk.length_map .., hlen]
    have hn : Fintype.card Q ≤ P.card := (Fintype.card_coe Q).trans_le
      (Finset.card_le_card Finset.sdiff_subset)
    exact hd.trans_le (Nat.mul_le_mul_left _ (Nat.div_le_div_right hn))
  · intro z hz
    rw [Walk.support_mapLe_eq_support, show q.support = p.support.map i from Walk.support_map ..]
      at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    exact w.property
  · apply Finset.disjoint_left.mpr
    intro e he
    rw [List.mem_toFinset, Walk.edges_mapLe_eq_edges] at he
    have hed := q.edges_subset_edgeSet he
    rw [show H = G.deleteEdges F from rfl, edgeSet_deleteEdges] at hed
    exact hed.2

end Erdos184.Router
