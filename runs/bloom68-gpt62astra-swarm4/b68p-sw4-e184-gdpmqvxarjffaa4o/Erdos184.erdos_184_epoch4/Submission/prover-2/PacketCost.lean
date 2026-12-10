import Submission.Retirement

/-!
# Decomposition costs for vertex packets

`CostLE.map` lifts a decomposition along an injective vertex map, and `CostLE.finset_sup`
sums budgets of edge-disjoint graphs on a common vertex type. `CostLE.sup_packets` combines
arbitrary local graphs on disjoint packets; `CostLE.of_packets` applies this to an ambient
graph whose edges are covered by the packets.
-/

open SimpleGraph

namespace Erdos184

variable {V W : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Spanning coercion adds only isolated vertices outside the subtype. -/
theorem support_spanningCoe_subset {s : Set V} (J : SimpleGraph s) : J.spanningCoe.support ⊆ s := by
  rw [support_spanningCoe]
  rintro _ ⟨v, _, rfl⟩
  exact v.property

/-- Graphs on disjoint vertex subtypes remain edge-disjoint in the ambient type. -/
theorem disjoint_spanningCoe {s t : Set V} {J : SimpleGraph s} {K : SimpleGraph t}
    (h : Disjoint s t) : Disjoint J.spanningCoe K.spanningCoe :=
  disjoint_of_disjoint_support _ (h.mono (support_spanningCoe_subset J) (support_spanningCoe_subset K))

section Cost

variable [Fintype V] [Fintype W]

/-- Combine a finite family of edge-disjoint graphs; vertices need not be disjoint. -/
theorem CostLE.finset_sup {ι : Type*} (s : Finset ι) {F : ι → SimpleGraph V} {k : ι → ℕ}
    (hd : (s : Set ι).PairwiseDisjoint F) (hc : ∀ i ∈ s, CostLE (F i) (k i)) :
    CostLE (s.sup F) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CostLE.bot (V := V))
  | @insert i s hi ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi] at hd
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (hc i (Finset.mem_insert_self ..)).sup
      (ih hd.1 fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
      (Finset.disjoint_sup_right.mpr fun j hj ↦ hd.2 j hj)

/-- Relabel the vertices injectively, adding isolated vertices outside the image. -/
theorem CostLE.map (h : CostLE G k) (f : V → W) (hf : Function.Injective f) :
    CostLE (G.map f) k := by
  let e : V ↪ W := ⟨f, hf⟩
  obtain ⟨D, hg, hd, hu, hk⟩ := h.pieces_image (Embedding.map e G).toCopy
  exact ⟨D, hg, ⟨hd, hu.trans (G.edgeSet_map e).symm⟩, hk⟩

/-- Deleting isolated vertices preserves the class of allowed pieces. In the cycle
case every vertex has positive degree; in the one-edge case only the edge count matters. -/
theorem Good.induce_of_support {s : Set V} [Fintype s] (h : Good G) (hs : G.support ⊆ s) :
    Good (G.induce s) := by
  classical
  rcases h with ⟨hc, hd⟩ | he
  · have hall : s = Set.univ := Set.eq_univ_of_forall fun v ↦
      hs ((G.degree_pos_iff_mem_support v).mp (by rw [hd v]; decide))
    subst s
    exact Good.of_iso (Or.inl ⟨hc, hd⟩) G.induceUnivIso.symm
  · apply Or.inr
    convert! (card_edgeFinset_induce_of_support_subset hs).trans he

/-- Restrict a decomposition to a vertex set containing the support. This is the
converse of `CostLE.of_induce`; no claim is made about restricting to arbitrary sets. -/
theorem CostLE.induce_of_support {s : Set V} [Fintype s] (h : CostLE G k) (hs : G.support ⊆ s) :
    CostLE (G.induce s) k := by
  classical
  obtain ⟨D, hg, ⟨hd, hu⟩, hk⟩ := h
  let pull : G.Subgraph → (G.induce s).Subgraph := Subgraph.comap (Embedding.induce s).toHom
  have edge (H : G.Subgraph) :
      (pull H).edgeSet = Sym2.map (Subtype.val : s → V) ⁻¹' H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | h x y => exact ⟨And.right, fun hxy ↦ ⟨H.adj_sub hxy, hxy⟩⟩
  refine ⟨D.image pull, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hk⟩
  · intro K hK
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
    let t : Set H.verts := Subtype.val ⁻¹' s
    have ht : H.coe.support ⊆ t := fun _ ⟨_, e⟩ ↦ hs (H.adj_sub e).mem_support_left
    -- The two vertex types express the same intersection in opposite orders.
    let e : H.coe.induce t ≃g (pull H).coe := {
      toFun := fun ⟨⟨v, hH⟩, hv⟩ ↦ ⟨⟨v, hv⟩, hH⟩
      invFun := fun ⟨⟨v, hv⟩, hH⟩ ↦ ⟨⟨v, hH⟩, hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ ⟨And.right, fun hxy ↦ ⟨H.adj_sub hxy, hxy⟩⟩ }
    exact ((hg H hH).induce_of_support ht).of_iso e
  · intro K hK L hL hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hL
    simp only [Function.onFun, edge]
    exact Disjoint.preimage _ (hd hA hB (ne_of_apply_ne pull hne))
  · change (⋃ K ∈ (D.image pull : Set (G.induce s).Subgraph), K.edgeSet) = _
    rw [Finset.coe_image, Set.biUnion_image]
    simp only [edge, Finset.mem_coe, ← Set.preimage_iUnion, hu]
    ext e
    induction e using Sym2.ind with | h x y => rfl

/-- Adding isolated vertices around an arbitrary graph on a subtype does not change its budget. -/
@[simp] theorem costLE_spanningCoe_iff {s : Set V} [Fintype s] {J : SimpleGraph s} :
    CostLE J.spanningCoe k ↔ CostLE J k := by
  constructor
  · intro h
    simpa only [induce_spanningCoe] using h.induce_of_support (support_spanningCoe_subset J)
  · intro h
    exact h.map Subtype.val Subtype.val_injective

end Cost

/-- Keep exactly the edges internal to `x`, still as a graph on `V`. -/
def onVerts (G : SimpleGraph V) (x : Finset V) : SimpleGraph V :=
  (G.induce (x : Set V)).spanningCoe

@[simp] theorem onVerts_adj {x : Finset V} {u v : V} :
    (onVerts G x).Adj u v ↔ G.Adj u v ∧ u ∈ x ∧ v ∈ x := by
  rw [onVerts, spanningCoe, map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact ⟨hab, a.property, b.property⟩
  · rintro ⟨huv, hu, hv⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, rfl, rfl⟩

theorem onVerts_le (G : SimpleGraph V) (x : Finset V) : onVerts G x ≤ G :=
  G.spanningCoe_induce_le _

theorem support_onVerts_subset (G : SimpleGraph V) (x : Finset V) :
    (onVerts G x).support ⊆ (x : Set V) :=
  support_spanningCoe_subset (G.induce (x : Set V))

theorem onVerts_eq_self_iff {x : Finset V} : onVerts G x = G ↔ G.support ⊆ (x : Set V) :=
  G.spanningCoe_induce_eq_self _

@[simp] theorem induce_onVerts (G : SimpleGraph V) (x : Finset V) :
    (onVerts G x).induce (x : Set V) = G.induce (x : Set V) := induce_spanningCoe

@[simp] theorem costLE_onVerts_iff [Fintype V] {x : Finset V} :
    CostLE (onVerts G x) k ↔ CostLE (G.induce (x : Set V)) k := costLE_spanningCoe_iff

/-- Even restrictions of different graphs have disjoint edges on disjoint packets. -/
theorem disjoint_onVerts {H : SimpleGraph V} {x y : Finset V} (h : Disjoint x y) :
    Disjoint (onVerts G x) (onVerts H y) :=
  disjoint_spanningCoe (Finset.disjoint_coe.mpr h)

/-- An edge cover by packets recovers the ambient graph; isolated vertices need not be covered. -/
theorem sup_onVerts_eq_of_cover (R : SimpleGraph V) {Qs : Finset (Finset V)}
    (hcover : ∀ ⦃u v⦄, R.Adj u v → ∃ Q ∈ Qs, u ∈ Q ∧ v ∈ Q) :
    Qs.sup (onVerts R) = R := by
  apply le_antisymm (Finset.sup_le fun Q _ ↦ onVerts_le R Q)
  intro u v huv
  obtain ⟨Q, hQ, hu, hv⟩ := hcover huv
  exact Finset.le_sup (f := onVerts R) hQ (onVerts_adj.mpr ⟨huv, hu, hv⟩)

/-- Lift and combine graphs given separately on disjoint packets. The local graphs need
not be presented as restrictions of any particular ambient graph. -/
theorem CostLE.sup_packets [Fintype V] (Qs : Finset (Finset V))
    {F : (Q : Finset V) → SimpleGraph (Q : Set V)} {k : Finset V → ℕ}
    (hd : (Qs : Set (Finset V)).PairwiseDisjoint id) (hc : ∀ Q ∈ Qs, CostLE (F Q) (k Q)) :
    CostLE (Qs.sup fun Q ↦ (F Q).spanningCoe) (∑ Q ∈ Qs, k Q) :=
  CostLE.finset_sup Qs
    (fun _ hA _ hB hne ↦ disjoint_spanningCoe (Finset.disjoint_coe.mpr (hd hA hB hne)))
    (fun Q hQ ↦ costLE_spanningCoe_iff.mpr (hc Q hQ))

/-- If each edge of `R` is internal to a packet in a pairwise disjoint family, lift
and combine the decompositions found on the packet subtypes. -/
theorem CostLE.of_packets [Fintype V] {R : SimpleGraph V} (Qs : Finset (Finset V))
    {k : Finset V → ℕ} (hd : (Qs : Set (Finset V)).PairwiseDisjoint id)
    (hcover : ∀ ⦃u v⦄, R.Adj u v → ∃ Q ∈ Qs, u ∈ Q ∧ v ∈ Q)
    (hc : ∀ Q ∈ Qs, CostLE (R.induce (Q : Set V)) (k Q)) : CostLE R (∑ Q ∈ Qs, k Q) := by
  rw [← sup_onVerts_eq_of_cover R hcover]
  exact CostLE.sup_packets Qs (F := fun Q ↦ R.induce (Q : Set V)) hd hc

end Erdos184
