import Submission.OnlinePairing.Clique

/-! # Exact four-cycle cancellation of a paired small clique -/

namespace OnlinePairing

open SimpleGraph ColoredLift
open scoped Classical

set_option maxHeartbeats 1000000

variable {A W : Type*}

lemma incidence_edge {u v : A} (huv : u ≠ v) (c : Sym2 A → W) (a : A) (w : W) :
    Incidence (SimpleGraph.edge u v) c a w ↔ (a = u ∨ a = v) ∧ c s(u, v) = w := by
  simp [Incidence, SimpleGraph.edgeSet_edge_of_ne huv, Sym2.mem_iff]

/-- The new path and the old path for one pair form a simple four-cycle.
The color freshness hypothesis is exactly what keeps the right vertices distinct. -/
theorem four_cycle_paid [Fintype A] [Fintype W] {u v : A} (huv : u ≠ v)
    (c : Sym2 A → W) (w : W) (hcw : c s(u, v) ≠ w) :
    Paid (graph (SimpleGraph.edge u v) c ⊔ star {u, v} w) 1 := by
  classical
  let G := graph (SimpleGraph.edge u v) c ⊔ star {u, v} w
  let q : Fin 4 → A ⊕ W := ![.inl u, .inr (c s(u, v)), .inl v, .inr w]
  have hq : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
  have ha (i : Fin 4) : G.Adj (q i) (q (finRotate 4 i)) := by
    fin_cases i
    · change Incidence (SimpleGraph.edge u v) c u (c s(u, v)) ∨ _
      exact Or.inl ((incidence_edge huv c _ _).mpr ⟨Or.inl rfl, rfl⟩)
    · change Incidence (SimpleGraph.edge u v) c v (c s(u, v)) ∨ _
      exact Or.inl ((incidence_edge huv c _ _).mpr ⟨Or.inr rfl, rfl⟩)
    · change _ ∨ (v ∈ ({u, v} : Finset A) ∧ w = w)
      exact Or.inr ⟨by simp, rfl⟩
    · change _ ∨ (u ∈ ({u, v} : Finset A) ∧ w = w)
      exact Or.inr ⟨by simp, rfl⟩
  let C := Cyclic.subgraph (by decide : 3 ≤ 4) q ha
  have hspan : C.spanningCoe = G := by
    apply SimpleGraph.edgeSet_injective
    rw [Subgraph.edgeSet_spanningCoe, Cyclic.subgraph_edgeSet]
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      cases x <;> cases y <;>
        simp [G, graph, star, incidence_edge huv, q, Set.mem_range,
          Fin.exists_fin_succ, eq_comm] <;> tauto
  exact Paid.of_cycle C (Cyclic.connected_regular _ _ hq _) hspan

/-- The one-edge spanning subgraph corresponding to an actual auxiliary edge. -/
def oneEdge {H : SimpleGraph A} (e : H.edgeSet) : SimpleGraph A :=
  SimpleGraph.fromEdgeSet {e.val}

lemma oneEdge_edgeSet {H : SimpleGraph A} (e : H.edgeSet) :
    (oneEdge e).edgeSet = {e.val} := by
  rw [oneEdge, SimpleGraph.edgeSet_fromEdgeSet]
  ext d
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl, H.not_isDiag_of_mem_edgeSet e.property⟩

lemma oneEdge_le {H : SimpleGraph A} (e : H.edgeSet) : oneEdge e ≤ H := by
  apply SimpleGraph.edgeSet_subset_edgeSet.mp
  rw [oneEdge_edgeSet]
  exact Set.singleton_subset_iff.mpr e.property

lemma oneEdge_sup [Fintype A] (H : SimpleGraph A) :
    Finset.univ.sup (fun e : H.edgeSet => oneEdge e) = H := by
  rw [Finset.sup_eq_iSup]
  simp only [Finset.mem_univ, iSup_true]
  simpa only [oneEdge, iSup_subtype] using H.biSup_fromEdgeSet_singleton_eq

lemma MatchingOn.card_edges_le [Fintype A] {H : SimpleGraph A} {S : Finset A}
    (hM : MatchingOn H S) : Fintype.card H.edgeSet ≤ S.card := by
  classical
  let f : H.edgeSet → S := fun e => ⟨e.val.out.1, hM.edge_mem e.property (Sym2.out_fst_mem e.val)⟩
  have hf : Function.Injective f := by
    intro e d hed
    apply Subtype.ext
    exact hM.edge_eq e.property d.property (Sym2.out_fst_mem e.val)
      (by
        have hh : e.val.out.1 = d.val.out.1 := congrArg Subtype.val hed
        rw [hh]
        exact Sym2.out_fst_mem d.val)
  simpa using Fintype.card_le_of_injective f hf

/-- The exact double-counting identity for an exact-support matching. -/
lemma MatchingOn.twice_card_edges [Fintype A] {H : SimpleGraph A} {S : Finset A}
    (hM : MatchingOn H S) : 2 * H.edgeFinset.card = S.card := by
  classical
  let f : ColoredLift.Flag H → S := fun p =>
    ⟨p.2.val, hM.edge_mem p.1.property p.2.property⟩
  have hinj : Function.Injective f := by
    rintro ⟨e, a⟩ ⟨d, b⟩ hab
    have hh : a.val = b.val := congrArg Subtype.val hab
    have hed : e = d := Subtype.ext (hM.edge_eq e.property d.property a.property
      (hh.symm ▸ b.property))
    subst d
    have hab' : a = b := Subtype.ext hh
    subst b
    rfl
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨b, hab⟩ := (hM.mem_iff a.val).mp a.property
    exact ⟨⟨⟨s(a.val, b), hab⟩, ⟨a.val, Sym2.mem_mk_left _ _⟩⟩, rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  simpa only [ColoredLift.card_flag, Fintype.card_coe] using hcard

lemma MatchingOn.card_edges_half [Fintype A] {H : SimpleGraph A} {S : Finset A}
    (hM : MatchingOn H S) : Fintype.card H.edgeSet = S.card / 2 := by
  have h := hM.twice_card_edges
  rw [SimpleGraph.edgeFinset_card] at h
  omega

lemma star_biUnion {I : Type*} (s : Finset I) (F : I → Finset A) (w : W) :
    star (s.biUnion F) w = s.sup (fun i => star (F i) w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.biUnion_insert, Finset.sup_insert, ih]

/-- Cancel every pair of a matching against the incoming right vertex.
This emits one four-cycle per matching edge; no single edges are paid here. -/
theorem matching_cancellation_exact [Fintype A] [Fintype W]
    (H : SimpleGraph A) (c : Sym2 A → W) (S : Finset A) (w : W)
    (hM : MatchingOn H S) (hf : Fresh H c w) :
    Paid (graph H c ⊔ star S w) (Fintype.card H.edgeSet) := by
  classical
  let U (e : H.edgeSet) : Finset A := e.val.toFinset
  let B (e : H.edgeSet) := graph (oneEdge e) c ⊔ star (U e) w
  have hU : Finset.univ.biUnion U = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp ha
      exact hM.edge_mem e.property (Sym2.mem_toFinset.mp he)
    · intro ha
      obtain ⟨b, hab⟩ := (hM.mem_iff a).mp ha
      exact Finset.mem_biUnion.mpr ⟨⟨s(a, b), hab⟩, Finset.mem_univ _,
        Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
  have hdisjU {e d : H.edgeSet} (hed : e ≠ d) : Disjoint (U e) (U d) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact hed (Subtype.ext (hM.edge_eq e.property d.property
      (Sym2.mem_toFinset.mp ha) (Sym2.mem_toFinset.mp hb)))
  have hPaid (e : H.edgeSet) : Paid (B e) 1 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (show H.Adj u v from he).ne
      simpa only [B, oneEdge, SimpleGraph.edge, U, Sym2.toFinset_mk_eq] using
        four_cycle_paid huv c w (hf s(u, v) he)
  have hproper : Proper H c := by
    intro e f he hf a hae haf hc
    exact hM.edge_eq he hf hae haf
  have hdisjB {e d : H.edgeSet} (hed : e ≠ d) : Disjoint (B e) (B d) := by
    dsimp [B]
    rw [disjoint_sup_left, disjoint_sup_right, disjoint_sup_right]
    refine ⟨⟨?_, graph_disjoint_star (hf.mono (oneEdge_le e)) (U d)⟩,
      ⟨(graph_disjoint_star (hf.mono (oneEdge_le d)) (U e)).symm,
        star_disjoint (hdisjU hed) w⟩⟩
    apply ColoredLift.graph_disjoint hproper (oneEdge_le e) (oneEdge_le d)
    rw [← SimpleGraph.disjoint_edgeSet, oneEdge_edgeSet, oneEdge_edgeSet]
    exact Set.disjoint_singleton.mpr (fun h => hed (Subtype.ext h))
  have hB : Finset.univ.sup B = graph H c ⊔ star S w := by
    rw [show B = (fun e => graph (oneEdge e) c) ⊔ (fun e => star (U e) w) from rfl,
      Finset.sup_sup, ← graph_finset_sup, oneEdge_sup]
    congr 1
    rw [← hU]
    exact (star_biUnion Finset.univ U w).symm
  rw [← hB]
  simpa using Paid.finset_sup Finset.univ B (fun _ => 1)
    (fun e _ => hPaid e) (fun e _ d _ hed => hdisjB hed)


/-- Exactly one four-cycle per paired pair gives the sharp local half-cardinality budget. -/
theorem matching_cancellation_half [Fintype A] [Fintype W]
    (H : SimpleGraph A) (c : Sym2 A → W) (S : Finset A) (w : W)
    (hM : MatchingOn H S) (hf : Fresh H c w) :
    Paid (graph H c ⊔ star S w) (S.card / 2) := by
  rw [← hM.card_edges_half]
  exact matching_cancellation_exact H c S w hM hf

/-- A convenient weaker cardinality form of the four-cycle cancellation budget. -/
theorem matching_cancellation [Fintype A] [Fintype W]
    (H : SimpleGraph A) (c : Sym2 A → W) (S : Finset A) (w : W)
    (hM : MatchingOn H S) (hf : Fresh H c w) :
    Paid (graph H c ⊔ star S w) S.card :=
  (matching_cancellation_exact H c S w hM hf).mono hM.card_edges_le

end OnlinePairing
