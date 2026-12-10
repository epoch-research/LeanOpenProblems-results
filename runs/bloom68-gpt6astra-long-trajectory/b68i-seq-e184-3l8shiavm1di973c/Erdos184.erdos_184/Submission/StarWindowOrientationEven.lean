import Submission.StarWindowCompletion

/-!
# Orienting even graphs by elementary simple-cycle deletion

No Euler-tour existence theorem is assumed. Delete a literal nonempty simple
cycle, orient its literal dart list, and recurse on the strictly smaller
actual even remainder. The resulting orientation has equal in/out degrees.
The auxiliary-odd-vertex construction is in `StarWindowOrientationBalanced`.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open SimpleGraph PhysicalGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowOrientation
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exactly one direction of every actual edge, represented by a finite table. -/
structure Orientation (G : SimpleGraph V) where
  arcs : Finset (V × V)
  adj_iff : ∀ v w, G.Adj v w ↔ (v, w) ∈ arcs ∨ (w, v) ∈ arcs
  asymmetric : ∀ v w, (v, w) ∈ arcs → (w, v) ∉ arcs

namespace Orientation
variable {G : SimpleGraph V} (O : Orientation G)
def outDegree (v : V) : ℕ := (O.arcs.filter fun d => d.1 = v).card
def inDegree (v : V) : ℕ := (O.arcs.filter fun d => d.2 = v).card
def outNeighbors (v : V) : Finset V := Finset.univ.filter fun w => (v, w) ∈ O.arcs
def inNeighbors (v : V) : Finset V := Finset.univ.filter fun w => (w, v) ∈ O.arcs
def Balanced : Prop := ∀ v, O.outDegree v = O.inDegree v
lemma adjacent {v w : V} (h : (v, w) ∈ O.arcs) : G.Adj v w := (O.adj_iff v w).mpr (Or.inl h)

@[simp] lemma out_card (v : V) : (O.outNeighbors v).card = O.outDegree v := by
  symm
  apply Finset.card_bij (fun d _ => d.2)
  · intro d hd
    obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hd
    simp only [outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [← hv, Prod.eta] using hd
  · intro d hd e he hde
    have hd' := (Finset.mem_filter.mp hd).2
    have he' := (Finset.mem_filter.mp he).2
    exact Prod.ext (hd'.trans he'.symm) hde
  · intro w hw
    exact ⟨(v, w), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩, rfl⟩

@[simp] lemma in_card (v : V) : (O.inNeighbors v).card = O.inDegree v := by
  symm
  apply Finset.card_bij (fun d _ => d.1)
  · intro d hd
    obtain ⟨hd, hv⟩ := Finset.mem_filter.mp hd
    simp only [inNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [← hv, Prod.eta] using hd
  · intro d hd e he hde
    exact Prod.ext hde ((Finset.mem_filter.mp hd).2.trans (Finset.mem_filter.mp he).2.symm)
  · intro w hw
    exact ⟨(w, v), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, rfl⟩, rfl⟩

lemma out_add_in (v : V) : O.outDegree v + O.inDegree v = G.degree v := by
  have hdis : Disjoint (O.outNeighbors v) (O.inNeighbors v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hi
    exact O.asymmetric v w (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hi).2
  have hrow : O.outNeighbors v ∪ O.inNeighbors v = G.neighborFinset v := by
    ext w
    simp only [outNeighbors, inNeighbors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_neighborFinset, O.adj_iff]
  rw [← O.out_card, ← O.in_card, ← Finset.card_union_of_disjoint hdis, hrow,
    SimpleGraph.card_neighborFinset_eq_degree]

lemma out_subset (v : V) : O.outNeighbors v ⊆ G.neighborFinset v :=
  fun _ h => (G.mem_neighborFinset _ _).mpr (O.adjacent (Finset.mem_filter.mp h).2)

end Orientation

/-- Filtered finite-set cardinality is the literal list occurrence count. -/
lemma card_filter_toFinset {A : Type*} [DecidableEq A] (l : List A) (hl : l.Nodup) (P : A → Prop) [DecidablePred P] :
    (l.toFinset.filter P).card = l.countP (fun a => decide (P a)) := by
  have he : l.toFinset.filter P = (l.filter fun a => decide (P a)).toFinset := by
    ext a; simp
  rw [he, List.toFinset_card_of_nodup (hl.filter _), List.countP_eq_length_filter]

variable {G : SimpleGraph V} {v w : V}
def walkArcs (p : G.Walk v w) : List (V × V) := p.darts.map fun d => (d.fst, d.snd)

lemma walkArcs_edges (p : G.Walk v w) :
    (walkArcs p).map (fun d => s(d.1, d.2)) = p.edges := by
  simp only [walkArcs, List.map_map, SimpleGraph.Walk.edges]
  rfl

lemma walkArcs_adj (p : G.Walk v w) {d : V × V} (hd : d ∈ walkArcs p) : G.Adj d.1 d.2 := by
  obtain ⟨d', _, rfl⟩ := List.mem_map.mp hd
  exact d'.adj

/-- Orient the actual dart list of a simple cycle. -/
def cycleOrientation (p : G.Walk v v) (hp : p.IsCycle) : Orientation p.toSubgraph.spanningCoe where
  arcs := (walkArcs p).toFinset
  adj_iff := by
    intro x y
    change p.toSubgraph.Adj x y ↔ _
    rw [Walk.adj_toSubgraph_iff_mem_edges, ← walkArcs_edges]
    simp only [List.mem_map, List.mem_toFinset]
    constructor
    · rintro ⟨d, hd, he⟩
      rcases Sym2.eq_iff.mp he with h | h
      · left
        have he' : d = (x, y) := Prod.ext h.1 h.2
        exact he' ▸ hd
      · right
        have he' : d = (y, x) := Prod.ext h.1 h.2
        exact he' ▸ hd
    · rintro (h | h)
      · exact ⟨(x, y), h, rfl⟩
      · exact ⟨(y, x), h, Sym2.eq_swap⟩
  asymmetric := by
    intro x y hxy hyx
    have hn : ((walkArcs p).map fun d => s(d.1, d.2)).Nodup := by
      rw [walkArcs_edges]; exact hp.isTrail.edges_nodup
    have he := List.inj_on_of_nodup_map hn (List.mem_toFinset.mp hxy)
      (List.mem_toFinset.mp hyx) Sym2.eq_swap
    exact (walkArcs_adj p (List.mem_toFinset.mp hxy)).ne (Prod.mk.inj he).1

lemma cycleOrientation_balanced (p : G.Walk v v) (hp : p.IsCycle) :
    (cycleOrientation p hp).Balanced := by
  intro x
  have hn : (walkArcs p).Nodup := List.Nodup.of_map (fun d : V × V => s(d.1, d.2)) (by
    rw [walkArcs_edges]; exact hp.isTrail.edges_nodup)
  change ((walkArcs p).toFinset.filter fun d => d.1 = x).card =
    ((walkArcs p).toFinset.filter fun d => d.2 = x).card
  rw [card_filter_toFinset _ hn, card_filter_toFinset _ hn]
  have hperm : ((walkArcs p).map Prod.fst).Perm ((walkArcs p).map Prod.snd) := by
    simp only [walkArcs, List.map_map]
    change (p.darts.map (fun d => d.fst)).Perm (p.darts.map fun d => d.snd)
    rw [p.map_fst_darts, p.map_snd_darts]
    exact p.tail_support_perm_dropLast_support.symm
  simpa only [List.countP_map, Function.comp_def] using hperm.countP_eq (fun v => decide (v = x))

namespace Orientation
variable {H K : SimpleGraph V}

lemma arcs_disjoint (O : Orientation H) (P : Orientation K) (hd : Disjoint H K) : Disjoint O.arcs P.arcs := by
  apply Finset.disjoint_left.mpr
  intro d hdO hdP
  exact Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hd)
    (H.mem_edgeSet.mpr (O.adjacent hdO)) (K.mem_edgeSet.mpr (P.adjacent hdP))

/-- Union two edge-disjoint physical orientations. -/
def join (O : Orientation H) (P : Orientation K) (hd : Disjoint H K) : Orientation (H ⊔ K) where
  arcs := O.arcs ∪ P.arcs
  adj_iff := by
    intro v w
    simp only [sup_adj, O.adj_iff, P.adj_iff, Finset.mem_union]
    tauto
  asymmetric := by
    intro v w hvw hwv
    rcases Finset.mem_union.mp hvw with h | h <;> rcases Finset.mem_union.mp hwv with k | k
    · exact O.asymmetric v w h k
    · exact Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hd)
        (H.mem_edgeSet.mpr (O.adjacent h)) (K.mem_edgeSet.mpr (P.adjacent k).symm)
    · exact Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hd)
        (H.mem_edgeSet.mpr (O.adjacent k).symm) (K.mem_edgeSet.mpr (P.adjacent h))
    · exact P.asymmetric v w h k

lemma join_balanced (O : Orientation H) (P : Orientation K) (hd : Disjoint H K)
    (hO : O.Balanced) (hP : P.Balanced) : (O.join P hd).Balanced := by
  intro v
  change ((O.arcs ∪ P.arcs).filter fun d => d.1 = v).card =
    ((O.arcs ∪ P.arcs).filter fun d => d.2 = v).card
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint ((O.arcs_disjoint P hd).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.card_union_of_disjoint ((O.arcs_disjoint P hd).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  exact congrArg₂ (· + ·) (hO v) (hP v)
end Orientation

/-- Every even finite graph is oriented by recursively removing actual simple
cycles. This is the elementary cycle decomposition proof, NOT an Euler oracle. -/
theorem exists_even_orientation (G : SimpleGraph V) (he : EvenGraph G) :
    ∃ O : Orientation G, O.Balanced := by
  suffices ∀ n (G : SimpleGraph V), G.edgeFinset.card = n → EvenGraph G →
      ∃ O : Orientation G, O.Balanced from this G.edgeFinset.card G rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hn he
    by_cases hbot : G = ⊥
    · subst G
      refine ⟨⟨∅, ?_, ?_⟩, ?_⟩
      · simp
      · simp
      · intro v; rfl
    have hcy : ¬G.IsAcyclic := fun hf => hbot (SelectiveScaffold.even_forest_eq_bot hf he)
    obtain ⟨v, p, hp⟩ : ∃ v, ∃ p : G.Walk v v, p.IsCycle := by
      simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hcy
    let C := p.toSubgraph.spanningCoe
    let R := G \ C
    have hCG : C ≤ G := p.toSubgraph.spanningCoe_le
    have hce : EvenGraph C := evenGraph_cycle_spanningCoe hp
    have hre : EvenGraph R := (evenGraph_sdiff_iff hCG).mpr fun x => ⟨fun _ => hce x, fun _ => he x⟩
    have hpos : 0 < C.edgeFinset.card := by
      apply Finset.card_pos.mpr
      exact ⟨s(v, p.snd), mem_edgeFinset.mpr (p.toSubgraph_adj_snd hp.not_nil)⟩
    have hsmall : R.edgeFinset.card < n := by
      have hc := Finset.card_le_card (edgeFinset_mono hCG)
      have hR : R.edgeFinset.card = G.edgeFinset.card - C.edgeFinset.card := by
        rw [edgeFinset_sdiff, Finset.card_sdiff_of_subset (edgeFinset_mono hCG)]
      omega
    obtain ⟨O, hO⟩ := ih R.edgeFinset.card hsmall R (by congr!) hre
    have hdis : Disjoint C R := by
      apply SimpleGraph.disjoint_edgeSet.mp
      change Disjoint C.edgeSet (G \ C).edgeSet
      rw [edgeSet_sdiff]
      exact Set.disjoint_sdiff_right
    have hcover : C ⊔ R = G := by
      ext x y
      change (C.Adj x y ∨ G.Adj x y ∧ ¬C.Adj x y) ↔ G.Adj x y
      constructor
      · rintro (h | h); exact hCG h; exact h.1
      · intro h; by_cases hc : C.Adj x y; exact Or.inl hc; exact Or.inr ⟨h, hc⟩
    have hres : ∃ O : Orientation (C ⊔ R), O.Balanced :=
      ⟨(cycleOrientation p hp).join O hdis,
        (cycleOrientation p hp).join_balanced O hdis (cycleOrientation_balanced p hp) hO⟩
    exact hcover ▸ hres

end StarWindowOrientation
