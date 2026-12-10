import Submission.RouterDefs
import Submission.CoreStructure

/-!
# Footprints of high-phase routes and small reservations

A request's endpoints need not be in its reservoir, nor outside its forbidden set.
The edge footprint is therefore asymmetric: one end is an allowed transit, while the
other can also be either request endpoint. Avoidance of the direct pair is essential.
-/

namespace EG.High

open Finset Erdos184.Core

section Neighbors

variable {V : Type*}

theorem usedNeighbors_mono {A B : Finset V} {U U' : Finset (Sym2 V)} (hAB : A ⊆ B)
    (hUU' : U ⊆ U') (v : V) : usedNeighbors A U v ⊆ usedNeighbors B U' v := by
  intro w hw
  obtain ⟨hwA, he⟩ := mem_usedNeighbors.mp hw
  exact mem_usedNeighbors.mpr ⟨hAB hwA, hUU' he⟩

theorem usedNeighbors_union [DecidableEq V] [DecidableEq (Sym2 V)] (A : Finset V)
    (U U' : Finset (Sym2 V)) (v : V) :
    usedNeighbors A (U ∪ U') v = usedNeighbors A U v ∪ usedNeighbors A U' v := by
  ext w
  simp [and_or_left]

/-- Used neighbors are in bijection with incident reservations via `w ↦ s(v,w)`.
This counts a diagonal reservation once and needs no adjacency or looplessness assumption. -/
theorem card_usedNeighbors_eq_card_filter [Fintype V] (U : Finset (Sym2 V)) (v : V)
    [DecidablePred (fun e : Sym2 V ↦ v ∈ e)] :
    (usedNeighbors univ U v).card = (U.filter fun e ↦ v ∈ e).card := by
  have hm : (usedNeighbors univ U v).map (Sym2.mkEmbedding v) = U.filter (fun e ↦ v ∈ e) := by
    ext e
    constructor
    · intro he
      obtain ⟨w, hw, rfl⟩ := mem_map.mp he
      exact mem_filter.mpr ⟨(mem_usedNeighbors.mp hw).2, Sym2.mem_mk_left v w⟩
    · intro he
      obtain ⟨heU, hv⟩ := mem_filter.mp he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact mem_map.mpr ⟨w, mem_usedNeighbors.mpr ⟨mem_univ w, heU⟩, rfl⟩
  rw [← hm, card_map]

end Neighbors

namespace RouterState

variable {V : Type*} [Fintype V] {r s t t' : ℕ} {U U' : Finset (Sym2 V)}

theorem empty (r : ℕ) : RouterState r 0 (∅ : Finset (Sym2 V)) := by
  constructor
  · simp
  · intro v
    simp [usedNeighbors]

/-- Dropping unused reservations can only release capacity. -/
theorem mono (h : RouterState r t U) (hsub : U' ⊆ U) : RouterState r t U' :=
  ⟨(card_le_card hsub).trans h.card_le,
   fun v ↦ (card_le_card (usedNeighbors_mono Subset.rfl hsub v)).trans (h.load_le v)⟩

theorem weaken_stage (h : RouterState r t U) (ht : t ≤ t') : RouterState r t' U :=
  ⟨h.card_le.trans (Nat.mul_le_mul_right _ ht), fun v ↦ (h.load_le v).trans (Nat.mul_le_mul_right _ ht)⟩

/-- Combine independent budgets. Their reservation sets need not be disjoint. -/
theorem union [DecidableEq (Sym2 V)] (h : RouterState r s U) (h' : RouterState r t U') :
    RouterState r (s + t) (U ∪ U') := by
  classical
  constructor
  · rw [Nat.add_mul]
    exact (card_union_le ..).trans (Nat.add_le_add h.card_le h'.card_le)
  · intro v
    rw [usedNeighbors_union, Nat.add_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (h.load_le v) (h'.load_le v))

theorem of_card_and_incidence [∀ v : V, DecidablePred (fun e : Sym2 V ↦ v ∈ e)]
    (hcard : U.card ≤ t * r^1084) (hinc : ∀ v : V, (U.filter fun e ↦ v ∈ e).card ≤ t * r^710) :
    RouterState r t U :=
  ⟨hcard, fun v ↦ (card_usedNeighbors_eq_card_filter U v).le.trans (hinc v)⟩

theorem incidence_le (h : RouterState r t U) (v : V) [DecidablePred (fun e : Sym2 V ↦ v ∈ e)] :
    (U.filter fun e ↦ v ∈ e).card ≤ t * r^710 :=
  (card_usedNeighbors_eq_card_filter U v).ge.trans (h.load_le v)

set_option exponentiation.threshold 1100 in
/-- Book a port system in one stage. Here `m` can be the graph order or just the
cardinality of the selected set. -/
theorem of_ports_of_load {m : ℕ} (hr : 64 ≤ r) (hm : m ≤ r^1001) (hcard : U.card ≤ 3 * m)
    (hload : ∀ v : V, (usedNeighbors univ U v).card ≤ r^110) : RouterState r 1 U := by
  constructor
  · rw [Nat.one_mul]
    calc
      _ ≤ 3 * m := hcard
      _ ≤ r * r^1001 := Nat.mul_le_mul (by omega) hm
      _ = r^1002 := (pow_succ' r 1001).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 1002 ≤ 1084)
  · intro v
    rw [Nat.one_mul]
    exact (hload v).trans (Nat.pow_le_pow_right (by omega) (by decide : 110 ≤ 710))

theorem of_ports [∀ v : V, DecidablePred (fun e : Sym2 V ↦ v ∈ e)] {m : ℕ} (hr : 64 ≤ r)
    (hm : m ≤ r^1001) (hcard : U.card ≤ 3 * m) (hinc : ∀ v : V, (U.filter fun e ↦ v ∈ e).card ≤ r^110) :
    RouterState r 1 U :=
  of_ports_of_load hr hm hcard fun v ↦ (card_usedNeighbors_eq_card_filter U v).le.trans (hinc v)

/-- Raw neighbor-filter interface for `PortSystem.card_reserved_neighbors_le univ`.
The source ports have load at most three and the targets have load at most `b`. -/
theorem of_port_neighbors [∀ v : V, DecidablePred (fun w : V ↦ s(v,w) ∈ U)] {m b : ℕ}
    (hr : 64 ≤ r) (hm : m ≤ r^1001) (hb : b ≤ r^110) (hcard : U.card ≤ 3 * m)
    (hN : ∀ v : V, (univ.filter fun w ↦ s(v,w) ∈ U).card ≤ max 3 b) : RouterState r 1 U := by
  apply of_ports_of_load hr hm hcard
  intro v
  rw [usedNeighbors_eq_filter]
  exact (hN v).trans (max_le ((show 3 ≤ r by omega).trans (Nat.le_self_pow (by decide) r)) hb)

end RouterState

namespace BatchRoutes

private theorem support_cases {V : Type*} {G : SimpleGraph V} {u v z : V} (q : G.Walk u v)
    (hz : z ∈ q.support) : z = u ∨ z = v ∨ z ∈ q.support.tail.dropLast := by
  cases q with
  | nil => exact .inl (by simpa using hz)
  | cons _ q =>
    rcases List.mem_cons.mp hz with hu | ht
    · exact .inl hu
    · rw [← q.dropLast_support_concat] at ht
      rcases List.mem_append.mp ht with hi | hv
      · exact .inr (.inr hi)
      · exact .inr (.inl (by simpa using hv))

variable {I V K : Type*} [Fintype I] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r t : ℕ} {R W : I → Finset V} {U : Finset (Sym2 V)} {x y : I → V}
    {p : (j : I) → G.Walk (x j) (y j)} (h : BatchRoutes r t R W U p)
include h

theorem simple (j : I) : (p j).IsPath := h.isPath j

/-- A vertex of the route is an endpoint or an allowed transit, including for a nil route. -/
theorem support (j : I) {z : V} (hz : z ∈ (p j).support) :
    z ∈ insert (x j) (insert (y j) (R j \ W j)) := by
  simp only [mem_insert]
  exact (support_cases _ hz).imp id (Or.imp id (h.interior j z))

theorem support_subset (j : I) :
    (p j).support.toFinset ⊆ insert (x j) (insert (y j) (R j \ W j)) :=
  fun _ hz ↦ h.support j (List.mem_toFinset.mp hz)

theorem verts (j : I) : (p j).toSubgraph.verts ⊆
    (↑(insert (x j) (insert (y j) (R j \ W j))) : Set V) :=
  fun _ hz ↦ h.support j ((p j).mem_verts_toSubgraph.mp hz)

theorem direct_notMem (j : I) : s(x j, y j) ∉ (p j).edges.toFinset :=
  (disjoint_insert_right.mp (h.avoid j)).1

theorem vertex_of_edge (j : I) {e : Sym2 V} (he : e ∈ (p j).edges.toFinset) {z : V} (hz : z ∈ e) :
    z ∈ insert (x j) (insert (y j) (R j \ W j)) :=
  h.support j ((p j).mem_support_of_mem_edges (List.mem_toFinset.mp he) hz)

/-- At either port, the other end must be an allowed transit even if the port itself
also belongs to the reservoir. A loop is impossible and the direct pair is reserved. -/
theorem other_mem_of_endpoint (j : I) {a b : V} (ha : a = x j ∨ a = y j)
    (he : s(a,b) ∈ (p j).edges.toFinset) : b ∈ R j \ W j := by
  by_contra hn
  have hb : b = x j ∨ b = y j := by
    simpa only [mem_insert, hn, or_false] using h.vertex_of_edge j he (Sym2.mem_mk_right a b)
  have hne := ((p j).adj_of_mem_edges (List.mem_toFinset.mp he)).ne
  have hab : s(a,b) = s(x j, y j) := Sym2.eq_iff.mpr (by grind)
  exact h.direct_notMem j (hab ▸ he)

/-- In any given orientation of a route edge, at least one of its ends is a transit. -/
theorem one_end_mem (j : I) {a b : V} (he : s(a,b) ∈ (p j).edges.toFinset) :
    a ∈ R j \ W j ∨ b ∈ R j \ W j := by
  by_cases ha : a ∈ R j \ W j
  · exact .inl ha
  · exact .inr (h.other_mem_of_endpoint j (by
      simpa only [mem_insert, ha, or_false] using h.vertex_of_edge j he (Sym2.mem_mk_left a b)) he)

/-- Orient a route edge with an allowed reservoir vertex first. -/
theorem edge_form (j : I) {e : Sym2 V} (he : e ∈ (p j).edges.toFinset) :
    ∃ a ∈ R j \ W j, ∃ b ∈ insert (x j) (insert (y j) (R j \ W j)), e = s(a,b) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rcases h.one_end_mem j he with ha | hb
    · exact ⟨a, ha, b, h.vertex_of_edge j he (Sym2.mem_mk_right a b), rfl⟩
    · exact ⟨b, hb, a, h.vertex_of_edge j he (Sym2.mem_mk_left a b), Sym2.eq_swap⟩

theorem edge_form_of_mem_edges (j : I) {e : Sym2 V} (he : e ∈ (p j).edges) :
    ∃ a ∈ R j \ W j, ∃ b ∈ insert (x j) (insert (y j) (R j \ W j)), e = s(a,b) :=
  h.edge_form j (List.mem_toFinset.mpr he)

/-- Forget the forbidden set and pass to a raw reservoir containing the job's core slice. -/
theorem edge_form_of_subset (j : I) {B : Finset V} (hRB : R j ⊆ B) {e : Sym2 V}
    (he : e ∈ (p j).edges.toFinset) : ∃ a ∈ B, ∃ b ∈ insert (x j) (insert (y j) B), e = s(a,b) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h.edge_form j he
  have hsub : R j \ W j ⊆ B := sdiff_subset.trans hRB
  exact ⟨a, hsub ha, b, insert_subset_insert _ (insert_subset_insert _ hsub) hb, hab⟩

theorem label_of_mem_support (j : I) (lab : V → K) (hxy : lab (x j) = lab (y j))
    (hR : ∀ z ∈ R j, lab z = lab (x j)) {z : V} (hz : z ∈ (p j).support) : lab z = lab (x j) := by
  have hv := h.support j hz
  simp only [mem_insert] at hv
  rcases hv with rfl | rfl | hi
  · rfl
  · exact hxy.symm
  · exact hR _ (mem_sdiff.mp hi).1

theorem label_of_mem_edge (j : I) (lab : V → K) (hxy : lab (x j) = lab (y j))
    (hR : ∀ z ∈ R j, lab z = lab (x j)) {e : Sym2 V} (he : e ∈ (p j).edges.toFinset)
    {z : V} (hz : z ∈ e) : lab z = lab (x j) :=
  h.label_of_mem_support j lab hxy hR ((p j).mem_support_of_mem_edges (List.mem_toFinset.mp he) hz)

theorem same_label_of_edge (j : I) (lab : V → K) (hxy : lab (x j) = lab (y j))
    (hR : ∀ z ∈ R j, lab z = lab (x j)) {a b : V} (he : s(a,b) ∈ (p j).edges.toFinset) :
    lab a = lab b := (h.label_of_mem_edge j lab hxy hR he (Sym2.mem_mk_left a b)).trans
      (h.label_of_mem_edge j lab hxy hR he (Sym2.mem_mk_right a b)).symm

theorem edge_form_labeled (j : I) (lab : V → K) (hxy : lab (x j) = lab (y j))
    (hR : ∀ z ∈ R j, lab z = lab (x j)) {e : Sym2 V} (he : e ∈ (p j).edges.toFinset) :
    ∃ a ∈ R j \ W j, ∃ b ∈ insert (x j) (insert (y j) (R j \ W j)),
      e = s(a,b) ∧ lab a = lab (x j) ∧ lab b = lab (x j) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h.edge_form j he
  exact ⟨a, ha, b, hb, rfl, hR _ (mem_sdiff.mp ha).1,
    h.label_of_mem_edge j lab hxy hR he (Sym2.mem_mk_right a b)⟩

theorem map_label_of_edge (j : I) (lab : V → K) (hxy : lab (x j) = lab (y j))
    (hR : ∀ z ∈ R j, lab z = lab (x j)) {e : Sym2 V} (he : e ∈ (p j).edges.toFinset) :
    Sym2.map lab e = s(lab (x j), lab (x j)) := by
  obtain ⟨a, _, b, _, rfl, ha, hb⟩ := h.edge_form_labeled j lab hxy hR he
  rw [Sym2.map_mk, ha, hb]

/-- For `R j = s.label (x j) ∩ B`, pass `Subset.rfl`. Only the transit needs
actual core membership; an augmented endpoint need not belong to that core. -/
theorem edge_form_in_core (j : I) {F B : Finset V} (s : Setup G F r)
    (hR : R j ⊆ s.label (x j) ∩ B) (hn : x j ∉ s.low) (hxy : s.label (x j) = s.label (y j))
    {e : Sym2 V} (he : e ∈ (p j).edges.toFinset) :
    ∃ a ∈ B \ W j, ∃ b ∈ insert (x j) (insert (y j) (B \ W j)),
      e = s(a,b) ∧ s.label a = s.label (x j) ∧ s.label b = s.label (x j) := by
  have hlabel : ∀ z ∈ R j, s.label z = s.label (x j) := fun _ hz ↦
    s.label_of_mem (s.label_mem_iff.mpr hn) (mem_inter.mp (hR hz)).1
  have hsub : R j \ W j ⊆ B \ W j := sdiff_subset_sdiff_left _ (hR.trans inter_subset_right)
  obtain ⟨a, ha, b, hb, hends⟩ := h.edge_form_labeled j s.label hxy hlabel he
  exact ⟨a, hsub ha, b, insert_subset_insert _ (insert_subset_insert _ hsub) hb, hends⟩

/-- Separate an external pool by its geometric footprint, without charging it to `U`. -/
theorem route_disjoint_of_footprint (j : I) {E : Finset (Sym2 V)}
    (hE : ∀ a ∈ R j \ W j, ∀ b ∈ insert (x j) (insert (y j) (R j \ W j)), s(a,b) ∉ E) :
    Disjoint (p j).edges.toFinset E := by
  refine disjoint_left.mpr fun e he ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := h.edge_form j he
  exact hE a ha b hb

/-- Cross-label reservations need not be in the state when routing inside a label. -/
theorem route_disjoint_of_cross_labels (j : I) (lab : V → K) (hxy : lab (x j) = lab (y j))
    (hR : ∀ z ∈ R j, lab z = lab (x j)) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬(Sym2.map lab e).IsDiag) : Disjoint (p j).edges.toFinset E := by
  refine disjoint_left.mpr fun e he heE ↦ hE e heE ?_
  rw [h.map_label_of_edge j lab hxy hR he, Sym2.mk_isDiag_iff]

/-- Old reservations are avoided by every new route, regardless of whether `U` is empty. -/
theorem route_disjoint (j : I) : Disjoint (p j).edges.toFinset U :=
  (disjoint_insert_right.mp (h.avoid j)).2

theorem union_routes_disjoint : Disjoint (univ.biUnion fun j ↦ (p j).edges.toFinset) U :=
  (disjoint_biUnion_left ..).mpr fun j _ ↦ h.route_disjoint j

/-- Grouping the jobs, for example by primary path, preserves edge disjointness. -/
theorem disjoint_subfamilies {A B : Finset I} (hAB : Disjoint A B) :
    Disjoint (A.biUnion fun j ↦ (p j).edges.toFinset) (B.biUnion fun j ↦ (p j).edges.toFinset) := by
  refine (disjoint_biUnion_left ..).mpr fun i hi ↦ (disjoint_biUnion_right ..).mpr fun j hj ↦ ?_
  exact h.pairwise_disjoint i j fun heq ↦ disjoint_left.mp hAB hi (heq ▸ hj)

theorem routes_state : RouterState r (t+1) (univ.biUnion fun j ↦ (p j).edges.toFinset) :=
  h.state.mono subset_union_right

/-- Forget any part of the old reservation set while retaining the same paths and stage. -/
theorem mono_reservations {U' : Finset (Sym2 V)} (hsub : U' ⊆ U) : BatchRoutes r t R W U' p where
  isPath := h.isPath
  length_le := h.length_le
  interior := h.interior
  avoid j := (h.avoid j).mono_right (insert_subset_insert _ hsub)
  pairwise_disjoint := h.pairwise_disjoint
  state := h.state.mono (union_subset_union_left hsub)

end BatchRoutes

end EG.High
