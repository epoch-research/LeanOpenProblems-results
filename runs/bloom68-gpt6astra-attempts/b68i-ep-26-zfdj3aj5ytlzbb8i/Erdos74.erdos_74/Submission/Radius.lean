import FormalConjecturesUtil

/-!
# Radius compression: admission-free certificate infrastructure

The quantitative edge-fault radius lemma is deliberately not asserted here.
This file develops the bounded-rank selection argument and odd-walk certificates.
It proves compression from a bounded-walk avoidance oracle to an actual finite
subgraph of exact edge-bipartization number, as well as the no-fault radius
bound and two forest estimates. The bounded-height spanning-tree construction
and the quantitative path-segmentation lemma are not asserted here.

The only import is the general utility library. No conjecture specification or
problem theorem is used.
-/

namespace Erdos74Radius

open Finset SimpleGraph

/-- Number of certificates selected by the branching argument. -/
def certificateBound (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 1 + L * certificateBound L t

lemma certificateBound_eq_sum (L t : ℕ) :
    certificateBound L t = ∑ i ∈ Finset.range t, L ^ i := by
  induction t with
  | zero => simp [certificateBound]
  | succ t ih =>
      rw [certificateBound, ih, Finset.sum_range_succ']
      simp only [pow_succ, pow_zero]
      rw [← Finset.sum_mul]
      ring

lemma certificate_vertex_bound (L t : ℕ) (hL : 2 ≤ L) :
    L * certificateBound L t < 2 * L ^ t := by
  have h : L * certificateBound L t + 2 ≤ 2 * L ^ t := by
    induction t with
    | zero => simp [certificateBound]
    | succ t ih =>
        simp only [certificateBound, pow_succ]
        have hi := Nat.mul_le_mul_left L ih
        nlinarith
  omega

/-- A bounded-rank family with no transversal of size less than `t` has a small
finite subfamily with the same property. Certificate labels need not be finite. -/
theorem finite_avoidance_certificate {α ι : Type*} (E : ι → Finset α)
    (P : ι → Prop) (L t : ℕ)
    (hsize : ∀ i, P i → (E i).card ≤ L)
    (havoid : ∀ D : Finset α, D.card < t → ∃ i, P i ∧ Disjoint (E i) D) :
    ∃ F : Finset ι, (∀ i ∈ F, P i) ∧ F.card ≤ certificateBound L t ∧
      ∀ D : Finset α, D.card < t → ∃ i ∈ F, Disjoint (E i) D := by
  classical
  induction t generalizing P with
  | zero =>
      refine ⟨∅, by simp, by simp [certificateBound], ?_⟩
      intro D hD
      omega
  | succ t ih =>
      obtain ⟨i, hi, _⟩ := havoid ∅ (by simp)
      have hbranch (e : {a // a ∈ E i}) :
          ∃ F : Finset ι, (∀ j ∈ F, P j ∧ e.val ∉ E j) ∧
            F.card ≤ certificateBound L t ∧
            ∀ D : Finset α, D.card < t → ∃ j ∈ F, Disjoint (E j) D := by
        apply ih (fun j => P j ∧ e.val ∉ E j)
        · exact fun j hj => hsize j hj.1
        · intro D hD
          have hcard : (insert e.val D).card < t + 1 := by
            have := Finset.card_insert_le e.val D
            omega
          obtain ⟨j, hj, hdis⟩ := havoid (insert e.val D) hcard
          refine ⟨j, ⟨hj, ?_⟩, hdis.mono_right (Finset.subset_insert _ _)⟩
          intro hej
          exact Finset.disjoint_left.mp hdis hej (Finset.mem_insert_self _ _)
      choose F hFP hFc hFa using hbranch
      let U : Finset ι := (E i).attach.biUnion F
      refine ⟨insert i U, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hj
          exact (hFP e j he).1
      · have hU : U.card ≤ (E i).card * certificateBound L t := by
          simpa [U] using Finset.card_biUnion_le_card_mul (E i).attach F
            (certificateBound L t) (fun e _ => hFc e)
        have hmul := Nat.mul_le_mul_right (certificateBound L t) (hsize i hi)
        have hins := Finset.card_insert_le i U
        simp only [certificateBound]
        omega
      · intro D hD
        by_cases hdis : Disjoint (E i) D
        · exact ⟨i, Finset.mem_insert_self _ _, hdis⟩
        · obtain ⟨e, hei, heD⟩ := Finset.not_disjoint_iff.mp hdis
          let e' : {a // a ∈ E i} := ⟨e, hei⟩
          have hcard : (D.erase e).card < t := by
            have hpos : 0 < D.card := Finset.card_pos.mpr ⟨e, heD⟩
            rw [Finset.card_erase_of_mem heD]
            omega
          obtain ⟨j, hj, hjdis⟩ := hFa e' (D.erase e) hcard
          refine ⟨j, Finset.mem_insert_of_mem ?_, ?_⟩
          · exact Finset.mem_biUnion.mpr ⟨e', Finset.mem_attach _ _, hj⟩
          · apply Finset.disjoint_left.mpr
            intro a ha haD
            have hae : a ≠ e := by
              rintro rfl
              exact (hFP e' j hj).2 ha
            exact Finset.disjoint_left.mp hjdis ha (Finset.mem_erase.mpr ⟨hae, haD⟩)

/-- Mathlib's closed-walk characterization avoids extracting simple cycles. -/
lemma not_colorable_two_iff_odd_closedWalk {V : Type*} (G : SimpleGraph V) :
    ¬ G.Colorable 2 ↔ ∃ v, ∃ p : G.Walk v v, Odd p.length := by
  rw [SimpleGraph.two_colorable_iff_forall_loop_even]
  simp only [not_forall, Nat.not_even_iff_odd]

lemma odd_closedWalk_not_colorable_two {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (ho : Odd p.length) : ¬ G.Colorable 2 :=
  (not_colorable_two_iff_odd_closedWalk G).mpr ⟨v, p, ho⟩

/-- A nonempty closed walk uses at most its length many distinct vertices,
not length plus one. -/
lemma closedWalk_card_support_le_length {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v : V} (p : G.Walk v v) (hp : ¬ p.Nil) :
    p.support.toFinset.card ≤ p.length := by
  have hv : v ∈ p.support.tail := p.end_mem_tail_support hp
  calc
    p.support.toFinset.card = p.support.tail.toFinset.card := by
      conv_lhs => rw [← p.cons_tail_support]
      simp only [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hv)]
    _ ≤ p.support.tail.length := List.toFinset_card_le _
    _ = p.length := by simp

/-- The no-fault radius lemma needs only shortest walks and distance-parity
coloring, rather than a BFS spanning tree. -/
theorem exists_short_odd_closedWalk {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) (R : ℕ) (hrad : ∀ v, G.dist r v ≤ R)
    (hnb : ¬ G.Colorable 2) :
    ∃ v, ∃ p : G.Walk v v, Odd p.length ∧ p.length ≤ 2 * R + 1 := by
  classical
  let c : V → Fin 2 := fun v => ⟨G.dist r v % 2, Nat.mod_lt _ (by decide)⟩
  have hbad : ∃ u v, G.Adj u v ∧ c u = c v := by
    by_contra! h
    exact hnb ⟨SimpleGraph.Coloring.mk c (fun {u v} hadj => h u v hadj)⟩
  obtain ⟨u, v, hadj, hcol⟩ := hbad
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r u
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist r v
  refine ⟨r, (p.concat hadj).append q.reverse, ?_, ?_⟩
  · have heq : G.dist r u % 2 = G.dist r v % 2 := congrArg Fin.val hcol
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse, hp, hq, Nat.odd_iff]
    omega
  · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse, hp, hq]
    have := hrad u
    have := hrad v
    omega

/-- Version using Mathlib's extended-natural radius. -/
theorem exists_short_odd_closedWalk_of_radius_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (R : ℕ) (hrad : G.radius ≤ (R : ℕ∞))
    (hnb : ¬ G.Colorable 2) :
    ∃ v, ∃ p : G.Walk v v, Odd p.length ∧ p.length ≤ 2 * R + 1 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨r, hr⟩ := G.exists_eccent_eq_radius
  apply exists_short_odd_closedWalk hconn r R ?_ hnb
  intro v
  have hd : G.edist r v ≤ (R : ℕ∞) :=
    SimpleGraph.edist_le_eccent.trans (hr.trans_le hrad)
  rw [← (hconn r v).coe_dist_eq_edist] at hd
  exact_mod_cast hd

/-- A bipartite spanning subgraph that joins adjacent vertices by short walks
already supplies short odd-walk witnesses for non-bipartiteness. Applying this
to a forest avoids any signed quotient or cycle API. -/
theorem exists_short_odd_closedWalk_of_bipartite_spanning {V : Type*}
    {F G : SimpleGraph V} {L : ℕ} (hFG : F ≤ G) (hF : F.Colorable 2)
    (hpaths : ∀ u v, G.Adj u v → ∃ p : F.Walk u v, p.length + 1 ≤ L)
    (hnb : ¬ G.Colorable 2) :
    ∃ v, ∃ p : G.Walk v v, Odd p.length ∧ p.length ≤ L := by
  classical
  let c : F.Coloring Bool := F.recolorOfEquiv finTwoEquiv hF.some
  have hbad : ∃ u v, G.Adj u v ∧ c u = c v := by
    by_contra! h
    let cg : G.Coloring Bool :=
      SimpleGraph.Coloring.mk (fun v => c v) (fun {u v} hadj => h u v hadj)
    exact hnb ⟨G.recolorOfEquiv finTwoEquiv.symm cg⟩
  obtain ⟨u, v, hadj, hcol⟩ := hbad
  obtain ⟨p, hp⟩ := hpaths u v hadj
  have heven : Even p.length := (c.even_length_iff_congr p).mpr (by rw [hcol])
  refine ⟨u, (p.mapLe hFG).concat hadj.symm, ?_, ?_⟩
  · simpa only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_mapLe]
      using heven.add_one
  · simpa only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_mapLe] using hp

/-- Every simple path in a tree of height at most `R` has length at most `2R`. -/
lemma tree_path_length_le {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) (R : ℕ) (hR : ∀ v, T.dist r v ≤ R) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) : p.length ≤ 2 * R := by
  obtain ⟨q, hq, hqdist⟩ := hT.connected.exists_path_of_dist u v
  have hpq : p = q := congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)
  rw [hpq, hqdist]
  have htri : T.dist u v ≤ T.dist u r + T.dist r v := hT.connected.dist_triangle
  rw [SimpleGraph.dist_comm (u := u) (v := r)] at htri
  have := hR u
  have := hR v
  omega

/-- Any acyclic extension of the faulted tree adds at most as many edges as
were deleted. Together with the preceding path bound, this replaces counting
connected components or constructing a signed quotient. -/
lemma forest_extra_edges_le_faults {V : Type*} [Fintype V] [DecidableEq V]
    {F T G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel T.Adj]
    (hG : G.Connected) (hFG : F ≤ G) (hF : F.IsAcyclic) (hT : T.IsTree)
    (D : Finset (Sym2 V)) (hTF : T.deleteEdges D ≤ F) :
    (F.edgeFinset \ (T.deleteEdges D).edgeFinset).card ≤ D.card := by
  classical
  obtain ⟨K, hFK, _, hK⟩ := hG.exists_isTree_le_of_le_of_isAcyclic hFG hF
  have hcardF : F.edgeFinset.card ≤ T.edgeFinset.card := by
    have hfcard := Finset.card_le_card (SimpleGraph.edgeFinset_mono hFK)
    have hKcard := hK.card_edgeFinset
    have hTcard := hT.card_edgeFinset
    omega
  have hTFedges := SimpleGraph.edgeFinset_mono hTF
  have hsplit := Finset.card_sdiff_add_card_eq_card hTFedges
  have hDsplit := Finset.card_sdiff_add_card_inter T.edgeFinset D
  rw [← SimpleGraph.edgeFinset_deleteEdges D] at hDsplit
  have hinner : (T.edgeFinset ∩ D).card ≤ D.card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- A short certificate carries the original walk, including its ambient graph. -/
structure BoundedOddWalk {V : Type*} (G : SimpleGraph V) (L : ℕ) where
  base : V
  walk : G.Walk base base
  odd_length : Odd walk.length
  length_le : walk.length ≤ L

namespace BoundedOddWalk

variable {V : Type*} {G : SimpleGraph V} {L : ℕ}

noncomputable def edges (c : BoundedOddWalk G L) : Finset (Sym2 V) := by
  classical
  exact c.walk.edges.toFinset

noncomputable def verts (c : BoundedOddWalk G L) : Finset V := by
  classical
  exact c.walk.support.toFinset

lemma card_edges_le (c : BoundedOddWalk G L) : c.edges.card ≤ L := by
  classical
  exact (List.toFinset_card_le c.walk.edges).trans (by simpa using c.length_le)

lemma card_verts_le (c : BoundedOddWalk G L) : c.verts.card ≤ L := by
  classical
  have hn : ¬ c.walk.Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length]
    have hodd := Nat.odd_iff.mp c.odd_length
    omega
  exact (closedWalk_card_support_le_length c.walk hn).trans c.length_le

end BoundedOddWalk

/-- Robustness against deleting fewer than `t` edges, without introducing a
minimum-cardinality invariant or requiring the deleted edges to be edges of `G`. -/
def EdgeRobust {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ D : Finset (Sym2 V), D.card < t → ¬ (G.deleteEdges D).Colorable 2

/-- Every small edge-deletion set is avoided by a short odd closed walk. -/
def ShortOddRobust {V : Type*} (G : SimpleGraph V) (L t : ℕ) : Prop :=
  ∀ D : Finset (Sym2 V), D.card < t →
    ∃ c : BoundedOddWalk G L, Disjoint c.edges D

lemma shortOddRobust_iff_deleted_walks {V : Type*} {G : SimpleGraph V} {L t : ℕ} :
    ShortOddRobust G L t ↔
      ∀ D : Finset (Sym2 V), D.card < t →
        ∃ v, ∃ p : (G.deleteEdges D).Walk v v, Odd p.length ∧ p.length ≤ L := by
  classical
  constructor
  · intro h D hD
    obtain ⟨c, hc⟩ := h D hD
    have havoid : ∀ e ∈ c.walk.edges, e ∉ (D : Set (Sym2 V)) := by
      intro e he heD
      exact Finset.disjoint_left.mp hc (List.mem_toFinset.mpr he) heD
    refine ⟨c.base, c.walk.toDeleteEdges D havoid, ?_, ?_⟩
    · simpa using c.odd_length
    · simpa using c.length_le
  · intro h D hD
    obtain ⟨v, p, ho, hl⟩ := h D hD
    let c : BoundedOddWalk G L :=
      ⟨v, p.mapLe (G.deleteEdges_le D), by simpa using ho, by simpa using hl⟩
    refine ⟨c, Finset.disjoint_left.mpr ?_⟩
    intro e he heD
    have hem : e ∈ p.edges := by
      simpa [c, BoundedOddWalk.edges, SimpleGraph.Walk.edges_mapLe_eq_edges] using he
    have hmem := p.edges_subset_edgeSet hem
    rw [SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 heD

lemma ShortOddRobust.edgeRobust {V : Type*} {G : SimpleGraph V} {L t : ℕ}
    (h : ShortOddRobust G L t) : EdgeRobust G t := by
  intro D hD
  obtain ⟨v, p, ho, _⟩ := shortOddRobust_iff_deleted_walks.mp h D hD
  exact odd_closedWalk_not_colorable_two p ho

/-- Compress a short-walk avoidance oracle to at most the geometric-sum number
of actual walks; their union uses at most `L * certificateBound L t` vertices. -/
theorem finite_shortOdd_certificate {V : Type*} [DecidableEq V] {G : SimpleGraph V} {L t : ℕ}
    (h : ShortOddRobust G L t) :
    ∃ F : Finset (BoundedOddWalk G L), F.card ≤ certificateBound L t ∧
      (F.biUnion BoundedOddWalk.verts).card ≤ L * certificateBound L t ∧
      ∀ D : Finset (Sym2 V), D.card < t →
        ∃ c ∈ F, Disjoint c.edges D := by
  classical
  obtain ⟨F, _, hcard, havoid⟩ := finite_avoidance_certificate
    (fun c : BoundedOddWalk G L => c.edges) (fun _ => True) L t
    (fun c _ => c.card_edges_le)
    (fun D hD => by obtain ⟨c, hc⟩ := h D hD; exact ⟨c, trivial, hc⟩)
  refine ⟨F, hcard, ?_, havoid⟩
  calc
    (F.biUnion BoundedOddWalk.verts).card ≤ F.card * L :=
      Finset.card_biUnion_le_card_mul F _ L (fun c _ => c.card_verts_le)
    _ ≤ certificateBound L t * L := Nat.mul_le_mul_right L hcard
    _ = L * certificateBound L t := Nat.mul_comm _ _

set_option backward.isDefEq.respectTransparency false in
/-- The compressed vertices induce an actual subgraph with the same edge
robustness. This statement does not merely preserve a minor or a quotient. -/
theorem shortOddRobust_induced_witness {V : Type*} {G : SimpleGraph V} {L t : ℕ}
    (h : ShortOddRobust G L t) :
    ∃ S : Finset V, S.card ≤ L * certificateBound L t ∧
      EdgeRobust (G.induce (S : Set V)) t := by
  classical
  obtain ⟨F, _, hcard, havoid⟩ := finite_shortOdd_certificate h
  let S : Finset V := F.biUnion BoundedOddWalk.verts
  refine ⟨S, hcard, ?_⟩
  intro D hD
  let f : ↥(S : Set V) → V := Subtype.val
  let D' : Finset (Sym2 V) := D.image (Sym2.map f)
  have hD' : D'.card < t := (Finset.card_image_le).trans_lt hD
  obtain ⟨c, hcF, hcD⟩ := havoid D' hD'
  have hsupport : ∀ x ∈ c.walk.support, x ∈ (S : Set V) := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨c, hcF, List.mem_toFinset.mpr hx⟩
  let w := c.walk.induce (S : Set V) hsupport
  have hwmap : w.map (SimpleGraph.Embedding.induce (S : Set V)).toHom = c.walk :=
    c.walk.map_induce hsupport
  have hwlen : w.length = c.walk.length := by
    simpa only [SimpleGraph.Walk.length_map] using congrArg SimpleGraph.Walk.length hwmap
  have hwedges : ∀ e ∈ w.edges, e ∉ (D : Set (Sym2 ↥(S : Set V))) := by
    intro e he heD
    have hem : Sym2.map f e ∈ c.walk.edges := by
      have hm : Sym2.map f e ∈ (w.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).edges := by
        rw [SimpleGraph.Walk.edges_map]
        exact List.mem_map.mpr ⟨e, he, rfl⟩
      simpa only [hwmap] using hm
    have heD' : Sym2.map f e ∈ D' := Finset.mem_image_of_mem _ heD
    exact Finset.disjoint_left.mp hcD (List.mem_toFinset.mpr hem) heD'
  apply odd_closedWalk_not_colorable_two (w.toDeleteEdges D hwedges)
  simpa only [SimpleGraph.Walk.length_transfer, hwlen] using c.odd_length

/-- The useful graph-size conclusion of bounded-rank compression. -/
theorem shortOddRobust_induced_witness_lt {V : Type*} {G : SimpleGraph V} {L t : ℕ}
    (hL : 2 ≤ L) (h : ShortOddRobust G L t) :
    ∃ S : Finset V, S.card < 2 * L ^ t ∧ EdgeRobust (G.induce (S : Set V)) t := by
  obtain ⟨S, hS, hrob⟩ := shortOddRobust_induced_witness h
  exact ⟨S, hS.trans_lt (certificate_vertex_bound L t hL), hrob⟩

/-- An explicit exact edge-bipartization specification, independent of any
numerical definition of the minimum. -/
def ExactEdgeBipartization {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  EdgeRobust G t ∧ ∃ D : Finset (Sym2 V),
    (D : Set (Sym2 V)) ⊆ G.edgeSet ∧ D.card = t ∧ (G.deleteEdges D).Colorable 2

/-- Edge-minimizing a robust finite graph gives exact frustration `t`.
This avoids separately developing a one-edge Lipschitz lemma for a minimum. -/
theorem EdgeRobust.exists_exact_subgraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (ht : 0 < t) (h : EdgeRobust G t) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ExactEdgeBipartization H t := by
  classical
  let A : Set (SimpleGraph V) := {H | H ≤ G ∧ EdgeRobust H t}
  obtain ⟨H, hmin⟩ := (Set.toFinite A).exists_minimal (show A.Nonempty from ⟨G, le_rfl, h⟩)
  have hH : H ≤ G ∧ EdgeRobust H t := hmin.prop
  have hnb : ¬ H.Colorable 2 := by
    simpa using hH.2 ∅ (by simpa using ht)
  have hne : H ≠ ⊥ := by
    intro heq
    apply hnb
    rw [heq]
    exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by simp)⟩
  obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  let e : Sym2 V := s(u, v)
  have hlt : H.deleteEdges {e} < H := by
    refine lt_of_le_of_ne (H.deleteEdges_le {e}) ?_
    intro heq
    have hadj : (H.deleteEdges {e}).Adj u v := by rw [heq]; exact huv
    simp [e] at hadj
  have hnot : ¬ EdgeRobust (H.deleteEdges {e}) t := by
    intro hrob
    exact hmin.not_prop_of_lt hlt ⟨(H.deleteEdges_le {e}).trans hH.1, hrob⟩
  simp only [EdgeRobust, not_forall, not_not] at hnot
  obtain ⟨D, hD, hcol⟩ := hnot
  have hiCol : (H.deleteEdges (insert e D : Finset (Sym2 V))).Colorable 2 := by
    simpa only [SimpleGraph.deleteEdges_deleteEdges, Finset.coe_insert, Set.singleton_union] using hcol
  let U : Finset (Sym2 V) := (insert e D).filter (fun a => a ∈ H.edgeSet)
  have hUset : (U : Set (Sym2 V)) =
      ((insert e D : Finset (Sym2 V)) : Set (Sym2 V)) ∩ H.edgeSet := by
    ext a
    simp [U]
  have hUcol : (H.deleteEdges U).Colorable 2 := by
    rw [hUset, ← SimpleGraph.deleteEdges_eq_inter_edgeSet]
    exact hiCol
  have hUc : U.card ≤ t := by
    have hf := Finset.card_filter_le (insert e D) (fun a => a ∈ H.edgeSet)
    have hi := Finset.card_insert_le e D
    dsimp [U]
    omega
  have hUt : t ≤ U.card := by
    by_contra! hlt
    exact hH.2 U hlt hUcol
  refine ⟨H, hH.1, hH.2, U, ?_, Nat.le_antisymm hUc hUt, hUcol⟩
  intro a ha
  exact (Finset.mem_filter.mp ha).2

/-- Bounded odd-walk robustness produces an actual bounded-order subgraph
with exact edge-bipartization number, with no simple-cycle extraction. -/
theorem shortOddRobust_exact_witness {V : Type*} {G : SimpleGraph V} {L t : ℕ}
    (hL : 2 ≤ L) (ht : 0 < t) (h : ShortOddRobust G L t) :
    ∃ S : Finset V, S.card < 2 * L ^ t ∧
      ∃ H : SimpleGraph ↥(S : Set V), H ≤ G.induce (S : Set V) ∧
        ExactEdgeBipartization H t := by
  obtain ⟨S, hS, hrob⟩ := shortOddRobust_induced_witness_lt hL h
  obtain ⟨H, hH, hexact⟩ := hrob.exists_exact_subgraph ht
  exact ⟨S, hS, H, hH, hexact⟩

end Erdos74Radius
