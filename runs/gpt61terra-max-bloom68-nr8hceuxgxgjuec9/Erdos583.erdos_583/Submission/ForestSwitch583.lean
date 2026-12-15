import Submission.Spec
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Endpoint pairing in forests

A self-contained development of a structural special case of Erdős 583.
The central operation is to splice two edge-disjoint paths at a common endpoint.
In a forest this is always a simple path: the concatenation is a trail, and
an acyclic graph has no nonsimple trails.

The proofs below do not use either placeholder theorem in `Submission.Spec`.
-/

open SimpleGraph

namespace ForestSwitch583

variable {V : Type*} {G : SimpleGraph V}

/-- A decomposition containing only positive-length simple paths. -/
def PositiveDecomposition (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  (∀ H ∈ D, Erdos583.IsPathSubgraph H ∧ H.edgeSet.Nonempty) ∧
    IsDecomposition G D

/-- Splicing trails with disjoint edges cannot introduce a repeated vertex in a forest. -/
theorem forest_splice (hG : G.IsAcyclic) {a x b : V}
    (p : G.Walk a x) (q : G.Walk x b)
    (hp : p.IsPath) (hq : q.IsPath) (hd : Disjoint p.edgeSet q.edgeSet) :
    (p.append q).IsPath := by
  apply (hG.isPath_iff_isTrail (p.append q)).mpr
  apply (Walk.isTrail_append p q).mpr
  refine ⟨hp.isTrail, hq.isTrail, ?_⟩
  apply List.disjoint_left.mpr
  intro e heP heQ
  exact (Set.disjoint_left.mp hd) heP heQ

/-- Replace two members of any positive path decomposition by a path whose
edges are their union. This preserves the partition and strictly decreases
its cardinality. No acyclicity is needed for this bookkeeping lemma. -/
theorem replace_two_by_union {D : Finset G.Subgraph}
    (hD : PositiveDecomposition G D) {P Q R : G.Subgraph}
    (hP : P ∈ D) (hQ : Q ∈ D) (hPQ : P ≠ Q)
    (hR : Erdos583.IsPathSubgraph R) (hUnion : R.edgeSet = P.edgeSet ∪ Q.edgeSet) :
    ∃ E : Finset G.Subgraph, PositiveDecomposition G E ∧ E.card < D.card := by
  classical
  let E : Finset G.Subgraph := insert R ((D.erase P).erase Q)
  have hRpos : R.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := (hD.1 P hP).2
    exact ⟨e, by rw [hUnion]; exact Or.inl he⟩
  have hrest (H : G.Subgraph) (hH : H ∈ (D.erase P).erase Q) :
      H ∈ D ∧ H ≠ P ∧ H ≠ Q := by
    simp only [Finset.mem_erase] at hH
    exact ⟨hH.2.2, hH.2.1, hH.1⟩
  have hrest_disjoint (H : G.Subgraph) (hH : H ∈ (D.erase P).erase Q) :
      Disjoint R.edgeSet H.edgeSet := by
    obtain ⟨hHD, hHP, hHQ⟩ := hrest H hH
    rw [hUnion]
    exact Set.disjoint_union_left.mpr
      ⟨hD.2.1 hP hHD (Ne.symm hHP), hD.2.1 hQ hHD (Ne.symm hHQ)⟩
  refine ⟨E, ?_, ?_⟩
  · constructor
    · intro H hH
      simp only [E, Finset.mem_insert] at hH
      rcases hH with rfl | hH
      · exact ⟨hR, hRpos⟩
      · exact hD.1 H (hrest H hH).1
    · constructor
      · intro H hH K hK hne
        change H ∈ E at hH
        change K ∈ E at hK
        simp only [E, Finset.mem_insert] at hH hK
        rcases hH with rfl | hH <;> rcases hK with rfl | hK
        · exact (hne rfl).elim
        · exact hrest_disjoint K hK
        · exact (hrest_disjoint H hH).symm
        · exact hD.2.1 (hrest H hH).1 (hrest K hK).1 hne
      · ext e
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨H, _, he⟩
          exact H.edgeSet_subset he
        · intro he
          have he' : e ∈ ⋃ H ∈ D, H.edgeSet := hD.2.2.symm ▸ he
          simp only [Set.mem_iUnion] at he'
          obtain ⟨H, hHD, heH⟩ := he'
          by_cases hHP : H = P
          · subst H
            refine ⟨R, ?_, ?_⟩
            · simp [E]
            · rw [hUnion]; exact Or.inl heH
          · by_cases hHQ : H = Q
            · subst H
              refine ⟨R, ?_, ?_⟩
              · simp [E]
              · rw [hUnion]; exact Or.inr heH
            · refine ⟨H, ?_, heH⟩
              simp [E, hHP, hHQ, hHD]
  · have hQ' : Q ∈ D.erase P := Finset.mem_erase.mpr ⟨hPQ.symm, hQ⟩
    have hcardP := Finset.card_erase_add_one hP
    have hcardQ := Finset.card_erase_add_one hQ'
    have hins := Finset.card_insert_le R ((D.erase P).erase Q)
    change (insert R ((D.erase P).erase Q)).card < D.card
    omega

/-- Any two distinct paths in a forest decomposition that end at the same
vertex can be merged, strictly reducing the number of paths. -/
theorem merge_common_endpoint (hG : G.IsAcyclic) {D : Finset G.Subgraph}
    (hD : PositiveDecomposition G D) {P Q : G.Subgraph}
    (hP : P ∈ D) (hQ : Q ∈ D) (hPQ : P ≠ Q)
    {a b x : V} (p : G.Walk a x) (q : G.Walk b x)
    (hp : p.IsPath) (hq : q.IsPath) (hPp : P = p.toSubgraph)
    (hQq : Q = q.toSubgraph) :
    ∃ E : Finset G.Subgraph, PositiveDecomposition G E ∧ E.card < D.card := by
  have he : Disjoint p.edgeSet q.reverse.edgeSet := by
    rw [Walk.edgeSet_reverse, ← Walk.edgeSet_toSubgraph, ← Walk.edgeSet_toSubgraph,
      ← hPp, ← hQq]
    exact hD.2.1 hP hQ hPQ
  have hs : (p.append q.reverse).IsPath := forest_splice hG p q.reverse hp hq.reverse he
  apply replace_two_by_union hD hP hQ hPQ
    ⟨a, b, p.append q.reverse, hs, rfl⟩
  rw [Walk.edgeSet_toSubgraph, Walk.edgeSet_append, Walk.edgeSet_reverse,
    ← Walk.edgeSet_toSubgraph, ← Walk.edgeSet_toSubgraph, ← hPp, ← hQq]

/-- Every finite graph has a positive path decomposition (one path per edge). -/
theorem exists_positive_decomposition [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, PositiveDecomposition G D := by
  classical
  have hex (e : G.edgeSet) :
      ∃ H : G.Subgraph, Erdos583.IsPathSubgraph H ∧ H.edgeSet = {e.val} := by
    rcases e with ⟨e, he⟩
    dsimp only
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      exact ⟨G.subgraphOfAdj hadj,
        ⟨u, v, hadj.toWalk, hadj.isPath_toWalk, hadj.toSubgraph_toWalk.symm⟩,
        edgeSet_subgraphOfAdj hadj⟩
  choose P hpath hedge using hex
  let D : Finset G.Subgraph := Finset.univ.image P
  refine ⟨D, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨hpath e, ⟨e.val, by simp [hedge e]⟩⟩
  · intro H hH K hK hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hK
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : x = e.val := by simpa [hedge e] using hx
    have hy' : x = f.val := by simpa [hedge f] using hy
    have hef : e = f := Subtype.ext (hx'.symm.trans hy')
    exact hne (congrArg P hef)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      let e' : G.edgeSet := ⟨e, he⟩
      refine ⟨P e', Finset.mem_image.mpr ⟨e', Finset.mem_univ e', rfl⟩, ?_⟩
      simp [hedge e', e']

/-- Endpoint of a path subgraph, with either orientation allowed. -/
def EndAt (H : G.Subgraph) (x : V) : Prop :=
  ∃ (a : V) (p : G.Walk a x), p.IsPath ∧ H = p.toSubgraph

/-- A positive simple path has two distinct endpoints. -/
theorem positive_path_representation {H : G.Subgraph}
    (hp : Erdos583.IsPathSubgraph H) (hpos : H.edgeSet.Nonempty) :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ a ≠ b ∧ H = p.toSubgraph := by
  obtain ⟨a, b, p, hp, heq⟩ := hp
  refine ⟨a, b, p, hp, ?_, heq⟩
  intro hab
  have hn : p.Nil := hp.nil_iff_eq.mpr hab
  obtain ⟨e, he⟩ := hpos
  rw [heq, Walk.mem_edges_toSubgraph, Walk.edges_eq_nil.mpr hn] at he
  exact List.not_mem_nil he

/-- Chosen orientations and simple-walk witnesses for every member of a
positive path decomposition. -/
structure Orientation (G : SimpleGraph V) (D : Finset G.Subgraph) where
  first : ↥D → V
  last : ↥D → V
  walk : ∀ H, G.Walk (first H) (last H)
  simple : ∀ H, (walk H).IsPath
  distinct : ∀ H, first H ≠ last H
  realizes : ∀ H, H.val = (walk H).toSubgraph

/-- Map each of the two ends of each chosen path to its underlying vertex. -/
def Orientation.endpoint {D : Finset G.Subgraph} (o : Orientation G D) : ↥D × Bool → V :=
  fun t => if t.2 then o.first t.1 else o.last t.1

/-- Every positive decomposition can be oriented. -/
theorem exists_orientation {D : Finset G.Subgraph} (hD : PositiveDecomposition G D) :
    Nonempty (Orientation G D) := by
  classical
  have hrep (H : ↥D) : ∃ (a b : V) (p : G.Walk a b),
      p.IsPath ∧ a ≠ b ∧ H.val = p.toSubgraph :=
    positive_path_representation (hD.1 H.val H.property).1 (hD.1 H.val H.property).2
  choose a b p hp hab heq using hrep
  exact ⟨⟨a, b, p, hp, hab, heq⟩⟩

/-- Each chosen end really is an endpoint of the path subgraph. -/
theorem Orientation.endpoint_is_EndAt {D : Finset G.Subgraph}
    (o : Orientation G D) (t : ↥D × Bool) : EndAt t.1.val (o.endpoint t) := by
  rcases t with ⟨H, i⟩
  cases i with
  | false =>
    change EndAt H.val (o.last H)
    exact ⟨o.first H, o.walk H, o.simple H, o.realizes H⟩
  | true =>
    change EndAt H.val (o.first H)
    refine ⟨o.last H, (o.walk H).reverse, (o.simple H).reverse, ?_⟩
    rw [Walk.toSubgraph_reverse]
    exact o.realizes H

/-- A minimum positive path decomposition exists for every finite graph. -/
theorem exists_minimum_decomposition [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, PositiveDecomposition G D ∧
      ∀ E : Finset G.Subgraph, PositiveDecomposition G E → D.card ≤ E.card := by
  classical
  have hex : ∃ n : ℕ, ∃ D : Finset G.Subgraph,
      PositiveDecomposition G D ∧ D.card = n := by
    obtain ⟨D, hD⟩ := exists_positive_decomposition G
    exact ⟨D.card, D, hD, rfl⟩
  obtain ⟨D, hD, hcard⟩ := Nat.find_spec hex
  refine ⟨D, hD, ?_⟩
  intro E hE
  rw [hcard]
  exact Nat.find_min' hex ⟨E, hE, rfl⟩

/-- Distinct paths in a minimum forest decomposition cannot share an endpoint. -/
theorem minimum_no_common_endpoint (hG : G.IsAcyclic) {D : Finset G.Subgraph}
    (hD : PositiveDecomposition G D)
    (hmin : ∀ E : Finset G.Subgraph, PositiveDecomposition G E → D.card ≤ E.card)
    {P Q : G.Subgraph} (hP : P ∈ D) (hQ : Q ∈ D) (hPQ : P ≠ Q)
    {x : V} (hxP : EndAt P x) (hxQ : EndAt Q x) : False := by
  obtain ⟨a, p, hp, hPp⟩ := hxP
  obtain ⟨b, q, hq, hQq⟩ := hxQ
  obtain ⟨E, hE, hlt⟩ := merge_common_endpoint hG hD hP hQ hPQ p q hp hq hPp hQq
  exact (Nat.not_lt_of_ge (hmin E hE)) hlt

/-- Every orientation of every minimum forest decomposition has distinct
endpoints. -/
theorem forest_minimum_orientation_injective (hG : G.IsAcyclic) {D : Finset G.Subgraph}
    (hD : PositiveDecomposition G D)
    (hmin : ∀ E : Finset G.Subgraph, PositiveDecomposition G E → D.card ≤ E.card)
    (o : Orientation G D) : Function.Injective o.endpoint := by
  intro ⟨H, i⟩ ⟨K, j⟩ hf
  have hHK : H = K := by
    by_contra hn
    have hne : H.val ≠ K.val := fun he => hn (Subtype.ext he)
    have hEndH := o.endpoint_is_EndAt ⟨H, i⟩
    have hEndK := o.endpoint_is_EndAt ⟨K, j⟩
    rw [← hf] at hEndK
    exact minimum_no_common_endpoint hG hD hmin H.property K.property hne hEndH hEndK
  subst K
  cases i with
  | false =>
    cases j with
    | false => rfl
    | true =>
      change o.last H = o.first H at hf
      exact (o.distinct H hf.symm).elim
  | true =>
    cases j with
    | false =>
      change o.first H = o.last H at hf
      exact (o.distinct H hf).elim
    | true => rfl

/-- For every finite forest there is an oriented decomposition whose endpoints
are pairwise distinct, even when the forest is disconnected. -/
theorem forest_oriented [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ (D : Finset G.Subgraph) (o : Orientation G D),
      PositiveDecomposition G D ∧ Function.Injective o.endpoint := by
  obtain ⟨D, hD, hmin⟩ := exists_minimum_decomposition G
  obtain ⟨o⟩ := exists_orientation hD
  exact ⟨D, o, hD, forest_minimum_orientation_injective hG hD hmin o⟩

/-- For every finite forest, one can decompose all edges into positive simple
paths with *all* their endpoints distinct. Isolated vertices cause no difficulty. -/
theorem forest_distinct_endpoints [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ (D : Finset G.Subgraph) (endpoint : (↥D × Bool) → V),
      PositiveDecomposition G D ∧ Function.Injective endpoint ∧
      ∀ t : ↥D × Bool, EndAt t.1.val (endpoint t) := by
  obtain ⟨D, o, hD, hinj⟩ := forest_oriented G hG
  exact ⟨D, o.endpoint, hD, hinj, o.endpoint_is_EndAt⟩

/-- Every finite forest, connected or not, has an edge partition into at most
`floor(n/2)` simple paths. This is stronger than the Erdős 583 ceiling bound. -/
theorem forest_floor_bound [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  classical
  obtain ⟨D, endpoint, hD, hinj, _⟩ := forest_distinct_endpoints G hG
  have hcard := Fintype.card_le_of_injective endpoint hinj
  have hcard' : 2 * D.card ≤ Fintype.card V := by
    simpa [Fintype.card_prod, mul_comm] using hcard
  refine ⟨D, fun H hH => (hD.1 H hH).1, hD.2, ?_⟩
  omega

/-- The literal conclusion of the specification holds for all finite forests;
connectedness is not needed. -/
theorem forest_satisfies_spec [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨D, hp, hd, hc⟩ := forest_floor_bound G hG
  have hq := Nat.le_ceil ((Fintype.card V : ℚ) / 2)
  have hn : Fintype.card V ≤ 2 * ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
    have hq' : (Fintype.card V : ℚ) ≤
        (2 : ℚ) * (⌈(Fintype.card V : ℚ) / 2⌉₊ : ℚ) := by linarith
    exact_mod_cast hq'
  refine ⟨D, hp, hd, ?_⟩
  omega

/-- The paths for which a given vertex is one of the two chosen endpoints. -/
noncomputable def Orientation.endPaths {D : Finset G.Subgraph}
    (o : Orientation G D) (x : V) : Finset ↥D := by
  classical
  exact Finset.univ.filter (fun H => x = o.first H ∨ x = o.last H)

/-- In any edge partition, the degree is the sum of the numbers of incident
edges contributed by the individual paths. -/
theorem degree_eq_sum_path_incidence [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D : Finset G.Subgraph}
    (hD : PositiveDecomposition G D) (o : Orientation G D) (x : V) :
    G.degree x = ∑ H : ↥D, (o.walk H).edges.countP (fun e => x ∈ e) := by
  classical
  let f : ↥D → Finset (Sym2 V) := fun H =>
    (o.walk H).edges.toFinset.filter (fun e => x ∈ e)
  have hd : (↑(Finset.univ : Finset ↥D) : Set ↥D).PairwiseDisjoint f := by
    intro H _ K _ hne
    apply Finset.disjoint_left.mpr
    intro e heH heK
    have hne' : H.val ≠ K.val := fun hh => hne (Subtype.ext hh)
    apply (Set.disjoint_left.mp (hD.2.1 H.property K.property hne'))
    · rw [o.realizes H, Walk.mem_edges_toSubgraph]
      exact List.mem_toFinset.mp (Finset.mem_filter.mp heH).1
    · rw [o.realizes K, Walk.mem_edges_toSubgraph]
      exact List.mem_toFinset.mp (Finset.mem_filter.mp heK).1
  have hUnion : Finset.univ.biUnion f = G.incidenceFinset x := by
    ext e
    simp only [f, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      List.mem_toFinset, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨H, he, hx⟩
      exact ⟨(o.walk H).edges_subset_edgeSet he, hx⟩
    · rintro ⟨he, hx⟩
      have he' : e ∈ ⋃ H ∈ D, H.edgeSet := hD.2.2.symm ▸ he
      simp only [Set.mem_iUnion] at he'
      obtain ⟨H, hH, heH⟩ := he'
      refine ⟨⟨H, hH⟩, ?_, hx⟩
      have heqH := o.realizes ⟨H, hH⟩
      change H = (o.walk ⟨H, hH⟩).toSubgraph at heqH
      rw [heqH, Walk.mem_edges_toSubgraph] at heH
      exact heH
  have hf (H : ↥D) : (f H).card =
      (o.walk H).edges.countP (fun e => x ∈ e) := by
    have h := List.toFinset_card_of_nodup
      ((o.simple H).isTrail.edges_nodup.filter (fun e => decide (x ∈ e)))
    rw [List.toFinset_filter] at h
    simpa only [f, List.countP_eq_length_filter, decide_eq_true_eq] using h
  calc
    G.degree x = (G.incidenceFinset x).card := (G.card_incidenceFinset_eq_degree x).symm
    _ = (Finset.univ.biUnion f).card := congrArg Finset.card hUnion.symm
    _ = ∑ H : ↥D, (f H).card := Finset.card_biUnion hd
    _ = ∑ H : ↥D, (o.walk H).edges.countP (fun e => x ∈ e) := by
      apply Finset.sum_congr rfl
      intro H _
      exact hf H

/-- A positive simple path contributes odd incidence at exactly its endpoints. -/
theorem Orientation.incidence_odd_iff [DecidableEq V] {D : Finset G.Subgraph}
    (o : Orientation G D) (H : ↥D) (x : V) :
    Odd ((o.walk H).edges.countP (fun e => x ∈ e)) ↔
      x = o.first H ∨ x = o.last H := by
  classical
  have he := (o.simple H).isTrail.even_countP_edges_iff x
  have he' : Even ((o.walk H).edges.countP (fun e => x ∈ e)) ↔
      x ≠ o.first H ∧ x ≠ o.last H := by
    constructor
    · intro h
      exact (he.mp h) (o.distinct H)
    · intro h
      exact he.mpr (fun _ => h)
  rw [← Nat.not_even_iff_odd, he']
  tauto

/-- Endpoint parity is exactly graph-degree parity. This applies to every
finite graph, not just forests. -/
theorem odd_degree_iff_odd_endpaths [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D : Finset G.Subgraph}
    (hD : PositiveDecomposition G D) (o : Orientation G D) (x : V) :
    Odd (G.degree x) ↔ Odd ((o.endPaths x).card) := by
  classical
  have hf : {H ∈ (Finset.univ : Finset ↥D) |
      Odd ((o.walk H).edges.countP (fun e => x ∈ e))} = o.endPaths x := by
    ext H
    simp only [Orientation.endPaths, Finset.mem_filter, Finset.mem_univ, true_and]
    exact o.incidence_odd_iff H x
  rw [degree_eq_sum_path_incidence hD o x, Finset.odd_sum_iff_odd_card_odd, hf]

/-- The finite set of odd-degree vertices. -/
noncomputable def oddVertices [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => Odd (G.degree x))

@[simp] theorem mem_oddVertices [Fintype V] [DecidableRel G.Adj] (x : V) :
    x ∈ oddVertices G ↔ Odd (G.degree x) := by
  classical
  simp only [oddVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  have hdegree (i j : Fintype (G.neighborSet x)) :
      @SimpleGraph.degree V G x i = @SimpleGraph.degree V G x j := by
    have hij : i = j := Subsingleton.elim i j
    subst j
    rfl
  apply Iff.of_eq
  exact congrArg Odd (hdegree _ _)

/-- Every odd-degree vertex occurs as the endpoint of at least one path in
any positive path decomposition, without assuming acyclicity. -/
theorem odd_vertex_has_endpoint [Fintype V] [DecidableRel G.Adj]
    {D : Finset G.Subgraph} (hD : PositiveDecomposition G D)
    (o : Orientation G D) {x : V} (hx : Odd (G.degree x)) :
    ∃ t : ↥D × Bool, o.endpoint t = x := by
  classical
  have ho := (odd_degree_iff_odd_endpaths hD o x).mp hx
  have hp : 0 < (o.endPaths x).card := by
    obtain ⟨k, hk⟩ := ho
    omega
  obtain ⟨H, hH⟩ := Finset.card_pos.mp hp
  have hh : x = o.first H ∨ x = o.last H := by
    simpa [Orientation.endPaths] using hH
  rcases hh with ha | hb
  · refine ⟨⟨H, true⟩, ?_⟩
    change o.first H = x
    exact ha.symm
  · refine ⟨⟨H, false⟩, ?_⟩
    change o.last H = x
    exact hb.symm

/-- In any finite graph, the number of odd vertices is at most twice the
number of paths in a positive decomposition. -/
theorem odd_vertices_le_twice_positive_paths [Fintype V]
    {D : Finset G.Subgraph} (hD : PositiveDecomposition G D) :
    (oddVertices G).card ≤ 2 * D.card := by
  classical
  obtain ⟨o⟩ := exists_orientation hD
  have hsub : oddVertices G ⊆ Finset.univ.image o.endpoint := by
    intro x hx
    obtain ⟨t, ht⟩ := odd_vertex_has_endpoint hD o ((mem_oddVertices x).mp hx)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
  calc
    (oddVertices G).card ≤ (Finset.univ.image o.endpoint).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (↥D × Bool)).card := Finset.card_image_le
    _ = 2 * D.card := by simp [Fintype.card_prod, mul_comm]

/-- Delete zero-edge paths from a decomposition without increasing its size. -/
theorem remove_zero_paths {D : Finset G.Subgraph}
    (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H) (hd : IsDecomposition G D) :
    ∃ E : Finset G.Subgraph, PositiveDecomposition G E ∧ E.card ≤ D.card := by
  classical
  let E : Finset G.Subgraph := D.filter (fun H => H.edgeSet.Nonempty)
  refine ⟨E, ?_, Finset.card_filter_le _ _⟩
  constructor
  · intro H hH
    have hh := Finset.mem_filter.mp hH
    exact ⟨hp H hh.1, hh.2⟩
  · constructor
    · apply hd.1.subset
      intro H hH
      exact (Finset.mem_filter.mp hH).1
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨H, _, he⟩
        exact H.edgeSet_subset he
      · intro he
        have he' : e ∈ ⋃ H ∈ D, H.edgeSet := hd.2.symm ▸ he
        simp only [Set.mem_iUnion] at he'
        obtain ⟨H, hHD, hHe⟩ := he'
        exact ⟨H, Finset.mem_filter.mpr ⟨hHD, ⟨e, hHe⟩⟩, hHe⟩

/-- The odd-vertex lower bound also holds for the specification, which
permits redundant zero-edge singleton paths. -/
theorem odd_vertices_lower_bound [Fintype V] {D : Finset G.Subgraph}
    (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H) (hd : IsDecomposition G D) :
    (oddVertices G).card ≤ 2 * D.card := by
  obtain ⟨E, hE, hcard⟩ := remove_zero_paths hp hd
  have h := odd_vertices_le_twice_positive_paths hE
  omega

/-- If all endpoints are distinct, the paths ending at the image of a token
are exactly its own path. -/
theorem Orientation.endPaths_eq_singleton_of_injective {D : Finset G.Subgraph}
    (o : Orientation G D) (hinj : Function.Injective o.endpoint)
    (t : ↥D × Bool) : o.endPaths (o.endpoint t) = {t.1} := by
  classical
  rcases t with ⟨H, i⟩
  ext K
  simp only [Orientation.endPaths, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hK
    rcases hK with hfirst | hlast
    · have he : o.endpoint ⟨K, true⟩ = o.endpoint ⟨H, i⟩ := by
        change o.first K = o.endpoint ⟨H, i⟩
        exact hfirst.symm
      exact congrArg Prod.fst (hinj he)
    · have he : o.endpoint ⟨K, false⟩ = o.endpoint ⟨H, i⟩ := by
        change o.last K = o.endpoint ⟨H, i⟩
        exact hlast.symm
      exact congrArg Prod.fst (hinj he)
  · intro hKH
    subst K
    cases i <;> simp [Orientation.endpoint]

/-- If endpoints do not repeat, each endpoint has odd graph degree. -/
theorem endpoint_is_odd_of_injective [Fintype V] [DecidableRel G.Adj]
    {D : Finset G.Subgraph} (hD : PositiveDecomposition G D)
    (o : Orientation G D) (hinj : Function.Injective o.endpoint) (t : ↥D × Bool) :
    Odd (G.degree (o.endpoint t)) := by
  classical
  rw [odd_degree_iff_odd_endpaths hD o, o.endPaths_eq_singleton_of_injective hinj t]
  simp

/-- With distinct endpoints, the endpoints are exactly the odd vertices. -/
theorem odd_degree_iff_endpoint_of_injective [Fintype V] [DecidableRel G.Adj]
    {D : Finset G.Subgraph} (hD : PositiveDecomposition G D)
    (o : Orientation G D) (hinj : Function.Injective o.endpoint) (x : V) :
    Odd (G.degree x) ↔ ∃ t : ↥D × Bool, o.endpoint t = x := by
  constructor
  · exact odd_vertex_has_endpoint hD o
  · rintro ⟨t, rfl⟩
    exact endpoint_is_odd_of_injective hD o hinj t

/-- Any path decomposition with distinct endpoints is optimal: its number of
paths is exactly half the number of odd-degree vertices. -/
theorem odd_vertices_eq_twice_paths_of_injective [Fintype V]
    {D : Finset G.Subgraph} (hD : PositiveDecomposition G D)
    (o : Orientation G D) (hinj : Function.Injective o.endpoint) :
    (oddVertices G).card = 2 * D.card := by
  classical
  have himage : oddVertices G = Finset.univ.image o.endpoint := by
    ext x
    rw [mem_oddVertices, odd_degree_iff_endpoint_of_injective hD o hinj]
    simp
  rw [himage, Finset.card_image_of_injective _ hinj]
  simp [Fintype.card_prod, mul_comm]

/-- Sharp forest theorem: every finite forest has a path decomposition with
exactly half as many paths as odd-degree vertices. -/
theorem forest_exact_odd [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      (oddVertices G).card = 2 * D.card := by
  obtain ⟨D, o, hD, hinj⟩ := forest_oriented G hG
  exact ⟨D, fun H hH => (hD.1 H hH).1, hD.2,
    odd_vertices_eq_twice_paths_of_injective hD o hinj⟩

/-- Every occurrence of a vertex inside a walk contributes two incidences,
except for its two exposed ends. This identity even holds for nonsimple walks. -/
theorem walk_incidence_formula [DecidableEq V] {a b : V} (p : G.Walk a b) (x : V) :
    p.edges.countP (fun e => x ∈ e) + (if x = a then 1 else 0) +
      (if x = b then 1 else 0) = 2 * p.support.count x := by
  induction p with
  | @nil u =>
    by_cases h : x = u
    · subst x
      simp [Walk.edges_nil, Walk.support_nil]
    · simp [Walk.edges_nil, Walk.support_nil, h, Ne.symm h]
  | @cons u v w hadj p ih =>
    simp only [Walk.edges_cons, List.countP_cons, Sym2.mem_iff, decide_eq_true_eq,
      Walk.support_cons, List.count_cons, beq_iff_eq]
    by_cases hx : x = u
    · subst x
      have huv := hadj.ne
      simp [huv] at *
      omega
    · by_cases hv : x = v
      · subst x
        have huv := hadj.ne
        simp [hx, huv] at *
        omega
      · simp [hx, hv, Ne.symm hx] at *
        omega

/-- Any one simple path can use at most two edges incident to a given vertex. -/
theorem path_incidence_le_two [DecidableEq V] {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (x : V) : p.edges.countP (fun e => x ∈ e) ≤ 2 := by
  have hf := walk_incidence_formula p x
  have hc := List.nodup_iff_count_le_one.mp hp.support_nodup x
  omega

/-- Besides the odd-vertex bound, every decomposition obeys the maximum-degree
lower bound: at least `ceil(degree(x)/2)` paths are needed at any vertex. -/
theorem degree_le_twice_paths [Fintype V] [DecidableRel G.Adj]
    {D : Finset G.Subgraph} (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H)
    (hd : IsDecomposition G D) (x : V) : G.degree x ≤ 2 * D.card := by
  classical
  obtain ⟨E, hE, hcard⟩ := remove_zero_paths hp hd
  obtain ⟨o⟩ := exists_orientation hE
  have hle : G.degree x ≤ 2 * E.card := by
    calc
      G.degree x = ∑ H : ↥E, (o.walk H).edges.countP (fun e => x ∈ e) :=
        degree_eq_sum_path_incidence hE o x
      _ ≤ ∑ _H : ↥E, (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro H _
        exact path_incidence_le_two (o.walk H) (o.simple H) x
      _ = 2 * E.card := by simp [mul_comm]
  omega

/-- The paths that visit a specified vertex. -/
noncomputable def Orientation.vertexPaths {D : Finset G.Subgraph}
    (o : Orientation G D) (x : V) : Finset ↥D := by
  classical
  exact Finset.univ.filter (fun H => x ∈ (o.walk H).support)

/-- Exact local endpoint accounting for every finite graph and every positive
path partition: `degree(x) + ends(x) = 2 * visits(x)`. -/
theorem degree_add_ends_eq_twice_visits [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {D : Finset G.Subgraph}
    (hD : PositiveDecomposition G D) (o : Orientation G D) (x : V) :
    G.degree x + (o.endPaths x).card = 2 * (o.vertexPaths x).card := by
  classical
  have hend : (o.endPaths x).card =
      ∑ H : ↥D, ((if x = o.first H then 1 else 0) +
        (if x = o.last H then 1 else 0)) := by
    rw [Orientation.endPaths, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro H _
    by_cases h1 : x = o.first H
    · have h2 : x ≠ o.last H := by
        intro h2
        exact o.distinct H (h1.symm.trans h2)
      simp [h1, o.distinct H]
    · by_cases h2 : x = o.last H <;> simp [h1, h2, Ne.symm (o.distinct H)]
  have hvisit : (o.vertexPaths x).card =
      ∑ H : ↥D, (o.walk H).support.count x := by
    rw [Orientation.vertexPaths, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro H _
    by_cases hx : x ∈ (o.walk H).support
    · simp [hx, List.count_eq_one_of_mem (o.simple H).support_nodup hx]
    · simp [hx, List.count_eq_zero_of_not_mem hx]
  rw [degree_eq_sum_path_incidence hD o x, hend, hvisit, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro H _
  simpa only [add_assoc] using walk_incidence_formula (o.walk H) x

/-- A simple walk packaged together with its (possibly equal) endpoints. -/
structure PathData (G : SimpleGraph V) where
  first : V
  last : V
  walk : G.Walk first last
  simple : walk.IsPath

/-- An indexed, edge-disjoint covering family gives the exact `Finset`-based
path partition used by the specification. Duplicate zero-edge walks may be
collapsed, so the output cardinality is only required to be no greater. -/
theorem indexed_paths_to_decomposition {ι : Type*} [Fintype ι]
    (P : ι → PathData G)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i).walk.edgeSet (P j).walk.edgeSet)
    (hcover : (⋃ i, (P i).walk.edgeSet) = G.edgeSet) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ Fintype.card ι := by
  classical
  let D : Finset G.Subgraph := Finset.univ.image (fun i : ι => (P i).walk.toSubgraph)
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨(P i).first, (P i).last, (P i).walk, (P i).simple, rfl⟩
  · intro H hH K hK hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
    have hij : i ≠ j := by
      intro hij
      apply hne
      subst j
      rfl
    change Disjoint (P i).walk.toSubgraph.edgeSet (P j).walk.toSubgraph.edgeSet
    simpa only [Walk.edgeSet_toSubgraph] using hdisj i j hij
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      have he' : e ∈ ⋃ i, (P i).walk.edgeSet := hcover.symm ▸ he
      simp only [Set.mem_iUnion] at he'
      obtain ⟨i, hi⟩ := he'
      exact ⟨(P i).walk.toSubgraph, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
        by simpa only [Walk.edgeSet_toSubgraph] using hi⟩
  · calc
      D.card ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
      _ = Fintype.card ι := Finset.card_univ

end ForestSwitch583
