import Submission.ComparableAbsorption30.FreshPath

/-!
# Immutable source-edge and owned-bank budgets

Every created length-three token has one distinct original middle edge.  This
bounds the number of tokens carrying a given internal vertex by the degree of
the middle-edge graph, including tokens already emitted.  A physical bank edge
is charged only to its owner.  No restriction is placed on a vertex's occurrences
as a terminal of other tokens.
-/

open Finset SimpleGraph

namespace ComparableAbsorption30

variable {V T : Type*} [DecidableEq V]

/-- A source-injective immutable history cannot contain more tokens satisfying a
source predicate than there are eligible source records satisfying it. -/
theorem count_source_predicate_le {I : Type*} [DecidableEq I]
    (created : Finset T) (source : T → I) (sources : Finset I)
    (P : I → Prop) [DecidablePred P]
    (hinj : Set.InjOn source (created : Set T))
    (hcoverage : created.image source ⊆ sources) :
    (created.filter (fun t => P (source t))).card ≤ (sources.filter P).card := by
  let s := created.filter (fun t => P (source t))
  have hs : s.image source ⊆ sources.filter P := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨htc, htp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨hcoverage (Finset.mem_image.mpr ⟨t, htc, rfl⟩), htp⟩
  have hi : Set.InjOn source (s : Set T) := hinj.mono (by
    intro t ht
    exact (Finset.mem_filter.mp ht).1)
  exact (Finset.card_image_of_injOn hi).symm.trans_le (Finset.card_le_card hs)

/-- Generic version for source records with an arbitrary finite internal-label
set; it also serves the length-four far-star driver. -/
theorem label_count_le_source_count {I : Type*} [DecidableEq I]
    (created : Finset T) (source : T → I) (sources : Finset I)
    (labels : T → Finset V) (sourceLabels : I → Finset V)
    (hinj : Set.InjOn source (created : Set T))
    (hcoverage : created.image source ⊆ sources)
    (hlabels : ∀ t ∈ created, labels t ⊆ sourceLabels (source t)) (v : V) :
    (created.filter (fun t => v ∈ labels t)).card ≤
      (sources.filter (fun i => v ∈ sourceLabels i)).card := by
  apply (Finset.card_le_card ?_).trans
    (count_source_predicate_le created source sources
      (fun i => v ∈ sourceLabels i) hinj hcoverage)
  intro t ht
  obtain ⟨htc, htl⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨htc, hlabels t htc htl⟩

/-- A general resource bank can be touched by at most one physical resource per
eligible token; no graph structure on source records is needed. -/
theorem history_bank_card_le_filter {E : Type*} [DecidableEq E]
    (created : Finset T) (resources : T → Finset E) (bank : Finset E)
    (P : T → Prop) [DecidablePred P]
    (hlocal : ∀ t ∈ created, (resources t ∩ bank).card ≤ if P t then 1 else 0) :
    ((created.biUnion resources) ∩ bank).card ≤ (created.filter P).card := by
  have hdist : (created.biUnion resources) ∩ bank =
      created.biUnion (fun t => resources t ∩ bank) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    aesop
  rw [hdist]
  calc
    _ ≤ ∑ t ∈ created, (resources t ∩ bank).card := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ created, if P t then 1 else 0 := Finset.sum_le_sum hlocal
    _ = (created.filter P).card := by
      rw [← Finset.sum_filter]
      simp

/-- Source-record form of the physical lifetime budget, with a preexisting
permanent resource mask. -/
theorem used_bank_card_le_source_count {I E : Type*} [DecidableEq I] [DecidableEq E]
    (created : Finset T) (source : T → I) (sources : Finset I)
    (resources : T → Finset E) (bank prior : Finset E)
    (P : I → Prop) [DecidablePred P]
    (hinj : Set.InjOn source (created : Set T))
    (hcoverage : created.image source ⊆ sources)
    (hlocal : ∀ t ∈ created,
      (resources t ∩ bank).card ≤ if P (source t) then 1 else 0) :
    ((prior ∪ created.biUnion resources) ∩ bank).card ≤
      (prior ∩ bank).card + (sources.filter P).card := by
  rw [Finset.union_inter_distrib_right]
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  exact (history_bank_card_le_filter created resources bank
    (fun t => P (source t)) hlocal).trans
    (count_source_predicate_le created source sources P hinj hcoverage)


open Classical in
/-- Exact source injectivity is needed on the whole creation history, not merely
on the current auxiliary store. -/
theorem source_incidence_count_le_degree [Fintype V]
    (F : SimpleGraph V) (created : Finset T) (source : T → Sym2 V)
    (hsource : ∀ t ∈ created, source t ∈ F.edgeFinset)
    (hinj : Set.InjOn source (created : Set T)) (v : V) :
    (created.filter (fun t => v ∈ source t)).card ≤ F.degree v := by
  let s := created.filter (fun t => v ∈ source t)
  have hs : s.image source ⊆ F.incidenceFinset v := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨htc, htv⟩ := Finset.mem_filter.mp ht
    rw [F.incidenceFinset_eq_filter, Finset.mem_filter]
    exact ⟨hsource t htc, htv⟩
  have hi : Set.InjOn source (s : Set T) := hinj.mono (by
    intro t ht
    exact (Finset.mem_filter.mp ht).1)
  calc
    s.card = (s.image source).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (F.incidenceFinset v).card := Finset.card_le_card hs
    _ = F.degree v := F.card_incidenceFinset_eq_degree v

open Classical in
/-- Any label interpretation contained in the two endpoints of its source has
the same lifetime degree bound. -/
theorem label_count_le_degree [Fintype V]
    (F : SimpleGraph V) (created : Finset T) (source : T → Sym2 V)
    (labels : T → Finset V)
    (hsource : ∀ t ∈ created, source t ∈ F.edgeFinset)
    (hinj : Set.InjOn source (created : Set T))
    (hlabels : ∀ t ∈ created, ∀ v ∈ labels t, v ∈ source t) (v : V) :
    (created.filter (fun t => v ∈ labels t)).card ≤ F.degree v := by
  apply (Finset.card_le_card ?_).trans
    (source_incidence_count_le_degree F created source hsource hinj v)
  intro t ht
  obtain ⟨htc, htl⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨htc, hlabels t htc v htl⟩

/-- The footprint history meets one bank in at most one edge per incident
source.  This is a purely physical statement; endpoints and internal vertices
may coincide across unrelated tokens. -/
theorem history_bank_card_le_incidence
    (created : Finset T) (source : T → Sym2 V)
    (resources : T → Finset (Sym2 V)) (bank : Finset (Sym2 V)) (v : V)
    (hlocal : ∀ t ∈ created,
      (resources t ∩ bank).card ≤ if v ∈ source t then 1 else 0) :
    ((created.biUnion resources) ∩ bank).card ≤
      (created.filter (fun t => v ∈ source t)).card := by
  have hdist : (created.biUnion resources) ∩ bank =
      created.biUnion (fun t => resources t ∩ bank) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    aesop
  rw [hdist]
  calc
    _ ≤ ∑ t ∈ created, (resources t ∩ bank).card := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ created, if v ∈ source t then 1 else 0 :=
      Finset.sum_le_sum hlocal
    _ = (created.filter (fun t => v ∈ source t)).card := by
      rw [← Finset.sum_filter]
      simp

open Classical in
/-- Previously consumed bank edges remain unavailable after an emission. -/
theorem used_bank_card_le [Fintype V]
    (F : SimpleGraph V) (created : Finset T) (source : T → Sym2 V)
    (resources : T → Finset (Sym2 V)) (bank prior : Finset (Sym2 V)) (v : V)
    (hsource : ∀ t ∈ created, source t ∈ F.edgeFinset)
    (hinj : Set.InjOn source (created : Set T))
    (hlocal : ∀ t ∈ created,
      (resources t ∩ bank).card ≤ if v ∈ source t then 1 else 0) :
    ((prior ∪ created.biUnion resources) ∩ bank).card ≤
      (prior ∩ bank).card + F.degree v := by
  rw [Finset.union_inter_distrib_right]
  calc
    _ ≤ (prior ∩ bank).card + ((created.biUnion resources) ∩ bank).card :=
      Finset.card_union_le _ _
    _ ≤ (prior ∩ bank).card + F.degree v := by
      gcongr
      exact (history_bank_card_le_incidence created source resources bank v hlocal).trans
        (source_incidence_count_le_degree F created source hsource hinj v)

open Classical in
/-- Fresh lists can always be selected from the original owner's bank, even if
previous outputs have consumed some of its edges. -/
theorem exists_fresh_list_of_source_budget [Fintype V]
    (G F : SimpleGraph V) (created : Finset T) (source : T → Sym2 V)
    (resources : T → Finset (Sym2 V)) (prior : Finset (Sym2 V))
    (v : V) (N forbidden : Finset V) (r : ℕ)
    (hN : ∀ a ∈ N, G.Adj v a)
    (hsource : ∀ t ∈ created, source t ∈ F.edgeFinset)
    (hinj : Set.InjOn source (created : Set T))
    (hlocal : ∀ t ∈ created,
      (resources t ∩ neighborBank v N).card ≤ if v ∈ source t then 1 else 0)
    (hsize : r + ((prior ∩ neighborBank v N).card + F.degree v) + forbidden.card ≤ N.card) :
    ∃ A ⊆ N, A.card = r ∧ (∀ a ∈ A, G.Adj v a) ∧
      Disjoint (neighborBank v A) (prior ∪ created.biUnion resources) ∧
      Disjoint A forbidden := by
  apply exists_freshNeighbor_list G hN _ hsize
  exact used_bank_card_le F created source resources (neighborBank v N) prior v
    hsource hinj hlocal


/-- Two distinct owned banks supply at most one edge apiece to a length-three
path; every other owner's bank supplies none, even if that owner is a terminal. -/
theorem length3Path_bank_charge
    (N : V → Finset V) (F : Finset (Sym2 V))
    (howned : Pairwise (fun u v => Disjoint (neighborBank u (N u))
      (neighborBank v (N v))))
    (hF : ∀ z, Disjoint F (neighborBank z (N z)))
    {a u v b : V} (huv : u ≠ v) (ha : a ∈ N u) (hb : b ∈ N v)
    (hmid : s(u, v) ∈ F) (z : V) :
    (pathEdges (length3Path a u v b) ∩ neighborBank z (N z)).card ≤
      if z ∈ s(u, v) then 1 else 0 := by
  have hsplit := length3Path_edges_inter_sources ha hb hmid (howned huv)
    (Finset.disjoint_union_right.mpr ⟨hF u, hF v⟩)
  by_cases hzu : z = u
  · subst z
    rw [hsplit.1]
    simp
  by_cases hzv : z = v
  · subst z
    rw [hsplit.2.2]
    simp
  have hzero : Disjoint (pathEdges (length3Path a u v b))
      (neighborBank z (N z)) := by
    apply Finset.disjoint_left.mpr
    intro e he hz
    rw [length3Path_edges] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · have hau : s(a, u) ∈ neighborBank u (N u) := by
        rw [Sym2.eq_swap]
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      exact Finset.disjoint_left.mp (howned (Ne.symm hzu)) hau hz
    · exact Finset.disjoint_left.mp (hF z) hmid hz
    · have hvb : s(v, b) ∈ neighborBank v (N v) :=
        Finset.mem_image.mpr ⟨b, hb, rfl⟩
      exact Finset.disjoint_left.mp (howned (Ne.symm hzv)) hvb hz
  rw [Finset.disjoint_iff_inter_eq_empty.mp hzero]
  simp

/-- A not-yet-created middle edge is physically fresh.  Whole-history source
injectivity is handled separately by the run engine; this lemma only needs
absence from its source image and exact per-token source footprints. -/
theorem fresh_middle_of_not_created
    (created : Finset T) (source : T → Sym2 V)
    (resources : T → Finset (Sym2 V)) (F prior : Finset (Sym2 V))
    (hprior : Disjoint F prior)
    (hmid : ∀ t ∈ created, resources t ∩ F = {source t})
    {e : Sym2 V} (he : e ∈ F) (hnew : e ∉ created.image source) :
    e ∉ prior ∪ created.biUnion resources := by
  intro h
  rcases Finset.mem_union.mp h with hp | hc
  · exact Finset.disjoint_left.mp hprior he hp
  · obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp hc
    have hei : e ∈ resources t ∩ F := Finset.mem_inter.mpr ⟨het, he⟩
    rw [hmid t ht, Finset.mem_singleton] at hei
    exact hnew (Finset.mem_image.mpr ⟨t, ht, hei.symm⟩)

end ComparableAbsorption30
