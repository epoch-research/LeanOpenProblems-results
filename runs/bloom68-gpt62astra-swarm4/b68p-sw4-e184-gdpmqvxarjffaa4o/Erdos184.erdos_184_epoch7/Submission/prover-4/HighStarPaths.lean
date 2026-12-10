import Submission.HighBase

/-!
# Cleaning up stars by target label

`starPaths` partitions the relevant groups' edges into single edges `B` and simple
paths whose ends both have the group's label. Only the selected indices are
reindexed; the endpoint quota of three is global, not three per group.
-/

namespace EG.High

open Finset SimpleGraph
open scoped BigOperators

universe u v
variable {V : Type u} {κ : Type v}

/-- A partition of the edges of the groups in `Qs`. Each edge of `B` is to be
used as one singleton; all other parts are the edge sets of the indexed paths. -/
structure StarPaths [Fintype V] (lab : V → κ) (Qs : Finset κ) (C : κ → Finset V)
    (G : κ → SimpleGraph V) where
  B : Finset (Sym2 V)
  n : ℕ
  path : Fin n → OpPath V
  tag : Fin n → κ
  tag_mem : ∀ i, tag i ∈ Qs
  end_labels : ∀ i, lab (path i).start = tag i ∧ lab (path i).stop = tag i
  nontrivial : ∀ i, (path i).start ≠ (path i).stop
  length_le_tag : ∀ i, (path i).walk.length ≤ 2 * (C (tag i)).card
  edge_subset : ∀ i, (↑(pe (path i)) : Set (Sym2 V)) ⊆ (G (tag i)).edgeSet
  cover : ∀ e, (∃ q ∈ Qs, e ∈ (G q).edgeSet) ↔ e ∈ B ∨ ∃ i, e ∈ pe (path i)
  bad_disjoint : ∀ i, Disjoint B (pe (path i))
  disj : ∀ {i j}, i ≠ j → Disjoint (pe (path i)) (pe (path j))
  ends_le (v : V) [DecidablePred fun i => (path i).start = v ∨ (path i).stop = v] :
    (univ.filter fun i => (path i).start = v ∨ (path i).stop = v).card ≤ 3
  count_le : n ≤ 3 * Fintype.card V
  bad_le : B.card ≤ 3 * (∑ q ∈ Qs, (C q).card) * (2 * (∑ q ∈ Qs, (C q).card) + 1)

/-- Charge an edge to one of its ends in `C`. A visit to `C` makes two charges
available; at the head we reserve one for the possible edge preceding this walk. -/
private theorem length_charge [DecidableEq V] {H : SimpleGraph V} {x y : V} (C : Finset V)
    (w : H.Walk x y) (h : ∀ {a b : V}, s(a,b) ∈ w.edges → a ∈ C ∨ b ∈ C) :
    w.length + (if x ∈ C then 1 else 0) ≤ 2 * (w.support.filter (· ∈ C)).length := by
  induction w with
  | @nil x => by_cases hx : x ∈ C <;> simp [hx]
  | @cons a b _ _ w ih =>
    have ht := ih fun he => h (List.mem_cons_of_mem _ he)
    have hab := h (a := a) (b := b) List.mem_cons_self
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [ha, hb] at ht hab ⊢ <;> omega

/-- A vertex cover of the edges of a simple path bounds its length: each of
its vertices can pay for at most two edges, since the support has no repetitions. -/
theorem length_le_two_mul_card_of_cover (p : OpPath V) (C : Finset V)
    (h : ∀ {a b : V}, s(a,b) ∈ p.walk.edges → a ∈ C ∨ b ∈ C) :
    p.walk.length ≤ 2 * C.card := by
  classical
  let L := p.walk.support.filter (· ∈ C)
  have hL : L.toFinset ⊆ C := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  have hcard : L.length ≤ C.card := by
    rw [← List.toFinset_card_of_nodup (p.isPath.support_nodup.filter (fun x => decide (x ∈ C)))]
    exact card_le_card hL
  exact (Nat.le_add_right _ _).trans ((length_charge C p.walk h).trans (Nat.mul_le_mul_left _ hcard))

variable [Fintype V]

private abbrev Row {G : κ → SimpleGraph V} (D : ∀ q, PathPartition (G q)) := (q : κ) × Fin (D q).n

private abbrev rowPath {G : κ → SimpleGraph V} {D : ∀ q, PathPartition (G q)} (a : Row D) :=
  (D a.1).path a.2

private theorem row_subset {G : κ → SimpleGraph V} {D : ∀ q, PathPartition (G q)} (a : Row D) :
    (↑(pe (rowPath a)) : Set (Sym2 V)) ⊆ (G a.1).edgeSet := by
  classical exact fun _ he => (D a.1).edgeSubset a.2 (List.mem_toFinset.mp he)

/-- The tag is determined by the group edge sets, and the row within the tag
by the original path partition. -/
private theorem row_unique {Qs : Finset κ} {G : κ → SimpleGraph V} {D : ∀ q, PathPartition (G q)}
    (hd : Set.PairwiseDisjoint (Qs : Set κ) (fun q => (G q).edgeSet))
    {a b : Row D} (ha : a.1 ∈ Qs) (hb : b.1 ∈ Qs) {e : Sym2 V}
    (hea : e ∈ pe (rowPath a)) (heb : e ∈ pe (rowPath b)) : a = b := by
  classical
  have heq : a.1 = b.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (hd ha hb hne) (row_subset a hea) (row_subset b heb)
  obtain ⟨q, i⟩ := a
  obtain ⟨r, j⟩ := b
  change q = r at heq
  subst r
  congr 1
  exact (D q).edge_unique (List.mem_toFinset.mp hea) (List.mem_toFinset.mp heb)

/-- For a fixed end `v`, all surviving rows come from the *same* local quota,
namely that of `lab v`. The sigma constructor includes those local indices in
one common type even when the label space is infinite. -/
private theorem card_tagged_ends [DecidableEq V] {G : κ → SimpleGraph V} {D : ∀ q, PathPartition (G q)}
    (lab : V → κ) (S : Finset (Row D))
    (h : ∀ a ∈ S, lab (rowPath a).start = a.1 ∧ lab (rowPath a).stop = a.1) (v : V) :
    (S.filter fun a => (rowPath a).start = v ∨ (rowPath a).stop = v).card ≤ 3 := by
  classical
  let T := univ.filter fun i => ((D (lab v)).path i).start = v ∨ ((D (lab v)).path i).stop = v
  calc
    _ ≤ (T.image (Sigma.mk (β := fun q => Fin (D q).n) (lab v))).card := by
      apply card_le_card
      rintro ⟨q, j⟩ ha
      obtain ⟨hm, he⟩ := mem_filter.mp ha
      obtain ⟨hs, ht⟩ := h _ hm
      have eq : lab v = q := he.elim (fun hx => hx ▸ hs) (fun hx => hx ▸ ht)
      subst q
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, he⟩)
    _ ≤ T.card := card_image_le
    _ ≤ 3 := (D (lab v)).ends_le_of_decidableEq v

/-- Partition only the graphs indexed by `Qs`. Bipartiteness here asserts that
centers are outside the target fiber and every edge goes between the two;
isolated vertices need not lie on either side. -/
noncomputable def starPaths (lab : V → κ) (Qs : Finset κ) (C : κ → Finset V) (G : κ → SimpleGraph V)
    (hstar : ∀ q ∈ Qs, (G q).IsBipartiteWith (C q) {x | lab x = q})
    (hdis : Set.PairwiseDisjoint (Qs : Set κ) (fun q => (G q).edgeSet)) : StarPaths lab Qs C G := by
  classical
  let D (q : κ) := pathPartition (G q)
  let ends (q : κ) (v : V) := univ.filter fun i => ((D q).path i).start = v ∨ ((D q).path i).stop = v
  let allRows : Finset (Row D) := Qs.sigma fun _ => univ
  let bad : Finset (Row D) := Qs.sigma fun q => (C q).biUnion (ends q)
  let good := allRows \ bad
  let B := bad.biUnion fun a => pe (rowPath a)
  let Z := ∑ q ∈ Qs, (C q).card
  have relevant {a : Row D} (ha : a ∈ good) : a.1 ∈ Qs := (mem_sigma.mp (mem_sdiff.mp ha).1).1
  have labels (a : Row D) (ha : a ∈ good) : lab (rowPath a).start = a.1 ∧ lab (rowPath a).stop = a.1 := by
    have hq := relevant ha
    have avoid (v : V) (h : (rowPath a).start = v ∨ (rowPath a).stop = v) : v ∉ C a.1 := fun hv =>
      (mem_sdiff.mp ha).2 (mem_sigma.mpr ⟨hq, mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩)
    have reach := ((rowPath a).walk.transfer _ ((D a.1).edgeSubset a.2)).reachable
    have hn := (D a.1).nontrivial a.2
    have sides := isBipartiteWith_support_subset (hstar a.1 hq)
    exact ⟨Or.resolve_left (sides (mem_support_of_reachable hn reach)) (avoid _ (.inl rfl)),
      Or.resolve_left (sides (mem_support_of_reachable hn.symm reach.symm)) (avoid _ (.inr rfl))⟩
  have len (a : Row D) (hq : a.1 ∈ Qs) : (rowPath a).walk.length ≤ 2 * (C a.1).card := by
    apply length_le_two_mul_card_of_cover
    intro x y hxy
    have adj : (G a.1).Adj x y := (D a.1).edgeSubset a.2 hxy
    exact ((hstar _ hq).mem_of_adj adj).elim (fun h => .inl h.1) (fun h => .inr h.2)
  -- Charge each discarded row to a center at one of its ends.
  have badCount : bad.card ≤ 3 * Z := by
    rw [card_sigma, Finset.mul_sum]
    apply sum_le_sum
    intro q _
    rw [Nat.mul_comm]
    exact card_biUnion_le_card_mul _ _ _ fun v _ => (D q).ends_le_of_decidableEq v
  have budget : B.card ≤ 3 * Z * (2 * Z + 1) := by
    refine (card_biUnion_le_card_mul bad _ (2 * Z + 1) ?_).trans (Nat.mul_le_mul_right _ badCount)
    intro a ha
    have hq := (mem_sigma.mp ha).1
    have hc : (C a.1).card ≤ Z := single_le_sum (fun q _ => Nat.zero_le (C q).card) hq
    have hl := len a hq
    calc
      (pe (rowPath a)).card ≤ (rowPath a).walk.length := by
        simpa only [pe, Walk.length_edges] using (rowPath a).walk.edges.toFinset_card_le
      _ ≤ _ := by omega
  -- Enumerate exactly the surviving tagged indices, not just their vertex lists.
  let r := good.equivFin.symm
  let row : Fin good.card ↪ Row D := r.toEmbedding.trans (Function.Embedding.subtype _)
  have hg (i) : row i ∈ good := (r i).property
  refine
    { B := B
      n := good.card
      path := fun i => rowPath (row i)
      tag := fun i => (row i).1
      tag_mem := fun i => relevant (hg i)
      end_labels := fun i => labels _ (hg i)
      nontrivial := fun i => (D (row i).1).nontrivial (row i).2
      length_le_tag := fun i => len _ (relevant (hg i))
      edge_subset := fun i => row_subset _
      cover := ?_
      bad_disjoint := ?_
      disj := ?_
      ends_le := ?_
      count_le := ?_
      bad_le := budget }
  · intro e
    constructor
    · rintro ⟨q, hq, he⟩
      obtain ⟨j, hj⟩ := ((D q).edge_mem e).mp he
      let a : Row D := ⟨q, j⟩
      have hmem : e ∈ pe (rowPath a) := List.mem_toFinset.mpr hj
      by_cases hb : a ∈ bad
      · exact .inl (mem_biUnion.mpr ⟨a, hb, hmem⟩)
      · let g : good := ⟨a, mem_sdiff.mpr ⟨mem_sigma.mpr ⟨hq, mem_univ _⟩, hb⟩⟩
        refine .inr ⟨r.symm g, ?_⟩
        change e ∈ pe (rowPath (r (r.symm g)).val)
        rw [r.apply_symm_apply]
        exact hmem
    · rintro (hb | ⟨i, hi⟩)
      · obtain ⟨a, ha, he⟩ := mem_biUnion.mp hb
        exact ⟨a.1, (mem_sigma.mp ha).1, row_subset a he⟩
      · exact ⟨(row i).1, relevant (hg i), row_subset _ hi⟩
  · intro i
    refine disjoint_left.mpr fun e he hi => ?_
    obtain ⟨a, ha, hea⟩ := mem_biUnion.mp he
    have eq := row_unique hdis (relevant (hg i)) (mem_sigma.mp ha).1 hi hea
    exact (mem_sdiff.mp (hg i)).2 (eq.symm ▸ ha)
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (row.injective
      (row_unique hdis (relevant (hg i)) (relevant (hg j)) hi hj))
  · intro v inst
    refine (card_map row).symm.le.trans ((card_le_card ?_).trans (card_tagged_ends lab good labels v))
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    exact mem_filter.mpr ⟨hg i, (mem_filter.mp hi).2⟩
  · rw [← card_univ]
    apply card_le_mul_card_image_of_maps_to (f := fun a : Row D => (rowPath a).start) (fun _ _ => mem_univ _)
    intro v _
    refine (card_le_card ?_).trans (card_tagged_ends lab good labels v)
    exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, Or.inl (mem_filter.mp ha).2⟩

/-- Edge-witness input, convenient for trimming code that stores the owner and
leaf before forgetting the orientation of an edge. No hypotheses away from `Qs`. -/
noncomputable def starPathsOfEdges (lab : V → κ) (Qs : Finset κ) (C : κ → Finset V) (G : κ → SimpleGraph V)
    (hout : ∀ q ∈ Qs, ∀ c ∈ C q, lab c ≠ q)
    (hedge : ∀ q ∈ Qs, ∀ e ∈ (G q).edgeSet, ∃ c ∈ C q, ∃ y, lab y = q ∧ e = s(c,y))
    (hdis : Set.PairwiseDisjoint (Qs : Set κ) (fun q => (G q).edgeSet)) : StarPaths lab Qs C G := by
  apply starPaths lab Qs C G _ hdis
  intro q hq
  refine ⟨Set.disjoint_left.mpr (fun {c} hc => hout q hq c hc), ?_⟩
  intro x y hxy
  obtain ⟨c, hc, z, hz, he⟩ := hedge q hq s(x,y) hxy
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨hc, hz⟩
  · exact .inr ⟨hz, hc⟩

namespace StarPaths

variable {lab : V → κ} {Qs : Finset κ} {C : κ → Finset V} {G : κ → SimpleGraph V}

/-- Uniform length budget in terms of the total number of center records. -/
theorem length_le (P : StarPaths lab Qs C G) (i : Fin P.n) :
    (P.path i).walk.length ≤ 2 * (∑ q ∈ Qs, (C q).card) + 1 := by
  have h := single_le_sum (fun q _ => Nat.zero_le (C q).card) (P.tag_mem i)
  have hlen := P.length_le_tag i
  omega

/-- Transfer the path back from the complete graph to its original group. -/
theorem edgeSubset (P : StarPaths lab Qs C G) (i : Fin P.n) :
    (P.path i).walk.edgeSet ⊆ (G (P.tag i)).edgeSet := by
  classical exact fun e he => P.edge_subset i (List.mem_toFinset.mpr he)

/-- Finset form of `cover`, for clients storing the original star pools as finsets. -/
theorem cover_finsets [DecidableEq V] (P : StarPaths lab Qs C G) (E : κ → Finset (Sym2 V))
    (hE : ∀ q ∈ Qs, (↑(E q) : Set (Sym2 V)) = (G q).edgeSet) :
    Qs.biUnion E = P.B ∪ univ.biUnion (fun i => pe (P.path i)) := by
  ext e
  simp only [mem_biUnion, mem_union, mem_univ, true_and, ← P.cover]
  exact exists_congr fun q => and_congr_right fun hq => Set.ext_iff.mp (hE q hq) e

/-- Edges cannot be shared by two good rows, even with different tags. -/
theorem edge_unique (P : StarPaths lab Qs C G) {i j : Fin P.n} {e : Sym2 V}
    (hi : e ∈ pe (P.path i)) (hj : e ∈ pe (P.path j)) : i = j := by
  by_contra hne
  exact disjoint_left.mp (P.disj hne) hi hj

/-- An edge that is not taken as a singleton has a unique good row. -/
theorem existsUnique_good (P : StarPaths lab Qs C G) {e : Sym2 V}
    (he : ∃ q ∈ Qs, e ∈ (G q).edgeSet) (hb : e ∉ P.B) : ∃! i, e ∈ pe (P.path i) := by
  obtain ⟨i, hi⟩ := ((P.cover e).mp he).resolve_left hb
  exact ⟨i, hi, fun _ hj => P.edge_unique hj hi⟩

end StarPaths
end EG.High

/-- info: 'EG.High.starPathsOfEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.starPathsOfEdges
