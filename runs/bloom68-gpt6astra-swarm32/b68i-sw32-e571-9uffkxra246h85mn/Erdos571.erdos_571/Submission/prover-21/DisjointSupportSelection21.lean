import FormalConjecturesUtil

/-!
# Large auxiliary graphs with mutually disjoint witness supports

A bounded-rank family with bounded incidences and bounded endpoint-pair fibers
admits a large subfamily with both disjoint supports and distinct endpoints.
This is the finite conflict-selection step for anchored paths of any length.
-/

open Finset SimpleGraph

namespace Erdos571.DisjointSupportSelection21

open scoped Classical in
/-- Simultaneously select disjoint finite supports and distinct projected values.
The loss is bounded by the maximum number of conflicts of one witness. -/
theorem exists_disjoint_injective_selection {P V E : Type*}
    (s : Finset P) (support : P → Finset V) (edge : P → E) (r B C : ℕ)
    (hrank : ∀ p ∈ s, (support p).card ≤ r)
    (hvertex : ∀ v, (s.filter fun p => v ∈ support p).card ≤ B)
    (hedge : ∀ e, (s.filter fun p => edge p = e).card ≤ C) :
    ∃ t : Finset P, t ⊆ s ∧ (t : Set P).PairwiseDisjoint support ∧
      Set.InjOn edge (t : Set P) ∧ s.card ≤ (r * B + C) * t.card := by
  classical
  let good : Finset (Finset P) := s.powerset.filter fun t =>
    (t : Set P).PairwiseDisjoint support ∧ Set.InjOn edge (t : Set P)
  have hgood : good.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [good]
  obtain ⟨t, ht, hmax⟩ := good.exists_max_image Finset.card hgood
  have ht' : t ⊆ s ∧ (t : Set P).PairwiseDisjoint support ∧
      Set.InjOn edge (t : Set P) := by
    simpa [good] using ht
  refine ⟨t, ht'.1, ht'.2.1, ht'.2.2, ?_⟩
  have hcover : ∀ p ∈ s, ∃ q ∈ t,
      ¬ Disjoint (support p) (support q) ∨ edge p = edge q := by
    intro p hp
    by_contra hn
    push Not at hn
    have hpt : p ∉ t := by
      intro hpt
      exact (hn p hpt).2 rfl
    have hpair : ((insert p t : Finset P) : Set P).PairwiseDisjoint support := by
      rw [coe_insert]
      apply ht'.2.1.insert_of_notMem hpt
      intro q hq
      exact (hn q hq).1
    have hinj : Set.InjOn edge ((insert p t : Finset P) : Set P) := by
      rw [coe_insert, Set.injOn_insert hpt]
      refine ⟨ht'.2.2, ?_⟩
      rintro ⟨q, hq, heq⟩
      exact (hn q hq).2 heq.symm
    have hnew : insert p t ∈ good := by
      simp only [good, mem_filter, mem_powerset]
      exact ⟨insert_subset hp ht'.1, hpair, hinj⟩
    have hh := hmax (insert p t) hnew
    rw [card_insert_of_notMem hpt] at hh
    omega
  let covered (q : P) : Finset P :=
    ((support q).biUnion fun v => s.filter fun p => v ∈ support p) ∪
      (s.filter fun p => edge p = edge q)
  have hsub : s ⊆ t.biUnion covered := by
    intro p hp
    obtain ⟨q, hq, hc | he⟩ := hcover p hp
    · obtain ⟨v, hvp, hvq⟩ := not_disjoint_iff.mp hc
      refine mem_biUnion.mpr ⟨q, hq, mem_union.mpr (Or.inl ?_)⟩
      exact mem_biUnion.mpr ⟨v, hvq, mem_filter.mpr ⟨hp, hvp⟩⟩
    · exact mem_biUnion.mpr ⟨q, hq, mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp, he⟩))⟩
  have hcovered (q : P) (hq : q ∈ t) : (covered q).card ≤ r * B + C := by
    calc
      (covered q).card ≤
          ((support q).biUnion fun v => s.filter fun p => v ∈ support p).card +
            (s.filter fun p => edge p = edge q).card := card_union_le _ _
      _ ≤ (support q).card * B + C :=
        Nat.add_le_add (card_biUnion_le_card_mul _ _ _ (fun v _ => hvertex v)) (hedge _)
      _ ≤ r * B + C := Nat.add_le_add_right
        (Nat.mul_le_mul_right B (hrank q (ht'.1 hq))) C
  calc
    s.card ≤ (t.biUnion covered).card := card_le_card hsub
    _ ≤ ∑ q ∈ t, (covered q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ t, (r * B + C) := sum_le_sum hcovered
    _ = (r * B + C) * t.card := by simp [Nat.mul_comm]

/-- The graph represented by a finite family of ordered pairs. -/
def witnessGraph {P V : Type*} (t : Finset P) (left right : P → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ p ∈ t, e = s(left p, right p)}

lemma witnessGraph_edgeSet {P V : Type*} (t : Finset P) (left right : P → V)
    (hne : ∀ p ∈ t, left p ≠ right p) :
    (witnessGraph t left right).edgeSet = {e | ∃ p ∈ t, e = s(left p, right p)} := by
  rw [witnessGraph, edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, by simpa using hne p hp⟩

lemma witnessGraph_adj_iff {P V : Type*} (t : Finset P) (left right : P → V)
    (hne : ∀ p ∈ t, left p ≠ right p) (u v : V) :
    (witnessGraph t left right).Adj u v ↔
      ∃ p ∈ t, (u = left p ∧ v = right p) ∨ (u = right p ∧ v = left p) := by
  rw [← mem_edgeSet, witnessGraph_edgeSet t left right hne]
  simp only [Set.mem_ofPred_eq, Sym2.eq_iff]

lemma unordered_injOn_of_separated {P V : Type*} (t : Finset P) (left right : P → V)
    (hsep : ∀ p ∈ t, ∀ q ∈ t, left p ≠ right q)
    (hinj : Set.InjOn (fun p => (left p, right p)) (t : Set P)) :
    Set.InjOn (fun p => s(left p, right p)) (t : Set P) := by
  intro p hp q hq he
  rcases Sym2.eq_iff.mp he with h | h
  · exact hinj hp hq (Prod.ext h.1 h.2)
  · exact (hsep p hp q hq h.1).elim

/-- Bijection between witnesses and graph edges, for distinct unordered pairs. -/
noncomputable def witnessEdgeEquiv {P V : Type*}
    (t : Finset P) (left right : P → V)
    (hne : ∀ p ∈ t, left p ≠ right p)
    (hinj : Set.InjOn (fun p => s(left p, right p)) (t : Set P)) :
    t ≃ (witnessGraph t left right).edgeSet := by
  let f : t → (witnessGraph t left right).edgeSet := fun p =>
    ⟨s(left p, right p), by
      rw [witnessGraph_edgeSet t left right hne]
      exact ⟨p, p.prop, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q he
    apply Subtype.ext
    exact hinj p.prop q.prop (congrArg Subtype.val he)
  · rintro ⟨e, he⟩
    rw [witnessGraph_edgeSet t left right hne] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact ⟨⟨p, hp⟩, rfl⟩

@[simp] lemma witnessEdgeEquiv_val {P V : Type*}
    (t : Finset P) (left right : P → V)
    (hne : ∀ p ∈ t, left p ≠ right p)
    (hinj : Set.InjOn (fun p => s(left p, right p)) (t : Set P)) (p : t) :
    (witnessEdgeEquiv t left right hne hinj p).val = s(left p, right p) := rfl

open scoped Classical in
lemma witnessGraph_card_edges {P V : Type*} [Fintype V]
    (t : Finset P) (left right : P → V)
    (hne : ∀ p ∈ t, left p ≠ right p)
    (hinj : Set.InjOn (fun p => s(left p, right p)) (t : Set P)) :
    (witnessGraph t left right).edgeFinset.card = t.card := by
  classical
  rw [← card_edgeSet]
  simpa using (Fintype.card_congr (witnessEdgeEquiv t left right hne hinj)).symm

lemma witnessGraph_isBipartiteWith {P V : Type*}
    (t : Finset P) (left right : P → V) (L R : Set V)
    (hLR : Disjoint L R)
    (hroles : ∀ p ∈ t, left p ∈ L ∧ right p ∈ R) :
    (witnessGraph t left right).IsBipartiteWith L R := by
  have hne (p : P) (hp : p ∈ t) : left p ≠ right p := by
    intro he
    exact Set.disjoint_left.mp hLR (hroles p hp).1 (he ▸ (hroles p hp).2)
  refine ⟨hLR, ?_⟩
  intro u v huv
  obtain ⟨p, hp, h | h⟩ := (witnessGraph_adj_iff t left right hne u v).mp huv
  · exact Or.inl ⟨h.1.symm ▸ (hroles p hp).1, h.2.symm ▸ (hroles p hp).2⟩
  · exact Or.inr ⟨h.1.symm ▸ (hroles p hp).2, h.2.symm ▸ (hroles p hp).1⟩

open scoped Classical in
/-- A bounded-incidence family gives a large bipartite auxiliary graph. Its
edges have selected witnesses whose supports are globally pairwise disjoint. -/
theorem exists_graph_with_disjoint_supports {P V W : Type*} [Fintype V]
    (s : Finset P) (left right : P → V) (support : P → Finset W)
    (L R : Set V) (hLR : Disjoint L R)
    (hroles : ∀ p ∈ s, left p ∈ L ∧ right p ∈ R)
    (r B C : ℕ)
    (hrank : ∀ p ∈ s, (support p).card ≤ r)
    (hvertex : ∀ w, (s.filter fun p => w ∈ support p).card ≤ B)
    (hedge : ∀ e : V × V, (s.filter fun p => (left p, right p) = e).card ≤ C) :
    ∃ H : SimpleGraph V, ∃ witness : H.edgeSet ↪ P,
      H.IsBipartiteWith L R ∧
      (∀ e : H.edgeSet, witness e ∈ s ∧ e.val = s(left (witness e), right (witness e))) ∧
      (∀ e d : H.edgeSet, e ≠ d → Disjoint (support (witness e)) (support (witness d))) ∧
      s.card ≤ (r * B + C) * H.edgeFinset.card := by
  classical
  obtain ⟨t, hts, hdis, hinj, hcard⟩ :=
    exists_disjoint_injective_selection s support (fun p => (left p, right p)) r B C
      hrank hvertex (fun e => by
        convert hedge e using 1
        congr 1
        ext p
        simp)
  have htroles (p : P) (hp : p ∈ t) : left p ∈ L ∧ right p ∈ R :=
    hroles p (hts hp)
  have hsep : ∀ p ∈ t, ∀ q ∈ t, left p ≠ right q := by
    intro p hp q hq he
    exact Set.disjoint_left.mp hLR (htroles p hp).1 (he ▸ (htroles q hq).2)
  have htne (p : P) (hp : p ∈ t) : left p ≠ right p := hsep p hp p hp
  have hti := unordered_injOn_of_separated t left right hsep hinj
  let e := witnessEdgeEquiv t left right htne hti
  let w : (witnessGraph t left right).edgeSet ↪ P :=
    e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨witnessGraph t left right, w,
    witnessGraph_isBipartiteWith t left right L R hLR htroles, ?_, ?_, ?_⟩
  · intro d
    refine ⟨hts (e.symm d).prop, ?_⟩
    have hh := congrArg Subtype.val (e.apply_symm_apply d)
    exact hh.symm
  · intro d f hdf
    have hw : w d ≠ w f := fun h => hdf (w.injective h)
    exact hdis (e.symm d).prop (e.symm f).prop hw
  · rwa [witnessGraph_card_edges t left right htne hti]

end Erdos571.DisjointSupportSelection21
