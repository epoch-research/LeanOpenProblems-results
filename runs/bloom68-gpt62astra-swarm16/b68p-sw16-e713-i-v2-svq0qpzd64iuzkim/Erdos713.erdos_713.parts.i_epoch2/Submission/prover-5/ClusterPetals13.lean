import FormalConjecturesUtil

/-!
# Embedding square-book petals over a cluster cover

Each page has a prescribed cluster for its first new vertex. We reserve the
core, match the pages to first vertices separately in each cluster, and then
reserve all these vertices before matching the pages to common neighbors.
-/

namespace Erdos713.ClusterLift

/-- Uniform-size case of Hall's theorem, after reserving a finite forbidden set. -/
private theorem hall_avoiding {I V : Type*} [Fintype I] (A : I → Finset V) (used : Finset V)
    (h : ∀ i, Fintype.card I + used.card ≤ (A i).card) :
    ∃ g : I ↪ V, ∀ i, g i ∈ A i ∧ g i ∉ used := by
  classical
  let avail (i : I) := A i \ used
  have hall (D : Finset I) : D.card ≤ (D.biUnion avail).card := by
    rcases D.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    calc
      D.card ≤ Fintype.card I := Finset.card_le_univ _
      _ ≤ (avail i).card := by
        have hsize := h i
        have hloss := Finset.card_le_card_sdiff_add_card (s := A i) (t := used)
        change _ ≤ (A i \ used).card
        omega
      _ ≤ (D.biUnion avail).card := Finset.card_le_card (Finset.subset_biUnion_of_mem avail hi)
  obtain ⟨g, hinj, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' avail).mp hall
  exact ⟨⟨g, hinj⟩, fun i ↦ Finset.mem_sdiff.mp (hmem i)⟩

/-- Different label fibers can match independently: a common representative
forces equality of the labels, and the matching within that fiber is injective. -/
private theorem hall_in_clusters {P V Q : Type*} [Fintype P] [DecidableEq Q]
    (label : P → Q) (S : Q → Finset V) (hS : Pairwise fun a b ↦ Disjoint (S a) (S b))
    (A : P → Finset V) (hA : ∀ p, A p ⊆ S (label p)) (used : Finset V)
    (h : ∀ p, Fintype.card {q : P // label q = label p} + used.card ≤ (A p).card) :
    ∃ g : P ↪ V, ∀ p, g p ∈ A p ∧ g p ∉ used := by
  have per_cluster (b : Q) : ∃ s : {q : P // label q = b} ↪ V,
      ∀ x, s x ∈ A x.val ∧ s x ∉ used := by
    apply hall_avoiding (fun x : {q : P // label q = b} ↦ A x.val) used
    rintro ⟨p, rfl⟩
    exact h p
  choose sel hsel using per_cluster
  let g (p : P) : V := sel (label p) ⟨p, rfl⟩
  have hg (p : P) : g p ∈ A p ∧ g p ∉ used := hsel (label p) ⟨p, rfl⟩
  have hg_eq (p : P) (b : Q) (heq : label p = b) : g p = sel b ⟨p, heq⟩ := by
    subst b
    rfl
  refine ⟨⟨g, ?_⟩, hg⟩
  intro p q hpq
  have hlabel : label p = label q := by
    by_contra hne
    exact Finset.disjoint_left.mp (hS hne) (hA p (hg p).1) (hpq ▸ hA q (hg q).1)
  have heq : sel (label q) ⟨p, hlabel⟩ = sel (label q) ⟨q, rfl⟩ :=
    (hg_eq p (label q) hlabel).symm.trans hpq
  exact congrArg Subtype.val ((sel (label q)).injective heq)

/-- Extend an injectively placed core by all square-book petals. For each page
`p`, the path runs `f (far p) — (p,false) — (p,true) — f (near p)`, and its
`false` vertex lies in the cluster of `near p`. All new vertices, across both
positions and all pages, are distinct from one another and from the core. -/
theorem embed_petals {V C P Q : Type*} [Fintype V] [Fintype C] [Fintype P] [DecidableEq Q]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Q → Finset V) (hS : Pairwise fun a b ↦ Disjoint (S a) (S b))
    (f : C ↪ V) (lam : C → Q) (hf : ∀ i, f i ∈ S (lam i)) (near far : P → C)
    (hload : ∀ p, Fintype.card {q : P // lam (near q) = lam (near p)} + Fintype.card C ≤
      ((S (lam (near p))).filter (G.Adj (f (far p)))).card)
    (hcodeg : ∀ b, ∀ u ∈ S b, ∀ v ∈ S b, u ≠ v →
      Fintype.card C + 2 * Fintype.card P ≤ Fintype.card (G.commonNeighbors u v)) :
    ∃ e : C ⊕ (P × Bool) ↪ V, (∀ i, e (Sum.inl i) = f i) ∧
      ∀ p, e (Sum.inr (p, false)) ∈ S (lam (near p)) ∧
        G.Adj (f (far p)) (e (Sum.inr (p, false))) ∧
        G.Adj (f (near p)) (e (Sum.inr (p, true))) ∧
        G.Adj (e (Sum.inr (p, false))) (e (Sum.inr (p, true))) := by
  let : DecidableEq V := Classical.decEq V
  let core := Finset.univ.map f
  have hcore (i : C) : f i ∈ core := Finset.mem_map_of_mem f (Finset.mem_univ i)
  -- Match first vertices within each cluster, excluding the entire core.
  let A (p : P) := (S (lam (near p))).filter (G.Adj (f (far p)))
  obtain ⟨s, hs⟩ := hall_in_clusters (fun p ↦ lam (near p)) S hS A
    (fun p ↦ Finset.filter_subset _ _) core (by simpa only [core, Finset.card_map,
      Finset.card_univ] using hload)
  have hfirst (p : P) : s p ∈ S (lam (near p)) ∧ G.Adj (f (far p)) (s p) :=
    Finset.mem_filter.mp (hs p).1
  have hfs (i : C) (p : P) : f i ≠ s p := fun heq ↦ (hs p).2 (heq ▸ hcore i)
  -- Reserve both the core and all first vertices before choosing any mates.
  let slots := Finset.univ.map s
  have hslot (p : P) : s p ∈ slots := Finset.mem_map_of_mem s (Finset.mem_univ p)
  let used := core ∪ slots
  have hused : used.card ≤ Fintype.card C + Fintype.card P := by
    simpa only [core, slots, Finset.card_map, Finset.card_univ] using Finset.card_union_le core slots
  let common (p : P) := (G.commonNeighbors (f (near p)) (s p)).toFinset
  obtain ⟨t, ht⟩ := hall_avoiding common used (by
    intro p
    have hc := hcodeg _ _ (hf (near p)) _ (hfirst p).1 (hfs (near p) p)
    change _ ≤ (G.commonNeighbors (f (near p)) (s p)).toFinset.card
    rw [Set.toFinset_card]
    omega)
  have hmate (p : P) : G.Adj (f (near p)) (t p) ∧ G.Adj (s p) (t p) :=
    G.mem_commonNeighbors.mp (Set.mem_toFinset.mp (ht p).1)
  have hft (i : C) (p : P) : f i ≠ t p := fun heq ↦
    (ht p).2 (Finset.mem_union_left slots (heq ▸ hcore i))
  have hst (p q : P) : s p ≠ t q := fun heq ↦
    (ht q).2 (Finset.mem_union_right core (heq ▸ hslot p))
  -- In the sum representation of the two Bool layers, use `s` and `t` respectively.
  let layers : P × Bool ≃ P ⊕ P := (Equiv.prodComm P Bool).trans (Equiv.boolProdEquivSum P)
  let petal : P × Bool → V := Sum.elim s t ∘ layers
  have hpetal : Function.Injective petal :=
    (s.injective.sumElim t.injective hst).comp layers.injective
  have hfp (i : C) : ∀ x, f i ≠ petal x := by
    rintro ⟨p, _ | _⟩
    · exact hfs i p
    · exact hft i p
  refine ⟨⟨Sum.elim f petal, f.injective.sumElim hpetal hfp⟩, fun _ ↦ rfl, ?_⟩
  exact fun p ↦ ⟨(hfirst p).1, (hfirst p).2, (hmate p).1, (hmate p).2⟩

end Erdos713.ClusterLift
