import FormalConjecturesUtil

/-! # Disjoint intercluster proxies for path endpoints

A vertex map sends a path, after collapsing repeated cluster labels, to a cluster-level
simple path. Path-disjoint edges permit injective assignment of new boundary edges for
these cluster hops, using only the smaller of the total path count and the old edge count
as the required capacity of each cluster pair.
-/

namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

variable {V K I : Type*}

/-- Replace each run of identical images by a single vertex and erase cycles in the
resulting walk. Every edge of the resulting simple path comes from an original edge. -/
lemma cluster_path {G : SimpleGraph V} (f : V → K) {u v : V} (p : G.Walk u v) :
    ∃ q : (completeGraph K).Walk (f u) (f v), q.IsPath ∧
      ∀ c ∈ q.edges, ∃ e ∈ p.edges, e.map f = c := by
  classical
  suffices hex : ∃ r : (completeGraph K).Walk (f u) (f v),
      ∀ c ∈ r.edges, ∃ e ∈ p.edges, e.map f = c by
    obtain ⟨r, h⟩ := hex
    exact ⟨r.bypass, r.bypass_isPath, fun c hc => h c (r.edges_bypass_subset_edges hc)⟩
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x y z h p ih =>
    obtain ⟨r, hr⟩ := ih
    by_cases hxy : f x = f y
    · refine ⟨r.copy hxy.symm rfl, ?_⟩
      intro c hc
      obtain ⟨e, he, hm⟩ := hr c (by simpa only [Walk.edges_copy] using hc)
      exact ⟨e, by simp [he], hm⟩
    · refine ⟨.cons ((top_adj _ _).mpr hxy) r, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨s(x, y), by simp, rfl⟩
      · obtain ⟨e, he, hm⟩ := hr c hc
        exact ⟨e, by simp [he], hm⟩

/-- Orient an unordered representative to match the desired direction along the cluster path. -/
lemma orient_proxy (f : V → K) {r s : K} {e : Sym2 V} (he : e.map f = s(r, s)) :
    ∃ x y, s(x, y) = e ∧ f x = r ∧ f y = s := by
  induction e using Sym2.ind with
  | h x y =>
    rcases Sym2.eq_iff.mp he with h | h
    · exact ⟨x, y, rfl, h⟩
    · exact ⟨y, x, Sym2.eq_swap, h.2, h.1⟩

/-- There is an injective choice from equally indexed target capacity sets if (1) their
sizes dominate each class of requests, and (2) each representative recovers its class. -/
lemma exists_fiber_injection {R A B : Type*} [Fintype A] (cls : B → R)
    (need : R → Finset A) (pool : R → Finset B)
    (hcls : ∀ r b, b ∈ pool r → cls b = r)
    (hcard : ∀ r, (need r).card ≤ (pool r).card) :
    ∃ F : (r : R) → need r → B,
      (∀ r a, F r a ∈ pool r) ∧ Function.Injective (fun z : (r : R) × need r => F z.1 z.2) := by
  classical
  let φ (r : R) : need r ↪ pool r :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb (by simpa only [Fintype.card_coe] using hcard r)).trans
        (Fintype.equivFin _).symm.toEmbedding)
  refine ⟨fun r a => φ r a, fun r a => (φ r a).property, ?_⟩
  rintro ⟨r, a⟩ ⟨s, b⟩ hab
  change ((φ r a : pool r) : B) = ((φ s b : pool s) : B) at hab
  have hrs := (hcls r _ (φ r a).property).symm.trans <| (congrArg cls hab).trans (hcls s _ (φ s b).property)
  subst s
  have hh := (φ r).injective (Subtype.ext hab)
  simp [hh]

/-- Pick cluster-level simple paths and distinct proxies, allocating only one slot per
(cluster pair, original path) and never more slots than original crossing edges. -/
lemma route_proxies [Fintype I] (G : SimpleGraph V) (f : V → K)
    {a b : I → V} (p : ∀ i, G.Walk (a i) (b i))
    (hd : Pairwise fun i j => Disjoint (p i).edges.toFinset (p j).edges.toFinset)
    (A : Finset (Sym2 V)) (hA : ∀ i, (p i).edges.toFinset ⊆ A)
    (J : Sym2 K → Finset (Sym2 V)) (hJ : ∀ c e, e ∈ J c → e.map f = c)
    (hcap : ∀ c, ¬c.IsDiag → min (Fintype.card I) ((A.filter (fun e => e.map f = c)).card) ≤ (J c).card) :
    ∃ q : ∀ i, (completeGraph K).Walk (f (a i)) (f (b i)), (∀ i, (q i).IsPath) ∧
      ∃ g : (i : I) → {c : Sym2 K // c ∈ (q i).edges} → Sym2 V,
        (∀ i c, g i c ∈ J c.1) ∧
        Function.Injective (fun z : (i : I) × {c : Sym2 K // c ∈ (q i).edges} => g z.1 z.2) := by
  classical
  choose q hq hsrc using fun i => cluster_path f (p i)
  refine ⟨q, hq, ?_⟩
  let needed (c : Sym2 K) : Finset I := univ.filter (fun i => c ∈ (q i).edges)
  have hN {i c} : i ∈ needed c ↔ c ∈ (q i).edges := by simp [needed]
  have hcon : ∀ c, (needed c).card ≤ (J c).card := by
    intro c
    by_cases h0 : needed c = ∅
    · simp [h0]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hnd := (completeGraph K).not_isDiag_of_mem_edgeSet ((q i₀).edges_subset_edgeSet (hN.mp hi₀))
    apply le_trans (le_min (Finset.card_le_univ _) ?_) (hcap c hnd)
    have hs (i : needed c) : ∃ e ∈ (p i.1).edges, Sym2.map f e = c := hsrc _ c (hN.mp i.2)
    choose sel hEdge hPair using hs
    let ψ (i : needed c) : (A.filter (fun e => Sym2.map f e = c)) :=
      ⟨sel i, mem_filter.mpr ⟨hA i.1 (List.mem_toFinset.mpr (hEdge i)), hPair i⟩⟩
    have hinj : Function.Injective ψ := by
      intro i j e
      apply Subtype.ext
      by_contra hne
      have hsij : sel i = sel j := congrArg Subtype.val e
      exact Finset.disjoint_left.mp (hd hne) (List.mem_toFinset.mpr (hEdge i))
        (List.mem_toFinset.mpr (hsij.symm ▸ hEdge j))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective ψ hinj
  obtain ⟨F, hF, injF⟩ := exists_fiber_injection (Sym2.map f) needed J hJ hcon
  refine ⟨fun i c => F c.1 ⟨i, hN.mpr c.2⟩, fun i c => hF _ _, ?_⟩
  rintro ⟨i, ⟨c, hc⟩⟩ ⟨j, ⟨d, hd'⟩⟩ eq
  have hea : (Sigma.mk c (⟨i, hN.mpr hc⟩ : needed c)) = Sigma.mk d (⟨j, hN.mpr hd'⟩ : needed d) := injF eq
  have hcd := congrArg Sigma.fst hea
  have hij := congrArg (fun e : (k : Sym2 K) × needed k => e.snd.val) hea
  dsimp at hcd hij
  subst d; subst j; rfl

/-- Vertex incidence bound for a collection of distinct representatives: in the pool of
representatives of class `{i,j}` at most `L` edges use a given vertex. Only at most `|K|`
classes can actually meet it, regardless of the size of the whole request family. -/
lemma proxy_load {Z : Type*} [Fintype Z] [Fintype K] (f : V → K) (J : Sym2 K → Finset (Sym2 V))
    (g : Z → Sym2 V) (hg : Function.Injective g)
    (hc : ∀ z, g z ∈ J ((g z).map f)) (v : V) (L : ℕ)
    (hd : ∀ k, ((J s(f v,k)).filter (fun e => v ∈ e)).card ≤ L) :
    (univ.filter (fun z => v ∈ g z)).card ≤ Fintype.card K * L := by
  classical
  let C (k : K) := (J s(f v,k)).filter (fun e => v ∈ e)
  calc
    _ ≤ (univ.biUnion C).card := Finset.card_le_card_of_injOn g (fun z hz => by
      obtain hv := (mem_filter.mp hz).2
      have hfv : f v ∈ (g z).map f := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
      obtain ⟨k, hk⟩ := Sym2.mem_iff_exists.mp hfv
      exact mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨hk ▸ hc z, hv⟩⟩) hg.injOn
    _ ≤ ∑ k : K, (C k).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : K, L := Finset.sum_le_sum fun k _ => hd k
    _ = _ := by simp

end Erdos184Aux
