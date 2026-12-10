import FormalConjecturesUtil

/-! Rooted powers and the disjoint-copy criterion. -/

open SimpleGraph

namespace Erdos571
namespace RootedPower

variable {V W I : Type*}

/-- Root vertices occur once; nonroot vertices occur once in each petal. -/
abbrev Vertex (R : Set V) (I : Type*) := R ⊕ (I × {v : V // v ∉ R})

/-- Forget the petal of a vertex. -/
def original (R : Set V) : Vertex R I → V
  | .inl r => r.1
  | .inr iv => iv.2.1

/-- Two nonroot vertices may be adjacent only in the same petal. -/
def Adj (G : SimpleGraph V) (R : Set V) : Vertex R I → Vertex R I → Prop
  | .inl u, .inl v => G.Adj u.1 v.1
  | .inl u, .inr v => G.Adj u.1 v.2.1
  | .inr u, .inl v => G.Adj u.2.1 v.1
  | .inr u, .inr v => u.1 = v.1 ∧ G.Adj u.2.1 v.2.1

/-- Copies of `G` whose root sets are identified, with disjoint nonroot sets. -/
def graph (G : SimpleGraph V) (R : Set V) (I : Type*) : SimpleGraph (Vertex R I) where
  Adj := Adj G R
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact G.adj_symm h
    · exact G.adj_symm h
    · exact G.adj_symm h
    · exact ⟨h.1.symm, G.adj_symm h.2⟩⟩
  loopless := ⟨by
    intro u h
    cases u
    · exact G.irrefl h
    · exact G.irrefl h.2⟩

/-- The projection from a rooted power to the underlying graph. -/
def projection (G : SimpleGraph V) (R : Set V) (I : Type*) : graph G R I →g G where
  toFun := original R
  map_rel' := by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact h.2

theorem isBipartite {G : SimpleGraph V} (hG : G.IsBipartite)
    (R : Set V) (I : Type*) : (graph G R I).IsBipartite :=
  SimpleGraph.Colorable.of_hom (projection G R I) hG

/-- Place a vertex of the underlying graph into a specified petal. -/
noncomputable def inPetal (R : Set V) (i : I) (v : V) : Vertex R I := by
  classical
  exact if hv : v ∈ R then .inl ⟨v, hv⟩ else .inr (i, ⟨v, hv⟩)

@[simp] theorem original_inPetal (R : Set V) (i : I) (v : V) :
    original R (inPetal R i v) = v := by
  classical
  by_cases hv : v ∈ R <;> simp [inPetal, hv, original]

theorem inPetal_injective (R : Set V) (i : I) : Function.Injective (inPetal R i) := by
  intro u v h
  have := congrArg (original R) h
  simpa using this

/-- Every petal is an injective copy of the underlying graph. -/
noncomputable def petalCopy (G : SimpleGraph V) (R : Set V) (i : I) :
    SimpleGraph.Copy G (graph G R I) where
  toHom := {
    toFun := inPetal R i
    map_rel' := by
      intro u v huv
      classical
      by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;>
        simp [graph, Adj, inPetal, hu, hv, huv]
  }
  injective' := inPetal_injective R i

@[simp] theorem petalCopy_apply (G : SimpleGraph V) (R : Set V) (i : I) (v : V) :
    petalCopy G R i v = inPetal R i v := rfl

/-- A rooted power contains its original graph whenever there is a petal. -/
theorem isContained (G : SimpleGraph V) (R : Set V) [Nonempty I] :
    G ⊑ graph G R I := ⟨petalCopy G R (Classical.choice inferInstance)⟩

section DisjointCopies

variable (G : SimpleGraph V) (H : SimpleGraph W) (R : Set V)
variable (c : I → SimpleGraph.Copy G H) (i₀ : I)

/-- Combine copies on their common root set. -/
def combine : Vertex R I → W
  | .inl r => c i₀ r.1
  | .inr iv => c iv.1 iv.2.1

variable (hroot : ∀ i r, r ∈ R → c i r = c i₀ r)
variable (hdisj : ∀ i j, i ≠ j → ∀ u v, u ∉ R → v ∉ R → c i u ≠ c j v)

include hroot hdisj in
theorem combine_injective : Function.Injective (combine G H R c i₀) := by
  intro x y h
  cases x with
  | inl r =>
    cases y with
    | inl s =>
      have hrs : r.1 = s.1 := (c i₀).injective h
      exact congrArg Sum.inl (Subtype.ext hrs)
    | inr jv =>
      rcases jv with ⟨j, v⟩
      have h' : c j r.1 = c j v.1 := by
        rw [hroot j r.1 r.2]
        exact h
      exact (v.2 ((c j).injective h' ▸ r.2)).elim
  | inr iu =>
    rcases iu with ⟨i, u⟩
    cases y with
    | inl s =>
      have h' : c i u.1 = c i s.1 := by
        rw [hroot i s.1 s.2]
        exact h
      exact (u.2 ((c i).injective h' ▸ s.2)).elim
    | inr jv =>
      rcases jv with ⟨j, v⟩
      by_cases hij : i = j
      · subst j
        have huv : u.1 = v.1 := (c i).injective h
        exact congrArg Sum.inr (Prod.ext rfl (Subtype.ext huv))
      · exact (hdisj i j hij u.1 v.1 u.2 v.2 h).elim

/-- Root-agreeing, internally disjoint copies form a copy of the rooted power. -/
def combinedCopy : SimpleGraph.Copy (graph G R I) H where
  toHom := {
    toFun := combine G H R c i₀
    map_rel' := by
      intro x y h
      cases x with
      | inl r =>
        cases y with
        | inl s => exact (c i₀).toHom.map_rel h
        | inr jv =>
          rcases jv with ⟨j, v⟩
          change H.Adj (c i₀ r.1) (c j v.1)
          rw [← hroot j r.1 r.2]
          exact (c j).toHom.map_rel h
      | inr iu =>
        rcases iu with ⟨i, u⟩
        cases y with
        | inl s =>
          change H.Adj (c i u.1) (c i₀ s.1)
          rw [← hroot i s.1 s.2]
          exact (c i).toHom.map_rel h
        | inr jv =>
          rcases jv with ⟨j, v⟩
          obtain ⟨hij, huv⟩ := h
          change i = j at hij
          subst j
          exact (c i).toHom.map_rel huv
  }
  injective' := combine_injective G H R c i₀ hroot hdisj

include hroot hdisj in
theorem isContained_of_disjointCopies : graph G R I ⊑ H :=
  ⟨combinedCopy G H R c i₀ hroot hdisj⟩

end DisjointCopies

/-- A rooted power occurs exactly when there is such a disjoint family of rooted copies. -/
theorem isContained_iff_disjointCopies {G : SimpleGraph V} {H : SimpleGraph W}
    (R : Set V) [Nonempty I] :
    graph G R I ⊑ H ↔
      ∃ c : I → SimpleGraph.Copy G H,
        (∀ i j r, r ∈ R → c i r = c j r) ∧
        (∀ i j, i ≠ j → ∀ u v, u ∉ R → v ∉ R → c i u ≠ c j v) := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨fun i => f.comp (petalCopy G R i), ?_, ?_⟩
    · intro i j r hr
      simp [SimpleGraph.Copy.comp_apply, inPetal, hr]
    · intro i j hij u v hu hv huv
      simp only [SimpleGraph.Copy.comp_apply, petalCopy_apply] at huv
      have heq := f.injective huv
      simp only [inPetal, dif_neg hu, dif_neg hv, Sum.inr.injEq, Prod.mk.injEq] at heq
      exact hij heq.1
  · rintro ⟨c, hroot, hdisj⟩
    let i₀ : I := Classical.choice inferInstance
    exact isContained_of_disjointCopies G H R c i₀ (fun i => hroot i i₀) hdisj

/-- The number of vertices in a finite rooted power. -/
theorem card_vertex (R : Set V) [Finite V] [Finite I] :
    Nat.card (Vertex R I) = Nat.card R + Nat.card I * Nat.card {v : V // v ∉ R} := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite I
  simp [Vertex, Nat.card_eq_fintype_card]

theorem inPetal_eq_iff (R : Set V) (i j : I) (u v : V) :
    inPetal R i u = inPetal R j v ↔ u = v ∧ (u ∈ R ∨ i = j) := by
  classical
  constructor
  · intro h
    have huv : u = v := by
      have := congrArg (original R) h
      simpa using this
    refine ⟨huv, ?_⟩
    subst v
    by_cases hu : u ∈ R
    · exact Or.inl hu
    · simp only [inPetal, dif_neg hu, Sum.inr.injEq, Prod.mk.injEq] at h
      exact Or.inr h.1
  · rintro ⟨rfl, hu | rfl⟩
    · simp [inPetal, hu]
    · rfl

/-- Send a dart into one petal. -/
noncomputable def petalDart (G : SimpleGraph V) (R : Set V) :
    I × G.Dart → (graph G R I).Dart :=
  fun id => (petalCopy G R id.1).toHom.mapDart id.2

theorem petalDart_injective (G : SimpleGraph V) (R : Set V) (hR : G.IsIndepSet R) :
    Function.Injective (petalDart G R : I × G.Dart → (graph G R I).Dart) := by
  rintro ⟨i, d⟩ ⟨j, e⟩ h
  have hf := congrArg (fun d : (graph G R I).Dart => d.fst) h
  have hs := congrArg (fun d : (graph G R I).Dart => d.snd) h
  change inPetal R i d.fst = inPetal R j e.fst at hf
  change inPetal R i d.snd = inPetal R j e.snd at hs
  obtain ⟨hfst, hfi⟩ := (inPetal_eq_iff R i j d.fst e.fst).mp hf
  obtain ⟨hsnd, hsi⟩ := (inPetal_eq_iff R i j d.snd e.snd).mp hs
  have hij : i = j := by
    rcases hfi with hf | hi
    · rcases hsi with hs | hi
      · exact (hR hf hs d.adj.ne d.adj).elim
      · exact hi
    · exact hi
  exact Prod.ext hij (SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd))

theorem petalDart_surjective (G : SimpleGraph V) (R : Set V) (hR : G.IsIndepSet R) :
    Function.Surjective (petalDart G R : I × G.Dart → (graph G R I).Dart) := by
  classical
  rintro ⟨⟨x, y⟩, hxy⟩
  cases x with
  | inl r =>
    cases y with
    | inl s =>
      have h : G.Adj r.1 s.1 := hxy
      exact (hR r.2 s.2 h.ne h).elim
    | inr jv =>
      rcases jv with ⟨j, v⟩
      refine ⟨(j, ⟨(r.1, v.1), hxy⟩), ?_⟩
      apply SimpleGraph.Dart.ext
      simp [petalDart, inPetal, r.2, v.2, SimpleGraph.Hom.mapDart]
  | inr iu =>
    rcases iu with ⟨i, u⟩
    cases y with
    | inl s =>
      refine ⟨(i, ⟨(u.1, s.1), hxy⟩), ?_⟩
      apply SimpleGraph.Dart.ext
      simp [petalDart, inPetal, u.2, s.2, SimpleGraph.Hom.mapDart]
    | inr jv =>
      rcases jv with ⟨j, v⟩
      obtain ⟨hij, huv⟩ := hxy
      change i = j at hij
      subst j
      refine ⟨(i, ⟨(u.1, v.1), huv⟩), ?_⟩
      apply SimpleGraph.Dart.ext
      simp [petalDart, inPetal, u.2, v.2, SimpleGraph.Hom.mapDart]

/-- If roots form an independent set, every dart belongs to a unique petal. -/
noncomputable def dartsEquiv (G : SimpleGraph V) (R : Set V) (hR : G.IsIndepSet R) :
    I × G.Dart ≃ (graph G R I).Dart :=
  Equiv.ofBijective (petalDart G R)
    ⟨petalDart_injective G R hR, petalDart_surjective G R hR⟩

open scoped Classical in
/-- With independent roots, a rooted power has one set of edges per petal. -/
theorem card_edges (G : SimpleGraph V) (R : Set V) [Fintype V] [Fintype I]
    (hR : G.IsIndepSet R) :
    (graph G R I).edgeFinset.card = Fintype.card I * G.edgeFinset.card := by
  have h := Fintype.card_congr (dartsEquiv G R hR (I := I))
  rw [Fintype.card_prod, G.dart_card_eq_twice_card_edges,
    (graph G R I).dart_card_eq_twice_card_edges] at h
  nlinarith

/-- Send an unoriented edge into a petal. -/
noncomputable def petalEdge (G : SimpleGraph V) (R : Set V) :
    I × G.edgeSet → (graph G R I).edgeSet :=
  fun ie => (petalCopy G R ie.1).mapEdgeSet ie.2

private theorem exists_dart_edge (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ d : G.Dart, d.edge = e.1 := by
  rcases e with ⟨e, he⟩
  obtain ⟨u, v⟩ := e
  exact ⟨⟨(u, v), he⟩, rfl⟩

theorem petalEdge_injective (G : SimpleGraph V) (R : Set V) (hR : G.IsIndepSet R) :
    Function.Injective (petalEdge G R : I × G.edgeSet → (graph G R I).edgeSet) := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  obtain ⟨d, hd⟩ := exists_dart_edge G e
  obtain ⟨d', hd'⟩ := exists_dart_edge G f
  have heq : (petalDart G R (i, d)).edge = (petalDart G R (j, d')).edge := by
    have hv := congrArg Subtype.val h
    change Sym2.map (inPetal R i) e.1 = Sym2.map (inPetal R j) f.1 at hv
    change Sym2.map (inPetal R i) d.edge = Sym2.map (inPetal R j) d'.edge
    simpa only [hd, hd'] using hv
  have hij : i = j := by
    rcases (SimpleGraph.dart_edge_eq_iff _ _).mp heq with hde | hde
    · exact congrArg Prod.fst (petalDart_injective G R hR hde)
    · have h' : petalDart G R (i, d) = petalDart G R (j, d'.symm) := hde
      exact congrArg Prod.fst (petalDart_injective G R hR h')
  subst j
  exact Prod.ext rfl ((petalCopy G R i).mapEdgeSet.injective h)

theorem petalEdge_surjective (G : SimpleGraph V) (R : Set V) (hR : G.IsIndepSet R) :
    Function.Surjective (petalEdge G R : I × G.edgeSet → (graph G R I).edgeSet) := by
  intro e
  obtain ⟨d, hd⟩ := exists_dart_edge (graph G R I) e
  obtain ⟨⟨i, d'⟩, h⟩ := petalDart_surjective G R hR d
  refine ⟨(i, ⟨d'.edge, d'.edge_mem⟩), ?_⟩
  apply Subtype.ext
  change (petalDart G R (i, d')).edge = e.1
  rw [h, hd]

/-- Independent roots ensure that each edge has a unique petal index. -/
noncomputable def edgesEquiv (G : SimpleGraph V) (R : Set V) (hR : G.IsIndepSet R) :
    I × G.edgeSet ≃ (graph G R I).edgeSet :=
  Equiv.ofBijective (petalEdge G R)
    ⟨petalEdge_injective G R hR, petalEdge_surjective G R hR⟩

/-- Every vertex is the image of a vertex of some petal. -/
theorem exists_inPetal (R : Set V) [Nonempty I] (x : Vertex R I) :
    ∃ i v, x = inPetal R i v := by
  classical
  cases x with
  | inl r =>
    refine ⟨Classical.choice inferInstance, r.1, ?_⟩
    simp [inPetal, r.2]
  | inr iu =>
    exact ⟨iu.1, iu.2.1, by simp [inPetal, iu.2.2]⟩

/-- Nonempty root sets connect all the petals together. -/
theorem preconnected {G : SimpleGraph V} (hG : G.Preconnected)
    (R : Set V) (hR : R.Nonempty) [Nonempty I] : (graph G R I).Preconnected := by
  classical
  obtain ⟨r, hr⟩ := hR
  intro x y
  obtain ⟨i, u, rfl⟩ := exists_inPetal R x
  obtain ⟨j, v, rfl⟩ := exists_inPetal R y
  have hx := (hG u r).map (petalCopy G R i).toHom
  have hy := (hG r v).map (petalCopy G R j).toHom
  simp only [SimpleGraph.Copy.toHom_apply, petalCopy_apply] at hx hy
  have hmid : inPetal R i r = inPetal R j r := by simp [inPetal, hr]
  rw [hmid] at hx
  exact hx.trans hy

theorem connected {G : SimpleGraph V} (hG : G.Preconnected)
    (R : Set V) (hR : R.Nonempty) [Nonempty I] : (graph G R I).Connected where
  preconnected := preconnected hG R hR
  nonempty := by
    obtain ⟨r, hr⟩ := hR
    exact ⟨Sum.inl ⟨r, hr⟩⟩




/-- Rooted powers preserve inclusion of graphs on the same vertex set. -/
theorem mono {G H : SimpleGraph V} (h : G ≤ H) (R : Set V) (I : Type*) :
    graph G R I ≤ graph H R I := by
  intro u v huv
  cases u <;> cases v
  · exact h huv
  · exact h huv
  · exact h huv
  · exact ⟨huv.1, h huv.2⟩

/-- Identifying a single root in copies of a finite tree again gives a tree. -/
theorem isTree_singleton {G : SimpleGraph V} [Finite V] [Finite I] [Nonempty I]
    (hG : G.IsTree) (r : V) : (graph G ({r} : Set V) I).IsTree := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite I
  have hR : G.IsIndepSet ({r} : Set V) := by simp [SimpleGraph.IsIndepSet]
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨connected hG.connected.preconnected _ (Set.singleton_nonempty r), ?_⟩
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  have he : Nat.card (graph G ({r} : Set V) I).edgeSet =
      Nat.card I * Nat.card G.edgeSet := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (edgesEquiv G ({r} : Set V) hR).symm
  have hv := card_vertex ({r} : Set V) (I := I)
  have hn : Nat.card {v : V // v ∉ ({r} : Set V)} = Nat.card V - 1 := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hs : Nat.card ({r} : Set V) = 1 := by simp
  have hc' : Nat.card V - 1 = Nat.card G.edgeSet := by omega
  rw [he, hv, hn, hs, hc']
  omega

/-- Root-preserving graph isomorphisms induce isomorphisms of all rooted powers. -/
def congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : Set V) (S : Set W) (hroots : ∀ v, v ∈ R ↔ e v ∈ S) (I : Type*) :
    graph G R I ≃g graph H S I where
  toEquiv := Equiv.sumCongr
    (e.toEquiv.subtypeEquiv hroots)
    (Equiv.prodCongr (Equiv.refl I)
      (e.toEquiv.subtypeEquiv (fun v => (hroots v).not)))
  map_rel_iff' := by
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact e.map_adj_iff
      | inr v => exact e.map_adj_iff
    | inr u =>
      cases v with
      | inl v => exact e.map_adj_iff
      | inr v => exact and_congr Iff.rfl e.map_adj_iff

theorem extremalNumber_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : Set V) (S : Set W) (hroots : ∀ v, v ∈ R ↔ e v ∈ S) (I : Type*) (n : ℕ) :
    extremalNumber n (graph G R I) = extremalNumber n (graph H S I) :=
  SimpleGraph.extremalNumber_congr_right (congr e R S hroots I)

/-- Increasing the set of petals gives a subgraph copy of a rooted power. -/
def indexCopy {J : Type*} (G : SimpleGraph V) (R : Set V) (f : I ↪ J) :
    SimpleGraph.Copy (graph G R I) (graph G R J) where
  toHom := {
    toFun := Sum.map id (Prod.map f id)
    map_rel' := by
      intro u v h
      cases u with
      | inl u =>
        cases v with
        | inl v => exact h
        | inr v => exact h
      | inr u =>
        cases v with
        | inl v => exact h
        | inr v => exact ⟨congrArg f h.1, h.2⟩
  }
  injective' := by
    exact (Function.Embedding.sumMap (Function.Embedding.refl R)
      (Function.Embedding.prodMap f (Function.Embedding.refl _))).injective

theorem isContained_of_le (G : SimpleGraph V) (R : Set V) {p q : ℕ} (hpq : p ≤ q) :
    graph G R (Fin p) ⊑ graph G R (Fin q) :=
  ⟨indexCopy G R (Fin.castLEEmb hpq)⟩

theorem extremalNumber_mono (G : SimpleGraph V) (R : Set V) (n : ℕ) :
    Monotone (fun p : ℕ => extremalNumber n (graph G R (Fin p))) := by
  intro p q hpq
  exact (isContained_of_le G R hpq).extremalNumber_le

end RootedPower
end Erdos571
