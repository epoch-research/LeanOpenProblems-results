import Submission.RootedPowerFamily

/-!
# Padding by isolated vertices

If the forbidden pattern has no isolated vertices, every copy in a graph
obtained by mapping `G` along an injection lands in the image of `G`.  This
works for non-induced copies and disconnected patterns as well.  We use it
to preserve single-graph freeness, the full exact overlap-family freeness,
and strict bounds on every ordered rooted-copy fibre.  Edge counts are
unchanged, and bipartiteness is preserved.

The all-orders dense transfer below starts from seeds of comparable order;
it does **not** assert the existence of those seeds.  The non-isolation
hypothesis is essential, as witnessed by the final counterexample.
-/

open Finset
open scoped Classical
open E571TreeCount

namespace E571RootedPower

variable {A V X : Type*}

/-- Every vertex of a copy of a graph without isolated vertices lands in
the image of the unpadded host. -/
theorem copy_vertex_in_range (F : SimpleGraph A) (G : SimpleGraph V) (ι : V ↪ X)
    (hF : ∀ a, ∃ b, F.Adj a b) (f : F.Copy (G.map ι)) (a : A) :
    ∃ v : V, ι v = f a := by
  obtain ⟨b, hab⟩ := hF a
  obtain ⟨v, w, _, hv, _⟩ := (SimpleGraph.map_adj ι G _ _).mp (f.toHom.map_adj hab)
  exact ⟨v, hv⟩

/-- The unique preimage vertex of a copy in an isolated-vertex extension. -/
noncomputable def unpadVertex (F : SimpleGraph A) (G : SimpleGraph V) (ι : V ↪ X)
    (hF : ∀ a, ∃ b, F.Adj a b) (f : F.Copy (G.map ι)) (a : A) : V :=
  Classical.choose (copy_vertex_in_range F G ι hF f a)

@[simp] theorem embedding_unpadVertex (F : SimpleGraph A) (G : SimpleGraph V) (ι : V ↪ X)
    (hF : ∀ a, ∃ b, F.Adj a b) (f : F.Copy (G.map ι)) (a : A) :
    ι (unpadVertex F G ι hF f a) = f a :=
  Classical.choose_spec (copy_vertex_in_range F G ι hF f a)

/-- Pull a non-induced copy back through an isolated-vertex extension. -/
noncomputable def unpadCopy (F : SimpleGraph A) (G : SimpleGraph V) (ι : V ↪ X)
    (hF : ∀ a, ∃ b, F.Adj a b) (f : F.Copy (G.map ι)) : F.Copy G :=
  ⟨⟨unpadVertex F G ι hF f, by
    intro a b hab
    have hadj : (G.map ι).Adj (f a) (f b) := f.toHom.map_adj hab
    rw [← embedding_unpadVertex F G ι hF f a, ← embedding_unpadVertex F G ι hF f b] at hadj
    exact (SimpleGraph.map_adj_apply (G := G) (f := ι)).mp hadj⟩, by
    intro a b hab
    change unpadVertex F G ι hF f a = unpadVertex F G ι hF f b at hab
    apply f.injective
    change f a = f b
    rw [← embedding_unpadVertex F G ι hF f a, ← embedding_unpadVertex F G ι hF f b, hab]⟩

@[simp] theorem embedding_unpadCopy (F : SimpleGraph A) (G : SimpleGraph V) (ι : V ↪ X)
    (hF : ∀ a, ∃ b, F.Adj a b) (f : F.Copy (G.map ι)) (a : A) :
    ι (unpadCopy F G ι hF f a) = f a :=
  embedding_unpadVertex F G ι hF f a

/-- Pullback is injective on labelled graph copies. -/
theorem unpadCopy_injective (F : SimpleGraph A) (G : SimpleGraph V) (ι : V ↪ X)
    (hF : ∀ a, ∃ b, F.Adj a b) : Function.Injective (unpadCopy F G ι hF) := by
  intro f g h
  apply SimpleGraph.Copy.ext
  intro a
  calc
    f a = ι (unpadCopy F G ι hF f a) := (embedding_unpadCopy F G ι hF f a).symm
    _ = ι (unpadCopy F G ι hF g a) := congrArg ι (congrArg (fun c : F.Copy G => c a) h)
    _ = g a := embedding_unpadCopy F G ι hF g a

/-- Isolated padding preserves and reflects freeness for a pattern with no
isolated vertices.  No connectivity or finiteness hypothesis is needed. -/
theorem free_map_iff (F : SimpleGraph A) (G : SimpleGraph V) (ι : V ↪ X)
    (hF : ∀ a, ∃ b, F.Adj a b) : F.Free (G.map ι) ↔ F.Free G := by
  constructor
  · intro hfree hc
    obtain ⟨f⟩ := hc
    exact hfree ⟨(SimpleGraph.Embedding.map ι G).toCopy.comp f⟩
  · intro hfree hc
    obtain ⟨f⟩ := hc
    exact hfree ⟨unpadCopy F G ι hF f⟩

section Finite

variable [Fintype V] [DecidableEq V]

/-- A chosen injection into every target `Fin n` with at least `|V|` vertices. -/
noncomputable def padEmbedding (n : ℕ) (hn : Fintype.card V ≤ n) : V ↪ Fin n :=
  (Function.Embedding.nonempty_of_card_le (by simpa using hn)).some

/-- The actual `n`-vertex graph obtained by adding isolated vertices. -/
noncomputable def padGraph (G : SimpleGraph V) (n : ℕ) (hn : Fintype.card V ≤ n) :
    SimpleGraph (Fin n) := G.map (padEmbedding n hn)

/-- Every vertex outside the embedded original vertex set is isolated. -/
theorem padGraph_outside_isolated (G : SimpleGraph V) (n : ℕ) (hn : Fintype.card V ≤ n)
    (x : Fin n) (hx : x ∉ Set.range (padEmbedding n hn : V → Fin n)) :
    (padGraph G n hn).IsIsolated x := by
  intro y hxy
  obtain ⟨v, _, _, hv, _⟩ := (SimpleGraph.map_adj (padEmbedding n hn) G x y).mp hxy
  exact hx ⟨v, hv⟩

/-- Padding does not change the number of edges. -/
theorem padGraph_edges (G : SimpleGraph V) (n : ℕ) (hn : Fintype.card V ≤ n) :
    (padGraph G n hn).edgeFinset.card = G.edgeFinset.card := by
  classical
  have hh := SimpleGraph.card_edgeFinset_map (padEmbedding n hn) G
  convert hh using 1
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]
  rfl

/-- Padding preserves bipartiteness. -/
theorem padGraph_bipartite (G : SimpleGraph V) (n : ℕ) (hn : Fintype.card V ≤ n)
    (hG : G.IsBipartite) : (padGraph G n hn).IsBipartite :=
  hG.map (padEmbedding n hn)

/-- Padding preserves and reflects freeness of a graph without isolated vertices. -/
theorem padGraph_free_iff (F : SimpleGraph A) (G : SimpleGraph V) (n : ℕ)
    (hn : Fintype.card V ≤ n) (hF : ∀ a, ∃ b, F.Adj a b) :
    F.Free (padGraph G n hn) ↔ F.Free G :=
  free_map_iff F G (padEmbedding n hn) hF

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A nonempty rooted fibre in a padded host injects into one rooted fibre
of the original host.  The original tuple is chosen from the first copy,
so this remains valid even if the original vertex set is empty. -/
theorem tupleCopies_map_le_of_nonempty [Fintype X] [DecidableEq X]
    (T : SimpleGraph W) (G : SimpleGraph V) (ι : V ↪ X) (U : Finset W)
    (hT : ∀ w, ∃ w', T.Adj w w') (root : Root U → X)
    (hne : (tupleCopies T (G.map ι) U root).Nonempty) :
    ∃ root' : Root U → V,
      (tupleCopies T (G.map ι) U root).card ≤ (tupleCopies T G U root').card := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne
  let root' : Root U → V := fun r => unpadCopy T G ι hT f₀ r.val
  refine ⟨root', ?_⟩
  apply Finset.card_le_card_of_injOn (unpadCopy T G ι hT)
  · intro f hf
    apply (mem_tupleCopies T G U root' (unpadCopy T G ι hT f)).mpr
    intro r
    apply ι.injective
    calc
      ι (unpadCopy T G ι hT f r.val) = f r.val := embedding_unpadCopy T G ι hT f r.val
      _ = root r := (mem_tupleCopies T (G.map ι) U root f).mp hf r
      _ = f₀ r.val := ((mem_tupleCopies T (G.map ι) U root f₀).mp hf₀ r).symm
      _ = ι (root' r) := (embedding_unpadCopy T G ι hT f₀ r.val).symm
  · intro f _ g _ hfg
    exact unpadCopy_injective T G ι hT hfg

/-- A uniform *strict* ordered-root-fibre bound is preserved by adding any
number of isolated vertices, provided the bound parameter is positive. -/
theorem tupleCopies_map_lt [Fintype X] [DecidableEq X]
    (T : SimpleGraph W) (G : SimpleGraph V) (ι : V ↪ X) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (hT : ∀ w, ∃ w', T.Adj w w')
    (hbound : ∀ root : Root U → V, (tupleCopies T G U root).card < p) :
    ∀ root : Root U → X, (tupleCopies T (G.map ι) U root).card < p := by
  intro root
  by_cases hne : (tupleCopies T (G.map ι) U root).Nonempty
  · obtain ⟨root', hle⟩ := tupleCopies_map_le_of_nonempty T G ι U hT root hne
    exact lt_of_le_of_lt hle (hbound root')
  · have he : tupleCopies T (G.map ι) U root = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa only [he, Finset.card_empty] using hp

/-- Every member of the exact graph-copy family remains forbidden after
padding when the original pattern has no isolated vertices. -/
theorem padGraph_graphDistinctFamily_free (T : SimpleGraph W) (R : Finset W) (p : ℕ)
    (hT : ∀ w, ∃ w', T.Adj w w') (G : SimpleGraph V)
    (hfree : ∀ K ∈ graphDistinctFamily T R p, K.2.Free G)
    (n : ℕ) (hn : Fintype.card V ≤ n) :
    ∀ K ∈ graphDistinctFamily T R p, K.2.Free (padGraph G n hn) := by
  intro K hK
  exact (padGraph_free_iff K.2 G n hn (graphDistinctFamily_no_isolated T R p hT K hK)).mpr
    (hfree K hK)

/-- In particular, avoiding a positive disjoint power is preserved and
reflected by padding when the original pattern has no isolated vertices. -/
theorem padGraph_power_free_iff (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (hT : ∀ w, ∃ w', T.Adj w w')
    (G : SimpleGraph V) (n : ℕ) (hn : Fintype.card V ≤ n) :
    (graph T U p).Free (padGraph G n hn) ↔ (graph T U p).Free G :=
  padGraph_free_iff (graph T U p) G n hn (graph_no_isolated T U p hp hT)

/-- Uniform rooted-copy bounds, bipartiteness, and the edge count all survive
an explicit isolated padding to *every* order at least `|V(G)|`. -/
theorem padGraph_rootedCopy_properties (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (hp : 0 < p) (hT : ∀ w, ∃ w', T.Adj w w')
    (hbound : ∀ root : Root U → V, (tupleCopies T G U root).card < p)
    (n : ℕ) (hn : Fintype.card V ≤ n) :
    (∀ root : Root U → Fin n, (tupleCopies T (padGraph G n hn) U root).card < p) ∧
      (padGraph G n hn).edgeFinset.card = G.edgeFinset.card ∧
      (G.IsBipartite → (padGraph G n hn).IsBipartite) := by
  exact ⟨tupleCopies_map_lt T G (padEmbedding n hn) U p hp hT hbound,
    padGraph_edges G n hn, padGraph_bipartite G n hn⟩

end Finite

/-- A general all-`n` dense transfer from comparable forbidden-free seeds.
The seed order `m` may depend on `n`; the fixed forbidden graph and both
exponents do not.  The exact integral inequality is preserved with the
explicit multiplicative loss `C^a`. -/
theorem dense_all_n_from_comparable_seeds (F : SimpleGraph A)
    (hF : ∀ v, ∃ w, F.Adj v w) (N a b C D : ℕ)
    (hseed : ∀ n ≥ N, ∃ m : ℕ, ∃ G : SimpleGraph (Fin m),
      m ≤ n ∧ n ≤ C*m ∧ G.IsBipartite ∧ F.Free G ∧
        m^a ≤ D * G.edgeFinset.card^b) :
    ∀ n ≥ N, ∃ H : SimpleGraph (Fin n), H.IsBipartite ∧ F.Free H ∧
      n^a ≤ (C^a * D) * H.edgeFinset.card^b := by
  classical
  intro n hn
  obtain ⟨m, G, hmn, hnC, hbip, hfree, hedges⟩ := hseed n hn
  have hm : Fintype.card (Fin m) ≤ n := by simpa using hmn
  let H := padGraph G n hm
  refine ⟨H, padGraph_bipartite G n hm hbip,
    (padGraph_free_iff F G n hm hF).mpr hfree, ?_⟩
  have hpow : n^a ≤ C^a * m^a := by
    calc
      n^a ≤ (C*m)^a := Nat.pow_le_pow_left hnC a
      _ = C^a * m^a := mul_pow C m a
  have hcalc : n^a ≤ (C^a * D) * G.edgeFinset.card^b := by
    calc
      n^a ≤ C^a * m^a := hpow
      _ ≤ C^a * (D * G.edgeFinset.card^b) := Nat.mul_le_mul_left _ hedges
      _ = (C^a * D) * G.edgeFinset.card^b := by rw [mul_assoc]
  simpa only [H, padGraph_edges] using hcalc

/-- The same all-`n` dense transfer for the *entire* exact graph-copy overlap
family. -/
theorem dense_family_all_n_from_comparable_seeds
    {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (R : Finset W) (p : ℕ) (hT : ∀ v, ∃ w, T.Adj v w)
    (N a b C D : ℕ)
    (hseed : ∀ n ≥ N, ∃ m : ℕ, ∃ G : SimpleGraph (Fin m),
      m ≤ n ∧ n ≤ C*m ∧ G.IsBipartite ∧
        (∀ K ∈ graphDistinctFamily T R p, K.2.Free G) ∧
        m^a ≤ D * G.edgeFinset.card^b) :
    ∀ n ≥ N, ∃ H : SimpleGraph (Fin n), H.IsBipartite ∧
      (∀ K ∈ graphDistinctFamily T R p, K.2.Free H) ∧
      n^a ≤ (C^a * D) * H.edgeFinset.card^b := by
  classical
  intro n hn
  obtain ⟨m, G, hmn, hnC, hbip, hfree, hedges⟩ := hseed n hn
  have hm : Fintype.card (Fin m) ≤ n := by simpa using hmn
  let H := padGraph G n hm
  refine ⟨H, padGraph_bipartite G n hm hbip,
    padGraph_graphDistinctFamily_free T R p hT G hfree n hm, ?_⟩
  have hcalc : n^a ≤ (C^a * D) * G.edgeFinset.card^b := by
    calc
      n^a ≤ (C*m)^a := Nat.pow_le_pow_left hnC a
      _ = C^a * m^a := mul_pow C m a
      _ ≤ C^a * (D * G.edgeFinset.card^b) := Nat.mul_le_mul_left _ hedges
      _ = (C^a * D) * G.edgeFinset.card^b := by rw [mul_assoc]
  simpa only [H, padGraph_edges] using hcalc

/-- An indexed version with arbitrary finite vertex types, directly suited
to field-dependent constructions such as tagged affine spaces.  For each
large `n` one chooses a comparable seed index; padding produces an `n`-vertex
bipartite graph still avoiding the whole exact overlap family. -/
theorem dense_family_all_n_from_indexed_seeds
    {W I : Type*} [Fintype W] [DecidableEq W]
    (Z : I → Type*) [∀ i, Fintype (Z i)] (G : ∀ i, SimpleGraph (Z i))
    (T : SimpleGraph W) (R : Finset W) (p : ℕ) (hT : ∀ v, ∃ w, T.Adj v w)
    (N a b C D : ℕ)
    (hseed : ∀ n ≥ N, ∃ i : I,
      Fintype.card (Z i) ≤ n ∧ n ≤ C * Fintype.card (Z i) ∧ (G i).IsBipartite ∧
        (∀ K ∈ graphDistinctFamily T R p, K.2.Free (G i)) ∧
        (Fintype.card (Z i))^a ≤ D * (G i).edgeFinset.card^b) :
    ∀ n ≥ N, ∃ H : SimpleGraph (Fin n), H.IsBipartite ∧
      (∀ K ∈ graphDistinctFamily T R p, K.2.Free H) ∧
      n^a ≤ (C^a * D) * H.edgeFinset.card^b := by
  classical
  intro n hn
  obtain ⟨i, hmn, hnC, hbip, hfree, hedges⟩ := hseed n hn
  let H := padGraph (G i) n hmn
  refine ⟨H, padGraph_bipartite (G i) n hmn hbip,
    padGraph_graphDistinctFamily_free T R p hT (G i) hfree n hmn, ?_⟩
  have hcalc : n^a ≤ (C^a * D) * (G i).edgeFinset.card^b := by
    calc
      n^a ≤ (C * Fintype.card (Z i))^a := Nat.pow_le_pow_left hnC a
      _ = C^a * (Fintype.card (Z i))^a := mul_pow C _ a
      _ ≤ C^a * (D * (G i).edgeFinset.card^b) := Nat.mul_le_mul_left _ hedges
      _ = (C^a * D) * (G i).edgeFinset.card^b := by rw [mul_assoc]
  simpa only [H, padGraph_edges] using hcalc

/-- Without the non-isolation hypothesis even adding one isolated vertex can
create a forbidden copy: `K₁` is free in the empty graph but not after
padding it to one vertex. -/
theorem isolated_forbidden_padding_counterexample :
    (⊥ : SimpleGraph (Fin 1)).Free (⊥ : SimpleGraph (Fin 0)) ∧
      ¬ (⊥ : SimpleGraph (Fin 1)).Free
        (padGraph (⊥ : SimpleGraph (Fin 0)) 1 (by simp)) := by
  constructor
  · rintro ⟨f⟩
    exact Fin.elim0 (f 0)
  · intro hfree
    apply hfree
    refine ⟨⟨⟨id, ?_⟩, Function.injective_id⟩⟩
    intro a b hab
    exact False.elim hab

end E571RootedPower
