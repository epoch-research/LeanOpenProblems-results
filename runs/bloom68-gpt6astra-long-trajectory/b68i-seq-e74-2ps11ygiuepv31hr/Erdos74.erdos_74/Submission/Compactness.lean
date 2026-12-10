import Submission.Basic

/-!
# Finite-induced compactness and transport

Finite colorings are joined using Rado selection. The remaining lemmas bridge
restrictions that keep the ambient vertex type (`E74.on`) and induced graphs
whose vertices are subtypes. Transport helpers are in `E74.Compactness` to keep
them separate from the basic graph API.
-/

namespace E74

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v}

/-- A graph is `n`-colorable if each of its finite induced subgraphs is.
There is no positivity assumption on `n`, including when the vertex type is empty. -/
theorem colorable_of_finite_induced (G : SimpleGraph V) (n : ℕ)
    (h : ∀ s : Finset V, (G.induce (s : Set V)).Colorable n) : G.Colorable n := by
  classical
  let c (s : Finset V) : (G.induce (s : Set V)).Coloring (Fin n) := (h s).some
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V => Fin n)
    (fun s x => c s x)
  refine ⟨Coloring.mk χ ?_⟩
  intro x y hxy
  obtain ⟨t, hst, ht⟩ := hχ {x, y}
  let x' : ({x, y} : Finset V) := ⟨x, by simp⟩
  let y' : ({x, y} : Finset V) := ⟨y, by simp⟩
  have hx := ht x'
  have hy := ht y'
  change χ x = c t (Set.inclusion hst x') at hx
  change χ y = c t (Set.inclusion hst y') at hy
  rw [hx, hy]
  exact (c t).valid hxy

namespace Compactness

/-- Restrict a native coloring, or extend it by a fixed color on isolated vertices.
The positivity hypothesis is necessary only for the extension. -/
theorem colorable_on_iff_induce (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (hn : 0 < n) : (on G A).Colorable n ↔ (G.induce A).Colorable n := by
  classical
  constructor
  · rintro ⟨c⟩
    exact ⟨Coloring.mk (fun x : A => c x) (fun {x y} hxy =>
      c.valid ⟨hxy, x.property, y.property⟩)⟩
  · rintro ⟨c⟩
    refine ⟨Coloring.mk (fun x => if hx : x ∈ A then c ⟨x, hx⟩ else ⟨0, hn⟩) ?_⟩
    intro x y hxy
    simpa only [dif_pos hxy.2.1, dif_pos hxy.2.2] using
      c.valid (show (G.induce A).Adj ⟨x, hxy.2.1⟩ ⟨y, hxy.2.2⟩ from hxy.1)

/-- Boolean bipartitions of a same-ambient restriction are exactly native
bipartitions of the corresponding induced graph. -/
theorem bip_on_iff_induce (G : SimpleGraph V) (A : Set V) :
    Bip (on G A) ↔ (G.induce A).IsBipartite := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Coloring.mk (fun x : A => finTwoEquiv.symm (c x)) ?_⟩
    intro x y hxy heq
    exact hc ⟨hxy, x.property, y.property⟩ (finTwoEquiv.symm.injective heq)
  · rintro ⟨c⟩
    refine ⟨fun x => if hx : x ∈ A then finTwoEquiv (c ⟨x, hx⟩) else false, ?_⟩
    intro x y hxy
    simp only [dif_pos hxy.2.1, dif_pos hxy.2.2]
    intro heq
    exact c.valid (show (G.induce A).Adj ⟨x, hxy.2.1⟩ ⟨y, hxy.2.2⟩ from hxy.1)
      (finTwoEquiv.injective heq)

/-- Finite same-ambient restrictions suffice for compactness when colors are nonempty. -/
theorem colorable_of_finite_on (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (h : ∀ s : Finset V, (on G (s : Set V)).Colorable n) : G.Colorable n :=
  colorable_of_finite_induced G n fun s => (colorable_on_iff_induce G s hn).mp (h s)

/-- In particular, finite induced three-colorings give a finite chromatic bound. -/
theorem chromaticNumber_le_three_of_finite_induced (G : SimpleGraph V)
    (h : ∀ s : Finset V, (G.induce (s : Set V)).Colorable 3) :
    G.chromaticNumber ≤ 3 :=
  (SimpleGraph.chromaticNumber_le_iff_colorable).mpr (colorable_of_finite_induced G 3 h)

/-- Pull back a finite collection of unordered pairs along an embedding.
Pairs outside the range are automatically discarded. -/
noncomputable def pullEdges (f : W ↪ V) (F : Finset (Sym2 V)) : Finset (Sym2 W) :=
  F.preimage (Sym2.map f) (Sym2.map.injective f.injective).injOn

@[simp] theorem mem_pullEdges (f : W ↪ V) (F : Finset (Sym2 V)) (e : Sym2 W) :
    e ∈ pullEdges f F ↔ Sym2.map f e ∈ F :=
  Finset.mem_preimage

/-- Pulling back cannot spend any additional edge-deletion budget. -/
theorem card_pullEdges_le (f : W ↪ V) (F : Finset (Sym2 V)) :
    (pullEdges f F).card ≤ F.card := by
  classical
  rw [pullEdges, Finset.card_preimage]
  exact Finset.card_filter_le _ _

/-- A Boolean coloring after edge deletion pulls back along an injective homomorphism. -/
theorem bipOff_pullback {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W ↪ V) (hf : ∀ ⦃x y⦄, H.Adj x y → G.Adj (f x) (f y))
    {F : Finset (Sym2 V)} (h : BipOff G F) : BipOff H (pullEdges f F) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun x => c (f x), ?_⟩
  intro x y hxy
  have hxy' := SimpleGraph.deleteEdges_adj.mp hxy
  apply hc
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hf hxy'.1, ?_⟩
  intro he
  exact hxy'.2 ((mem_pullEdges f F s(x, y)).mpr he)

/-- `HasCut` is contravariant for injective graph homomorphisms, without a
finiteness assumption on either vertex type. -/
theorem hasCut_of_injective_hom {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W ↪ V) (hf : ∀ ⦃x y⦄, H.Adj x y → G.Adj (f x) (f y))
    {k : ℕ} (h : HasCut G k) : HasCut H k := by
  obtain ⟨F, hF, hB⟩ := h
  exact ⟨pullEdges f F, (card_pullEdges_le f F).trans hF, bipOff_pullback f hf hB⟩

open scoped Classical in
/-- Push a deletion witness to the range of an embedding. Colors outside the
range are arbitrary, because those vertices are isolated. Only reflection of
adjacency is needed in this direction. -/
theorem bipOff_on_range {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W ↪ V) (hf : ∀ ⦃x y⦄, G.Adj (f x) (f y) → H.Adj x y)
    {F : Finset (Sym2 W)} (h : BipOff H F) :
    BipOff (on G (Set.range f)) (F.image (Sym2.map f)) := by
  classical
  obtain ⟨c, hc⟩ := h
  let d (x : V) : Bool := if hx : x ∈ Set.range f then c hx.choose else false
  have hd (x : W) : d (f x) = c x := by
    dsimp [d]
    split_ifs with hx
    · exact congrArg c (f.injective hx.choose_spec)
    · exact False.elim (hx ⟨x, rfl⟩)
  refine ⟨d, ?_⟩
  intro x y hxy
  obtain ⟨⟨hxy, hx, hy⟩, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hxy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [hd, hd]
  apply hc
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hf hxy, ?_⟩
  intro hab
  exact hnot (Finset.mem_image.mpr ⟨s(a, b), hab, rfl⟩)

/-- Pushing an edge witness to an embedded range also preserves its budget. -/
theorem hasCut_on_range {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W ↪ V) (hf : ∀ ⦃x y⦄, G.Adj (f x) (f y) → H.Adj x y)
    {k : ℕ} (h : HasCut H k) : HasCut (on G (Set.range f)) k := by
  classical
  obtain ⟨F, hF, hB⟩ := h
  exact ⟨F.image (Sym2.map f), (Finset.card_image_le).trans hF, bipOff_on_range f hf hB⟩

/-- An injective map preserving and reflecting adjacency transports `HasCut`
in both directions between its domain and its same-ambient range. -/
theorem hasCut_on_range_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (f : W ↪ V) (hf : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) (k : ℕ) :
    HasCut (on G (Set.range f)) k ↔ HasCut H k := by
  constructor
  · intro h
    exact hasCut_of_injective_hom (G := on G (Set.range f)) (H := H) f
      (fun {x y} hxy => ⟨(hf x y).mp hxy, ⟨x, rfl⟩, ⟨y, rfl⟩⟩) h
  · exact hasCut_on_range f (fun {x y} hxy => (hf x y).mpr hxy)

/-- Same-ambient and subtype-induced restrictions have precisely the same cut
budgets. This holds for arbitrary sets, not just finite sets or finite ambient types. -/
theorem hasCut_on_iff_induce (G : SimpleGraph V) (A : Set V) (k : ℕ) :
    HasCut (on G A) k ↔ HasCut (G.induce A) k := by
  have h := hasCut_on_range_iff G (G.induce A) (Function.Embedding.subtype (· ∈ A))
    (fun _ _ => Iff.rfl) k
  change HasCut (on G (Set.range (Subtype.val : A → V))) k ↔ HasCut (G.induce A) k at h
  simpa only [Subtype.range_val] using h

/-- The finite-induced version of `hasCut_on_iff_induce`. -/
theorem hasCut_on_finset_iff_induce (G : SimpleGraph V) (s : Finset V) (k : ℕ) :
    HasCut (on G (s : Set V)) k ↔ HasCut (G.induce (s : Set V)) k :=
  hasCut_on_iff_induce G s k

/-- Transport a local cut budget on any subset of an embedded graph to its image. -/
theorem hasCut_on_image_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (f : W ↪ V) (hf : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y))
    (A : Set W) (k : ℕ) : HasCut (on G (f '' A)) k ↔ HasCut (on H A) k := by
  let fA : A ↪ V := (Function.Embedding.subtype (· ∈ A)).trans f
  have hr : Set.range fA = f '' A := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have h := hasCut_on_range_iff G (H.induce A) fA (fun a b => hf a b) k
  rw [hr] at h
  exact h.trans (hasCut_on_iff_induce H A k).symm

/-- Local same-ambient cut budgets pass from a graph to an induced restriction
by taking the image under `Subtype.val`; the budget is unchanged. -/
theorem hasCut_on_induce_iff (G : SimpleGraph V) (A : Set V) (B : Set A) (k : ℕ) :
    HasCut (on (G.induce A) B) k ↔ HasCut (on G (Subtype.val '' B)) k :=
  (hasCut_on_image_iff G (G.induce A) (Function.Embedding.subtype (· ∈ A))
    (fun _ _ => Iff.rfl) B k).symm

/-- A bijective adjacency equivalence preserves all finite edge-deletion budgets. -/
theorem hasCut_iff_of_bijective (G : SimpleGraph V) (H : SimpleGraph W)
    (f : W → V) (hf : Function.Bijective f)
    (hadj : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) (k : ℕ) :
    HasCut G k ↔ HasCut H k := by
  have h := hasCut_on_range_iff G H ⟨f, hf.1⟩ hadj k
  change HasCut (on G (Set.range f)) k ↔ HasCut H k at h
  have hr : Set.range f = Set.univ := Set.range_eq_univ.mpr hf.2
  have hon : on G (Set.range f) = G := by
    ext x y
    simp [hr]
  simpa only [hon] using h

/-- The graph-isomorphism form of cut-budget invariance. -/
theorem hasCut_iso_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) (k : ℕ) : HasCut G k ↔ HasCut H k :=
  hasCut_iff_of_bijective G H e e.bijective (fun _ _ => e.map_adj_iff.symm) k

/-- Transfer a local budget depending on the exact cardinality of a finite
vertex set along an embedding. No monotonicity of the budget function is needed. -/
theorem finite_on_budget_of_embedding (G : SimpleGraph V) (H : SimpleGraph W)
    (f : W ↪ V) (hf : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) (b : ℕ → ℕ)
    (h : ∀ A : Set V, A.Finite → HasCut (on G A) (b A.ncard)) :
    ∀ A : Set W, A.Finite → HasCut (on H A) (b A.ncard) := by
  intro A hA
  apply (hasCut_on_image_iff G H f hf A (b A.ncard)).mp
  simpa only [Set.ncard_image_of_injective _ f.injective] using
    h (f '' A) (hA.image f)

/-- The finset formulation of transport for local budgets. -/
theorem finset_on_budget_of_embedding (G : SimpleGraph V) (H : SimpleGraph W)
    (f : W ↪ V) (hf : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) (b : ℕ → ℕ)
    (h : ∀ s : Finset V, HasCut (on G (s : Set V)) (b s.card)) :
    ∀ s : Finset W, HasCut (on H (s : Set W)) (b s.card) := by
  classical
  intro s
  apply (hasCut_on_image_iff G H f hf (s : Set W) (b s.card)).mp
  simpa only [Finset.coe_image, Finset.card_image_of_injective _ f.injective] using
    h (s.image f)

/-- Finite-subset local budgets are inherited by every induced graph. -/
theorem finite_on_budget_induce (G : SimpleGraph V) (A : Set V) (b : ℕ → ℕ)
    (h : ∀ B : Set V, B.Finite → HasCut (on G B) (b B.ncard)) :
    ∀ B : Set A, B.Finite → HasCut (on (G.induce A) B) (b B.ncard) :=
  finite_on_budget_of_embedding G (G.induce A) (Function.Embedding.subtype (· ∈ A))
    (fun _ _ => Iff.rfl) b h

/-- Finset-indexed local budgets are inherited by every induced graph. -/
theorem finset_on_budget_induce (G : SimpleGraph V) (A : Set V) (b : ℕ → ℕ)
    (h : ∀ s : Finset V, HasCut (on G (s : Set V)) (b s.card)) :
    ∀ s : Finset A, HasCut (on (G.induce A) (s : Set A)) (b s.card) :=
  finset_on_budget_of_embedding G (G.induce A) (Function.Embedding.subtype (· ∈ A))
    (fun _ _ => Iff.rfl) b h

end Compactness

end E74
