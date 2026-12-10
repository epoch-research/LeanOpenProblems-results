import Submission.FiniteCertificate

/-!
# Transferring finite graph bounds and colorings

A deletion bound for every finite subgraph of a possibly infinite graph gives a
`CutBound` for every restriction of a finite graph mapping injectively into it.
The bound is indexed by the size of the restriction, not by the size of the
ambient finite graph. No monotonicity assumption on the bound is needed.

We also compare `onSet` with the usual induced graph and prove coloring
compactness from colorings of all finite induced graphs.
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v}

noncomputable section

/-- Removing the isolated vertices outside `S` does not change the bad edges,
after transporting edges along the subtype inclusion. -/
theorem badEdges_onSet_eq_image [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (p : V → Fin 2) :
    badEdges (onSet G S) p =
      (badEdges (G.induce (S : Set V)) (fun v => p v)).image
        (Sym2.map (fun v : (S : Set V) => (v : V))) := by
  classical
  ext e
  constructor
  · induction e using Sym2.inductionOn with
    | hf a b =>
        intro he
        obtain ⟨⟨hab, ha, hb⟩, hp⟩ := (mem_badEdges (onSet G S) p a b).1 he
        refine Finset.mem_image.mpr ⟨s((⟨a, ha⟩ : (S : Set V)), ⟨b, hb⟩), ?_, rfl⟩
        exact (mem_badEdges _ _ _ _).2 ⟨hab, hp⟩
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    induction d using Sym2.inductionOn with
    | hf a b =>
        obtain ⟨hab, hp⟩ := (mem_badEdges _ _ a b).1 hd
        exact (mem_badEdges _ _ _ _).2 ⟨⟨hab, a.property, b.property⟩, hp⟩

/-- Restricting a two-color assignment to `S` preserves its number of bad edges
in the graph supported on `S`. -/
theorem card_badEdges_onSet [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (p : V → Fin 2) :
    (badEdges (onSet G S) p).card =
      (badEdges (G.induce (S : Set V)) (fun v => p v)).card := by
  classical
  rw [badEdges_onSet_eq_image, Finset.card_image_of_injective]
  exact Sym2.map.injective Subtype.val_injective

/-- The whole-ambient and subtype versions of a finite restriction have the
same cut bounds. -/
theorem cutBound_onSet_iff_induce [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (k : ℕ) :
    CutBound (onSet G S) k ↔ CutBound (G.induce (S : Set V)) k := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨fun v => p v, (card_badEdges_onSet G S p) ▸ hp⟩
  · rintro ⟨q, hq⟩
    let p : V → Fin 2 := fun v => if hv : v ∈ S then q ⟨v, hv⟩ else 0
    have hp : (fun v : (S : Set V) => p v) = q := by
      funext v
      simp [p]
    refine ⟨p, ?_⟩
    rw [card_badEdges_onSet, hp]
    exact hq

/-- A finite graph mapping injectively into `G` inherits the deletion bound on
all its restrictions. The hypothesis is stated for `G.Subgraph`, so it can be
supplied directly by a bound on finite subgraph edge-bipartization distances.

Only edge preservation is required of the injection; it need not reflect edges.
The ambient vertex type of `G` need not be finite. -/
theorem cutBound_onSet_of_injective_hom_deletions [Fintype W]
    {G : SimpleGraph V} {F : SimpleGraph W} {f : ℕ → ℕ}
    (h : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
        E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.Colorable 2)
    (φ : F →g G) (hφ : Function.Injective φ) (T : Finset W) :
    CutBound (onSet F T) (f T.card) := by
  classical
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (φ '' (T : Set W))
  have hAfinite : A.verts.Finite := T.finite_toSet.image φ
  have hAcard : A.verts.ncard = T.card := by
    change (φ '' (T : Set W)).ncard = T.card
    rw [Set.ncard_image_of_injective _ hφ, Set.ncard_coe_finset]
  obtain ⟨E, _hEA, hEfinite, hEcard, ⟨c⟩⟩ := h A hAfinite
  have hmem {w : W} (hw : w ∈ T) : φ w ∈ (A.deleteEdges E).verts :=
    ⟨w, hw, rfl⟩
  let p : W → Fin 2 := fun w => if hw : w ∈ T then c ⟨φ w, hmem hw⟩ else 0
  have hbad : (badEdges (onSet F T) p).image (Sym2.map φ) ⊆ hEfinite.toFinset := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    induction d using Sym2.inductionOn with
    | hf a b =>
        obtain ⟨⟨hab, ha, hb⟩, hp⟩ := (mem_badEdges (onSet F T) p a b).1 hd
        apply hEfinite.mem_toFinset.mpr
        change s(φ a, φ b) ∈ E
        by_contra hnot
        have hadj : (A.deleteEdges E).coe.Adj ⟨φ a, hmem ha⟩ ⟨φ b, hmem hb⟩ :=
          ⟨⟨hmem ha, hmem hb, φ.map_rel hab⟩, hnot⟩
        apply c.valid hadj
        simpa [p, ha, hb] using hp
  refine ⟨p, ?_⟩
  calc
    (badEdges (onSet F T) p).card =
        ((badEdges (onSet F T) p).image (Sym2.map φ)).card :=
      (Finset.card_image_of_injective _ (Sym2.map.injective hφ)).symm
    _ ≤ hEfinite.toFinset.card := Finset.card_le_card hbad
    _ = E.ncard := (Set.ncard_eq_toFinset_card E hEfinite).symm
    _ ≤ f T.card := hAcard ▸ hEcard

/-- Version of the transfer theorem for a finite pullback `G.comap φ`. -/
theorem cutBound_comap_onSet_of_deletions [Fintype W]
    {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
        E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.Colorable 2)
    (φ : W → V) (hφ : Function.Injective φ) (T : Finset W) :
    CutBound (onSet (G.comap φ) T) (f T.card) :=
  cutBound_onSet_of_injective_hom_deletions h (SimpleGraph.Hom.comap φ G) hφ T

/-- The transfer needed when the finite ambient graph is induced on `S` in a
possibly infinite graph. Its local restriction to `T` has budget `f T.card`. -/
theorem cutBound_induce_onSet_of_deletions {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
        E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.Colorable 2)
    (S : Finset V) (T : Finset (S : Set V)) :
    CutBound (onSet (G.induce (S : Set V)) T) (f T.card) :=
  cutBound_comap_onSet_of_deletions h Subtype.val Subtype.val_injective T

/-- In a finite ambient graph, subgraph deletion bounds imply the corresponding
`CutBound` on every `onSet` restriction. -/
theorem cutBound_restriction_of_deletions [Fintype V]
    {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
        E.ncard ≤ f A.verts.ncard ∧ (A.deleteEdges E).coe.Colorable 2)
    (T : Finset V) : CutBound (onSet G T) (f T.card) :=
  cutBound_onSet_of_injective_hom_deletions h SimpleGraph.Hom.id Function.injective_id T

/-- Isolated vertices outside a restriction do not affect colorability as long
as at least one color is available. The ambient vertex type may be infinite. -/
theorem colorable_onSet_iff_induce (G : SimpleGraph V) (S : Finset V)
    {n : ℕ} (hn : 0 < n) :
    (onSet G S).Colorable n ↔ (G.induce (S : Set V)).Colorable n := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨Coloring.mk (fun v => c v) ?_⟩
    intro a b hab
    exact c.valid ⟨hab, a.property, b.property⟩
  · rintro ⟨c⟩
    let p : V → Fin n := fun v => if hv : v ∈ S then c ⟨v, hv⟩ else ⟨0, hn⟩
    refine ⟨Coloring.mk p ?_⟩
    intro a b hab
    obtain ⟨hab, ha, hb⟩ := hab
    simpa [p, ha, hb] using c.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab

/-- Coloring compactness: colorings of every finite induced subgraph with a
fixed finite number of colors give a coloring of the entire graph.

Rado selection produces an assignment agreeing with a finite coloring on every
pair of vertices, which is enough to check that every edge is properly colored.
This includes the case `n = 0`; no nonemptiness assumption on `V` is needed. -/
theorem colorable_of_finite_induced (G : SimpleGraph V) (n : ℕ)
    (h : ∀ S : Finset V, (G.induce (S : Set V)).Colorable n) : G.Colorable n := by
  classical
  let c (S : Finset V) : (G.induce (S : Set V)).Coloring (Fin n) := (h S).some
  obtain ⟨p, hp⟩ := Finset.rado_selection_subtype
    (β := fun _ : V => Fin n) (fun S v => c S v)
  refine ⟨Coloring.mk p ?_⟩
  intro a b hab
  obtain ⟨T, hT, hpT⟩ := hp {a, b}
  have ha : a ∈ T := hT (by simp)
  have hb : b ∈ T := hT (by simp)
  have hpa : p a = c T ⟨a, ha⟩ := hpT ⟨a, by simp⟩
  have hpb : p b = c T ⟨b, hb⟩ := hpT ⟨b, by simp⟩
  rw [hpa, hpb]
  exact (c T).valid hab

/-- A graph has a coloring with `n` colors exactly when all of its finite
induced subgraphs do. -/
theorem colorable_iff_finite_induced (G : SimpleGraph V) (n : ℕ) :
    G.Colorable n ↔ ∀ S : Finset V, (G.induce (S : Set V)).Colorable n := by
  constructor
  · intro h S
    exact h.of_hom (SimpleGraph.Embedding.induce (S : Set V)).toHom
  · exact colorable_of_finite_induced G n

/-- The three-color compactness bridge used after the finite graph argument. -/
theorem colorable_three_of_finite_induced (G : SimpleGraph V)
    (h : ∀ S : Finset V, (G.induce (S : Set V)).Colorable 3) : G.Colorable 3 :=
  colorable_of_finite_induced G 3 h

end
end Erdos74Counterexample
