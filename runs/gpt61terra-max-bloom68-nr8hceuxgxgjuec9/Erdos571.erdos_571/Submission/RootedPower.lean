import Submission.TreeCountGraphFamily

/-!
# A disjoint rooted power as an actual finite graph

`U` is the set of **nonroots**.  There is one vertex for each root and,
for every `i : Fin p`, one vertex for each nonroot tagged by `i`.
Edges are exactly those of the `p` canonical copies; graph containment is
mathlib's *non-induced* `SimpleGraph.Copy` containment.

For `p = 0` this definition retains the roots as isolated vertices.  For a
positive power it is the usual union of `p` copies of `T`, pairwise disjoint
away from the identified roots.  No bipartition of the roots is required:
the folding map to `T` shows that bipartiteness is inherited even when roots
are adjacent.
-/

open Finset
open scoped Classical

namespace E571RootedPower

variable {W V : Type*} [Fintype W] [DecidableEq W]

/-- The ordered, labelled roots are the vertices outside the nonroot set. -/
abbrev Root (U : Finset W) := {w : W // w ∉ U}

/-- One root vertex and `p` independently tagged nonroot vertices. -/
abbrev Vertex (U : Finset W) (p : ℕ) := Root U ⊕ (Fin p × ↥U)

/-- The number of labelled roots, hence the arity of an ordered root tuple. -/
theorem root_card (U : Finset W) : Fintype.card (Root U) = Fintype.card W - U.card := by
  simp only [Root, Fintype.card_subtype_compl, Fintype.card_coe]

/-- The exact number of vertices of the power, including the `p = 0` case. -/
theorem vertex_card (U : Finset W) (p : ℕ) :
    Fintype.card (Vertex U p) = Fintype.card W - U.card + p * U.card := by
  simp only [Vertex, Root, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- The `i`th injection of the pattern's vertices. -/
noncomputable def vertexCopy (U : Finset W) (p : ℕ) (i : Fin p) : W ↪ Vertex U p where
  toFun w := if h : w ∈ U then Sum.inr (i, ⟨w, h⟩) else Sum.inl ⟨w, h⟩
  inj' := by
    intro x y hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · simp only [hx, hy, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hxy
      exact hxy.2
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp only [hx, hy, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hxy
      exact hxy

@[simp] theorem vertexCopy_root (U : Finset W) (p : ℕ) (i : Fin p)
    (w : W) (hw : w ∉ U) : vertexCopy U p i w = Sum.inl ⟨w, hw⟩ := by
  change ((if h : w ∈ U then Sum.inr (i, ⟨w, h⟩) else Sum.inl ⟨w, h⟩) : Vertex U p) = _
  simp [hw]

@[simp] theorem vertexCopy_nonroot (U : Finset W) (p : ℕ) (i : Fin p)
    (w : W) (hw : w ∈ U) : vertexCopy U p i w = Sum.inr (i, ⟨w, hw⟩) := by
  change ((if h : w ∈ U then Sum.inr (i, ⟨w, h⟩) else Sum.inl ⟨w, h⟩) : Vertex U p) = _
  simp [hw]

/-- Forgetting the tag recovers the pattern vertex. -/
def fold (U : Finset W) (p : ℕ) : Vertex U p → W
  | .inl w => w.val
  | .inr iw => iw.2.val

@[simp] theorem fold_vertexCopy (U : Finset W) (p : ℕ) (i : Fin p) (w : W) :
    fold U p (vertexCopy U p i w) = w := by
  by_cases hw : w ∈ U
  · rw [vertexCopy_nonroot U p i w hw]
    rfl
  · rw [vertexCopy_root U p i w hw]
    rfl

/-- This characterizes *all* identifications: the same root is shared, while
a nonroot is shared only within the same copy. -/
theorem vertexCopy_eq_iff (U : Finset W) (p : ℕ) (i j : Fin p) (a b : W) :
    vertexCopy U p i a = vertexCopy U p j b ↔ a = b ∧ (a ∉ U ∨ i = j) := by
  constructor
  · intro h
    have hab : a = b := by
      have h' := congrArg (fold U p) h
      simpa only [fold_vertexCopy] using h'
    subst b
    refine ⟨rfl, ?_⟩
    by_cases ha : a ∈ U
    · right
      rw [vertexCopy_nonroot U p i a ha, vertexCopy_nonroot U p j a ha] at h
      exact (Prod.mk.inj (Sum.inr.inj h)).1
    · exact Or.inl ha
  · rintro ⟨rfl, h⟩
    rcases h with ha | rfl
    · rw [vertexCopy_root U p i a ha, vertexCopy_root U p j a ha]
    · rfl

/-- The canonical copies are distinct if there is a nonroot. -/
theorem vertexCopy_family_injective (U : Finset W) (p : ℕ) (hU : U.Nonempty) :
    Function.Injective (vertexCopy U p) := by
  obtain ⟨w, hw⟩ := hU
  intro i j hij
  have h := congrArg (fun e : W ↪ Vertex U p => e w) hij
  rcases ((vertexCopy_eq_iff U p i j w w).mp h).2 with hnot | heq
  · exact (hnot hw).elim
  · exact heq

/-- With at most one copy no nonroot is needed for distinctness. -/
theorem vertexCopy_family_injective_of_small_or_nonroot (U : Finset W) (p : ℕ)
    (h : p ≤ 1 ∨ U.Nonempty) : Function.Injective (vertexCopy U p) := by
  rcases h with hp | hU
  · intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · exact vertexCopy_family_injective U p hU

/-- The actual simple graph `T^p`: exactly the union of the copied edges. -/
noncomputable def graph (T : SimpleGraph W) (U : Finset W) (p : ℕ) :
    SimpleGraph (Vertex U p) :=
  E571TreeCount.overlapGraph T (vertexCopy U p)

/-- Characterization of power adjacency: no cross-copy edges are inserted. -/
theorem graph_adj_iff (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (x y : Vertex U p) :
    (graph T U p).Adj x y ↔
      ∃ i a b, T.Adj a b ∧ vertexCopy U p i a = x ∧ vertexCopy U p i b = y := Iff.rfl

/-- Nonroots belonging to different copies are never adjacent in the power.
This is stronger than merely saying that they are different vertices. -/
theorem nonroot_cross_nonadj (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (i j : Fin p) (hij : i ≠ j) (a b : W) (ha : a ∈ U) (hb : b ∈ U) :
    ¬ (graph T U p).Adj (vertexCopy U p i a) (vertexCopy U p j b) := by
  rintro ⟨k, x, y, _, hx, hy⟩
  have hxa := (vertexCopy_eq_iff U p k i x a).mp hx
  have hyb := (vertexCopy_eq_iff U p k j y b).mp hy
  have hxU : x ∈ U := by simpa only [hxa.1] using ha
  have hyU : y ∈ U := by simpa only [hyb.1] using hb
  have hki : k = i := hxa.2.resolve_left (fun h => h hxU)
  have hkj : k = j := hyb.2.resolve_left (fun h => h hyU)
  exact hij (hki.symm.trans hkj)

/-- The `i`th canonical copy, as mathlib's injective graph homomorphism. -/
noncomputable def canonicalCopy (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (i : Fin p) : T.Copy (graph T U p) :=
  ⟨⟨vertexCopy U p i, by
    intro a b hab
    exact ⟨i, a, b, hab, rfl, rfl⟩⟩, (vertexCopy U p i).injective⟩

@[simp] theorem canonicalCopy_apply (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (i : Fin p) (w : W) : canonicalCopy T U p i w = vertexCopy U p i w := rfl

/-- Folding maps each power edge back to an edge of `T`. -/
noncomputable def foldHom (T : SimpleGraph W) (U : Finset W) (p : ℕ) : graph T U p →g T where
  toFun := fold U p
  map_rel' := by
    rintro x y ⟨i, a, b, hab, rfl, rfl⟩
    simpa only [fold_vertexCopy] using hab

/-- Bipartiteness survives for **every** root set, even without assuming
that the roots are independent. -/
theorem graph_bipartite (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hT : T.IsBipartite) : (graph T U p).IsBipartite := by
  obtain ⟨color⟩ := hT
  exact ⟨color.comap (foldHom T U p)⟩

/-- For positive powers every vertex lies in one of the canonical copies. -/
theorem vertexCopy_covers (U : Finset W) (p : ℕ) (hp : 0 < p)
    (x : Vertex U p) : ∃ i w, vertexCopy U p i w = x := by
  cases x with
  | inl x =>
    refine ⟨⟨0, hp⟩, x.val, ?_⟩
    rw [vertexCopy_root U p _ x.val x.property]
  | inr x =>
    rcases x with ⟨i, x⟩
    refine ⟨i, x.val, ?_⟩
    rw [vertexCopy_nonroot U p i x.val x.property]

/-- If `T` has no isolated vertices then neither does a positive power. -/
theorem graph_no_isolated (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (hT : ∀ w, ∃ w', T.Adj w w') :
    ∀ x, ∃ y, (graph T U p).Adj x y := by
  intro x
  obtain ⟨i, w, rfl⟩ := vertexCopy_covers U p hp x
  obtain ⟨w', hw⟩ := hT w
  exact ⟨vertexCopy U p i w', ⟨i, w, w', hw, rfl, rfl⟩⟩

section RootCopies

variable [Fintype V] [DecidableEq V]

/-- The finite set of *labelled* copies of `T` with a prescribed ordered
root tuple.  Different graph homomorphisms count separately even when their
vertex/edge subgraphs happen to coincide. -/
noncomputable def tupleCopies (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (root : Root U → V) : Finset (T.Copy G) := by
  classical
  exact Finset.univ.filter (fun f => ∀ r : Root U, f r.val = root r)

@[simp] theorem mem_tupleCopies (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (root : Root U → V) (f : T.Copy G) :
    f ∈ tupleCopies T G U root ↔ ∀ r : Root U, f r.val = root r := by
  simp [tupleCopies]

/-- The same fibre indexed by a literally ordered `Fin r` tuple, using a
fixed enumeration of the root subtype.  The arity is `|W| - |U|`. -/
noncomputable def orderedTupleCopies (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (root : Fin (Fintype.card (Root U)) → V) : Finset (T.Copy G) :=
  tupleCopies T G U (root ∘ Fintype.equivFin (Root U))

@[simp] theorem mem_orderedTupleCopies (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (root : Fin (Fintype.card (Root U)) → V) (f : T.Copy G) :
    f ∈ orderedTupleCopies T G U root ↔
      ∀ r : Root U, f r.val = root (Fintype.equivFin (Root U) r) := by
  simp [orderedTupleCopies]

/-- The ordered-tuple count is exactly the function-based count already used
in `RootedEmbedding.lean`, when the tuple is the restriction of `root`. -/
theorem tupleCopies_card_eq_rootedCopies (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (root : W → V) :
    (tupleCopies T G U (fun r => root r.val)).card =
      (E571Rooted.rootedCopies T G U root).card := by
  classical
  let F : T.Copy G → (W → V) := fun f => f
  have hF : Function.Injective F := by
    intro f g heq
    apply SimpleGraph.Copy.ext
    intro w
    exact congrFun heq w
  have heq : (tupleCopies T G U (fun r => root r.val)).image F =
      E571Rooted.rootedCopies T G U root := by
    ext f
    constructor
    · intro hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      apply (E571Rooted.mem_rootedCopies T G U root _).mpr
      refine ⟨g.injective, ?_, ?_⟩
      · intro a b hab
        exact g.toHom.map_adj hab
      · intro w hw
        exact (mem_tupleCopies T G U _ g).mp hg ⟨w, hw⟩
    · intro hf
      obtain ⟨hinj, hadj, hroot⟩ := (E571Rooted.mem_rootedCopies T G U root f).mp hf
      let g : T.Copy G := ⟨⟨f, by intro a b hab; exact hadj a b hab⟩, hinj⟩
      refine Finset.mem_image.mpr ⟨g, ?_, rfl⟩
      apply (mem_tupleCopies T G U _ g).mpr
      intro r
      exact hroot r.val r.property
  rw [← heq, Finset.card_image_of_injective _ hF]

/-- Containing the power supplies `p` different labelled copies for the
ordered tuple obtained from the common root vertices.  The conclusion is
valid also for `p = 0`; for `p ≥ 2` a nonroot is necessary. -/
theorem card_tupleCopies_ge_of_power_copy (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (h : p ≤ 1 ∨ U.Nonempty)
    (g : (graph T U p).Copy G) :
    ∃ root : Root U → V, p ≤ (tupleCopies T G U root).card := by
  classical
  let root : Root U → V := fun r => g (Sum.inl r)
  let copies (i : Fin p) : T.Copy G := g.comp (canonicalCopy T U p i)
  have hmem (i : Fin p) : copies i ∈ tupleCopies T G U root := by
    apply (mem_tupleCopies T G U root (copies i)).mpr
    intro r
    change g (vertexCopy U p i r.val) = g (Sum.inl r)
    rw [vertexCopy_root U p i r.val r.property]
  have hinj : Function.Injective copies := by
    intro i j hij
    apply vertexCopy_family_injective_of_small_or_nonroot U p h
    apply Function.Embedding.ext
    intro w
    apply g.injective
    exact congrArg (fun f : T.Copy G => f w) hij
  let e : Fin p → ↥(tupleCopies T G U root) := fun i => ⟨copies i, hmem i⟩
  have he : Function.Injective e := by
    intro i j hij
    exact hinj (congrArg Subtype.val hij)
  refine ⟨root, ?_⟩
  have hc := Fintype.card_le_of_injective e he
  simpa only [Fintype.card_fin, Fintype.card_coe] using hc

/-- A strict bound for every ordered root tuple forbids the single disjoint
power graph (non-induced containment). -/
theorem graph_free_of_tupleCopies_lt (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (h : p ≤ 1 ∨ U.Nonempty)
    (hbound : ∀ root : Root U → V, (tupleCopies T G U root).card < p) :
    (graph T U p).Free G := by
  rintro ⟨g⟩
  obtain ⟨root, hc⟩ := card_tupleCopies_ge_of_power_copy T G U p h g
  exact (not_lt_of_ge hc) (hbound root)

/-- The same sufficient condition with literally ordered `Fin r` tuples.
It counts distinct labelled injective, adjacency-preserving maps. -/
theorem graph_free_of_orderedTupleCopies_lt (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (h : p ≤ 1 ∨ U.Nonempty)
    (hbound : ∀ root : Fin (Fintype.card (Root U)) → V,
      (orderedTupleCopies T G U root).card < p) :
    (graph T U p).Free G := by
  apply graph_free_of_tupleCopies_lt T G U p h
  intro root
  let e := Fintype.equivFin (Root U)
  have hh := hbound (root ∘ e.symm)
  have ht : (root ∘ e.symm) ∘ e = root := by
    funext r
    simp
  change (tupleCopies T G U ((root ∘ e.symm) ∘ e)).card < p at hh
  simpa only [ht] using hh

/-- For positive powers a graph copy also implies the exact existing
`HasRootedPower` predicate, which allows arbitrary nonroot overlaps. -/
theorem hasRootedPower_of_graph_copy (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (p : ℕ) (hp : 0 < p) (h : p ≤ 1 ∨ U.Nonempty)
    (g : (graph T U p).Copy G) : E571Rooted.HasRootedPower T G U p := by
  classical
  let i₀ : Fin p := ⟨0, hp⟩
  let maps : Fin p → W → V := fun i w => g (vertexCopy U p i w)
  let root : W → V := maps i₀
  refine ⟨root, maps, ?_, ?_⟩
  · intro i j hij
    apply vertexCopy_family_injective_of_small_or_nonroot U p h
    apply Function.Embedding.ext
    intro w
    exact g.injective (congrFun hij w)
  · intro i
    apply (E571Rooted.mem_rootedCopies T G U root (maps i)).mpr
    refine ⟨g.injective.comp (vertexCopy U p i).injective, ?_, ?_⟩
    · intro a b hab
      exact g.toHom.map_adj ⟨i, a, b, hab, rfl, rfl⟩
    · intro w hw
      apply congrArg g
      rw [vertexCopy_root U p i w hw, vertexCopy_root U p i₀ w hw]

/-- In the exact API of `RootedEmbedding.lean`, a uniform `C`-bound gives
freeness of the `(C+1)`st power. -/
theorem graph_free_of_rootedCopies_le (T : SimpleGraph W) (G : SimpleGraph V)
    (U : Finset W) (C : ℕ) (h : C + 1 ≤ 1 ∨ U.Nonempty)
    (hbound : ∀ root, (E571Rooted.rootedCopies T G U root).card ≤ C) :
    (graph T U (C+1)).Free G := by
  intro hcopy
  obtain ⟨g⟩ := hcopy
  exact E571Rooted.no_rootedPower_of_card_bound T G U C hbound
    (hasRootedPower_of_graph_copy T G U (C+1) (by omega) h g)

end RootCopies
end E571RootedPower
