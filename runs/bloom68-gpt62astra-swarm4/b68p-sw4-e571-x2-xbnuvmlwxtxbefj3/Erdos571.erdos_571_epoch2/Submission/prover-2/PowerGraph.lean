import FormalConjecturesUtil

/-!
# Rooted graph powers and uniform bipartite packings

A power glues all roots and keeps every nonroot private to its copy. The edge labels of a
copy can be in arbitrary order. In a two-sided host, each copy determines one bit per edge;
a large enough family thus contains a subfamily with the same left and right endpoint maps.
The resulting **ordered** endpoint pairs are distinct across both copies and edge labels.

The edge count `b` is an independent parameter (in particular, one may take `b = a + s`).
-/

namespace Erdos571.PowerGraph

open Function SimpleGraph

abbrev Vertex (r a : ℕ) := Fin r ⊕ Fin a
abbrev PowerVertex (r a t : ℕ) := Fin r ⊕ (Fin t × Fin a)

variable {r a b t j : ℕ}

/-- An edge-labelled rooted graph. No root-root edge is allowed: such an edge would occur
in *every* copy and could not have a distinct tag in a packing. -/
structure Template (r a b : ℕ) where
  u : Fin b → Vertex r a
  v : Fin b → Vertex r a
  loopless : ∀ e, u e ≠ v e
  edge_injective : Injective (fun e ↦ s(u e, v e))
  has_nonroot : ∀ e, (u e).isRight ∨ (v e).isRight

/-- Include the `i`th copy; this fixes the roots. -/
def copyMap (i : Fin t) : Vertex r a → PowerVertex r a t := Sum.map id (Prod.mk i)

/-- Forget the copy index of a nonroot. -/
def forgetCopy : PowerVertex r a t → Vertex r a := Sum.map id Prod.snd

@[simp] theorem forgetCopy_copyMap (i : Fin t) (x : Vertex r a) :
    forgetCopy (copyMap i x) = x := by cases x <;> rfl

theorem copyMap_injective (i : Fin t) : Injective (copyMap (r := r) (a := a) i) :=
  (show LeftInverse forgetCopy (copyMap i) from forgetCopy_copyMap i).injective

private theorem index_eq_of_copyMap_eq {i k : Fin t} {x : Vertex r a} (hx : x.isRight)
    (h : copyMap i x = copyMap k x) : i = k := by
  cases x with
  | inl x => simp at hx
  | inr x => exact congrArg Prod.fst (Sum.inr.inj h)

namespace Template

variable (F : Template r a b)

/-- The undirected edge in the power indexed by a copy and a base edge. -/
def copyEdge (p : Fin t × Fin b) : Sym2 (PowerVertex r a t) :=
  s(copyMap p.1 (F.u p.2), copyMap p.1 (F.v p.2))

/-- Gluing roots neither identifies edge labels nor identifies edges of different copies. -/
theorem copyEdge_injective : Injective (F.copyEdge (t := t)) := by
  rintro ⟨i, e⟩ ⟨k, d⟩ h
  have hed : e = d := F.edge_injective (by
    simpa only [copyEdge, Sym2.map_mk, forgetCopy_copyMap] using congrArg (Sym2.map forgetCopy) h)
  subst d
  rcases Sym2.eq_iff.mp h with ⟨hu, hv⟩ | ⟨hu, _⟩
  · refine Prod.ext ?_ rfl
    rcases F.has_nonroot e with he | he
    · exact index_eq_of_copyMap_eq he hu
    · exact index_eq_of_copyMap_eq he hv
  · exact (F.loopless e (by simpa only [forgetCopy_copyMap] using congrArg forgetCopy hu)).elim

/-- The `t`-fold disjoint rooted power. -/
def G (t : ℕ) : SimpleGraph (PowerVertex r a t) :=
  SimpleGraph.fromRel fun x y ↦ ∃ i e, x = copyMap i (F.u e) ∧ y = copyMap i (F.v e)

/-- There are exactly the named edges, in either order. -/
theorem G_adj_iff {x y : PowerVertex r a t} : (F.G t).Adj x y ↔ ∃ i e,
    (x = copyMap i (F.u e) ∧ y = copyMap i (F.v e)) ∨
    (x = copyMap i (F.v e) ∧ y = copyMap i (F.u e)) := by
  constructor
  · rintro ⟨_, ⟨i, e, hx, hy⟩ | ⟨i, e, hy, hx⟩⟩
    · exact ⟨i, e, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨i, e, Or.inr ⟨hx, hy⟩⟩
  · rintro ⟨i, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(copyMap_injective i).ne (F.loopless e), Or.inl ⟨i, e, rfl, rfl⟩⟩
    · exact ⟨(copyMap_injective i).ne (F.loopless e).symm, Or.inr ⟨i, e, rfl, rfl⟩⟩

theorem copy_adj (i : Fin t) (e : Fin b) :
    (F.G t).Adj (copyMap i (F.u e)) (copyMap i (F.v e)) :=
  F.G_adj_iff.mpr ⟨i, e, Or.inl ⟨rfl, rfl⟩⟩

/-- A base bipartition colors the power independently of the copy index. -/
theorem isBipartite_G (color : Vertex r a → Fin 2)
    (hcolor : ∀ e, color (F.u e) ≠ color (F.v e)) (t : ℕ) : (F.G t).IsBipartite := by
  refine ⟨Coloring.mk (color ∘ forgetCopy) ?_⟩
  intro x y h
  rcases F.G_adj_iff.mp h with ⟨i, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simpa only [comp_apply, forgetCopy_copyMap] using hcolor e
  · simpa only [comp_apply, forgetCopy_copyMap] using (hcolor e).symm

/-- When the endpoints cover all base vertices, a nonempty power has no isolated vertices. -/
theorem not_isIsolated_G (hcover : ∀ x, ∃ e, x = F.u e ∨ x = F.v e) (ht : 0 < t)
    (x : PowerVertex r a t) : ¬ (F.G t).IsIsolated x := by
  obtain ⟨i, y, rfl⟩ : ∃ (i : Fin t) (y : Vertex r a), copyMap i y = x := by
    rcases x with x | ⟨i, y⟩
    · exact ⟨⟨0, ht⟩, .inl x, rfl⟩
    · exact ⟨i, .inr y, rfl⟩
  apply exists_adj_iff_not_isIsolated.mp
  obtain ⟨e, rfl | rfl⟩ := hcover y
  · exact ⟨_, F.copy_adj i e⟩
  · exact ⟨_, (F.copy_adj i e).symm⟩

end Template

variable {T : Type*}

/-- The simple bipartite host determined by any relation on the two parts. `E x y` tests
`x` in the left part against `y` in the right part; `E` itself need not be symmetric. -/
def host (E : T → T → Prop) : SimpleGraph (T ⊕ T) :=
  SimpleGraph.fromRel fun x y ↦ match x, y with
    | .inl l, .inr r => E l r
    | _, _ => False

@[simp] theorem host_inl_inr (E : T → T → Prop) (x y : T) :
    (host E).Adj (.inl x) (.inr y) ↔ E x y := by simp [host]

@[simp] theorem host_inr_inl (E : T → T → Prop) (x y : T) :
    (host E).Adj (.inr x) (.inl y) ↔ E y x := by simp [host]

@[simp] theorem host_not_inl_inl (E : T → T → Prop) (x y : T) :
    ¬ (host E).Adj (.inl x) (.inl y) := by simp [host]

@[simp] theorem host_not_inr_inr (E : T → T → Prop) (x y : T) :
    ¬ (host E).Adj (.inr x) (.inr y) := by simp [host]

theorem host_isBipartite (E : T → T → Prop) : (host E).IsBipartite := by
  refine ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ?_⟩
  rintro (x | x) (y | y) h <;> simp_all

/-- Any simple graph presented with these two sides and no same-side edges is the host
of its left-to-right adjacency relation. -/
theorem eq_host_of_parts (H : SimpleGraph (T ⊕ T))
    (hl : ∀ x y : T, ¬ H.Adj (.inl x) (.inl y)) (hr : ∀ x y : T, ¬ H.Adj (.inr x) (.inr y)) :
    H = host (fun x y ↦ H.Adj (.inl x) (.inr y)) := by
  ext (x | x) (y | y) <;> simp [hl, hr, H.adj_comm (.inr x) (.inl y)]

variable {I : Type*}

/-- Evaluation at a base vertex uses the shared roots and the chosen copy's placement. -/
abbrev atVertex (z : Fin r → T) (w : I → Fin a → T) (i : I) : Vertex r a → T :=
  Sum.elim z (w i)

/-- The ordered endpoint tuple for a copy/edge pair, after forgetting the side tags. -/
def U (left right : Fin b → Vertex r a) (z : Fin r → T) (w : I → Fin a → T)
    (p : I × Fin b) : T × T :=
  (atVertex z w p.1 (left p.2), atVertex z w p.1 (right p.2))

/-- A packing into `E` uses one orientation throughout and separates all ordered edge tuples,
not merely the edges *within* a placement. -/
structure IsPacking (E : T → T → Prop) (left right : Fin b → Vertex r a)
    (z : Fin r → T) (w : I → Fin a → T) : Prop where
  valid : ∀ i e, E (atVertex z w i (left e)) (atVertex z w i (right e))
  separate : Injective (U left right z w)

/-- For nonempty edge sets, separation also implies distinct placements. -/
theorem IsPacking.placement_injective {E : T → T → Prop} {left right : Fin b → Vertex r a}
    {z : Fin r → T} {w : I → Fin a → T} (h : IsPacking E left right z w) (hb : 0 < b) :
    Injective w := by
  intro i k hik
  let e : Fin b := ⟨0, hb⟩
  have he : U left right z w (i, e) = U left right z w (k, e) := by
    simp only [U, atVertex, hik]
  exact congrArg Prod.fst (h.separate he)

/-- Forget a side tag. This need *not* be injective on the vertices. -/
def coord : T ⊕ T → T := Sum.elim id id

/-- The root coordinates induced by the vertex map, independent of any copy. -/
def rootsOf (φ : PowerVertex r a t → T ⊕ T) (x : Fin r) : T := coord (φ (.inl x))

/-- Placements obtained by keeping copies with indices `σ`. -/
def placementsOf (φ : PowerVertex r a t → T ⊕ T) (σ : I → Fin t) (i : I) (x : Fin a) : T :=
  coord (φ (.inr (σ i, x)))

@[simp] theorem atVertex_placementsOf (φ : PowerVertex r a t → T ⊕ T) (σ : I → Fin t)
    (i : I) (x : Vertex r a) :
    atVertex (rootsOf φ) (placementsOf φ σ) i x = coord (φ (copyMap (σ i) x)) := by
  cases x <;> rfl

/-- Among `2^b * 2^j` good copies, embed the entire prefix type into one orientation fiber.
Using `Set (Fin j)` directly makes this independent of algebraic definitions of a prefix. -/
theorem uniform_subfamily (sig : Fin t → Fin b → Bool) (good : Finset (Fin t))
    (hsize : 2 ^ b * 2 ^ j ≤ good.card) :
    ∃ (o : Fin b → Bool) (σ : Set (Fin j) ↪ Fin t), ∀ i, σ i ∈ good ∧ sig (σ i) = o := by
  classical
  have h : (Finset.univ : Finset (Fin b → Bool)).card * 2 ^ j ≤ good.card := by
    simpa using hsize
  obtain ⟨o, _, ho⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := sig) (fun _ _ ↦ Finset.mem_univ _) Finset.univ_nonempty h
  let fiber := good.filter (fun k ↦ sig k = o)
  obtain ⟨ι⟩ : Nonempty (Set (Fin j) ↪ ↥fiber) :=
    Embedding.nonempty_of_card_le (by
      rw [Fintype.card_set, Fintype.card_fin, Fintype.card_coe]
      exact ho)
  exact ⟨o, ι.trans (Embedding.subtype (fun k ↦ k ∈ fiber)),
    fun i ↦ Finset.mem_filter.mp (ι i).property⟩

namespace Template

variable (F : Template r a b)

/-- `true` means that `u e` is on the left. -/
def left (o : Fin b → Bool) (e : Fin b) : Vertex r a := if o e then F.u e else F.v e

def right (o : Fin b → Bool) (e : Fin b) : Vertex r a := if o e then F.v e else F.u e

theorem oriented_copyEdge (o : Fin b → Bool) (i : Fin t) (e : Fin b) :
    s(copyMap i (F.left o e), copyMap i (F.right o e)) = F.copyEdge (i, e) := by
  cases h : o e <;> simp [left, right, h, copyEdge]

/-- Orientation bits observed in the two-sided host. -/
def orientation (φ : PowerVertex r a t → T ⊕ T) (i : Fin t) (e : Fin b) : Bool :=
  (φ (copyMap i (F.u e))).isLeft

/-- In a family already having uniform orientation, tagging the two coordinates left/right
recovers the images of the actual power vertices. Thus a tuple collision would be an edge
collision in the power. -/
theorem packing_of_orientation {E : T → T → Prop} (φ : PowerVertex r a t → T ⊕ T)
    (hφ : Injective φ) (o : Fin b → Bool) (σ : I ↪ Fin t)
    (ho : ∀ i, F.orientation φ (σ i) = o)
    (hE : ∀ i e, (host E).Adj (φ (copyMap (σ i) (F.u e))) (φ (copyMap (σ i) (F.v e)))) :
    IsPacking E (F.left o) (F.right o) (rootsOf φ) (placementsOf φ σ) := by
  let atV := atVertex (rootsOf φ) (placementsOf φ σ)
  have tagged (i : I) (e : Fin b) :
      φ (copyMap (σ i) (F.left o e)) = Sum.inl (atV i (F.left o e)) ∧
      φ (copyMap (σ i) (F.right o e)) = Sum.inr (atV i (F.right o e)) ∧
      E (atV i (F.left o e)) (atV i (F.right o e)) := by
    rw [← ho i]
    have h := hE i e
    cases hu : φ (copyMap (σ i) (F.u e)) <;> cases hv : φ (copyMap (σ i) (F.v e)) <;>
      simp_all [atV, left, right, orientation, coord]
  refine ⟨fun i e ↦ (tagged i e).2.2, ?_⟩
  rintro ⟨i, e⟩ ⟨k, d⟩ h
  have hl : copyMap (σ i) (F.left o e) = copyMap (σ k) (F.left o d) := by
    apply hφ
    rw [(tagged i e).1, (tagged k d).1]
    exact congrArg Sum.inl (congrArg Prod.fst h)
  have hr : copyMap (σ i) (F.right o e) = copyMap (σ k) (F.right o d) := by
    apply hφ
    rw [(tagged i e).2.1, (tagged k d).2.1]
    exact congrArg Sum.inr (congrArg Prod.snd h)
  have hp : (σ i, e) = (σ k, d) := F.copyEdge_injective (by
    rw [← F.oriented_copyEdge o, ← F.oriented_copyEdge o, hl, hr])
  exact Prod.ext (σ.injective (congrArg Prod.fst hp)) (congrArg (fun p : Fin t × Fin b ↦ p.2) hp)

/-- Pure packing lemma. Only the copies in `good` have to send edges into the host relation.
The conclusion gives the actual subfamily embedding, not just its size. -/
theorem exists_packing_of_map_on {E : T → T → Prop} (φ : PowerVertex r a t → T ⊕ T)
    (hφ : Injective φ) (good : Finset (Fin t)) (hsize : 2 ^ b * 2 ^ j ≤ good.card)
    (hE : ∀ i ∈ good, ∀ e, (host E).Adj (φ (copyMap i (F.u e))) (φ (copyMap i (F.v e)))) :
    ∃ (o : Fin b → Bool) (σ : Set (Fin j) ↪ Fin t),
      (∀ i, σ i ∈ good ∧ F.orientation φ (σ i) = o) ∧
      IsPacking E (F.left o) (F.right o) (rootsOf φ) (placementsOf φ σ) := by
  obtain ⟨o, σ, hσ⟩ := uniform_subfamily (F.orientation φ) good hsize
  exact ⟨o, σ, hσ, F.packing_of_orientation φ hφ o σ (fun i ↦ (hσ i).2)
    (fun i ↦ hE _ (hσ i).1)⟩

/-- A copy (not necessarily induced) of the power gives shared roots, one fixed pair of
oriented endpoint maps, and a packing indexed by all length-`j` binary prefixes. -/
theorem exists_packing_of_isContained {E : T → T → Prop} (hsize : 2 ^ b * 2 ^ j ≤ t)
    (h : F.G t ⊑ host E) :
    ∃ (o : Fin b → Bool) (z : Fin r → T) (w : Set (Fin j) → Fin a → T),
      IsPacking E (F.left o) (F.right o) z w := by
  obtain ⟨f⟩ := h
  obtain ⟨o, σ, _, hp⟩ := F.exists_packing_of_map_on (E := E) f f.injective Finset.univ
    (by simpa using hsize) (fun i _ e ↦ f.toHom.map_adj (F.copy_adj i e))
  exact ⟨o, rootsOf f, placementsOf f σ, hp⟩

/-- The graph-free conclusion used when another argument rules out all finite packings. -/
theorem free_of_no_packing {E : T → T → Prop} (hsize : 2 ^ b * 2 ^ j ≤ t)
    (hno : ∀ (o : Fin b → Bool) (z : Fin r → T) (w : Set (Fin j) → Fin a → T),
      ¬ IsPacking E (F.left o) (F.right o) z w) : (F.G t).Free (host E) := by
  intro h
  obtain ⟨o, z, w, hp⟩ := F.exists_packing_of_isContained hsize h
  exact hno o z w hp

end Template

end Erdos571.PowerGraph
