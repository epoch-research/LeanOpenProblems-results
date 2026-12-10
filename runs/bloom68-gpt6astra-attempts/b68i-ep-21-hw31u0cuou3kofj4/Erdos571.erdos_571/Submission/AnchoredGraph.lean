import Submission.PathCounting
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Ordinary two-anchor subdivisions

`Tk B k` replaces each edge of a relation `B : U → W → Prop` by a
`k`-edge path and adds two *distinct* anchors, adjacent to the two old
classes. The meaningful length convention is `0 < k`. Containment below
is ordinary (`SimpleGraph.Copy`), not induced containment.

The disjoint sums distinguish every vertex role, even when `U = W`.
`PathCertificate.toCopy` is the interface for constructions in a host graph.
`isBipartite` supplies an explicit coloring for every length. `mapCopy` and
`toCompleteCopy` supply class-preserving functoriality. `LinkExpansion` models
reserved finite geometries; `Chain.toExpansionCopy` proves the exact `r*j+i`
chain construction, including zero remainder. No extremal or asymptotic
hypothesis is used in this module.
-/

namespace AnchoredGraph

variable {U W A : Type*}

/-- The edges of a bipartite relation, oriented from its first class. -/
abbrev Edge (B : U → W → Prop) := {e : U × W // B e.1 e.2}

/-- Old vertices, labelled replacement interiors, and the two anchors. -/
abbrev Vertex (B : U → W → Prop) (k : ℕ) :=
  (U ⊕ W) ⊕ ((Edge B × Fin (k - 1)) ⊕ Fin 2)

def left (B : U → W → Prop) (k : ℕ) (u : U) : Vertex B k := .inl (.inl u)
def right (B : U → W → Prop) (k : ℕ) (w : W) : Vertex B k := .inl (.inr w)
def inside (B : U → W → Prop) (k : ℕ) (e : Edge B) (t : Fin (k - 1)) :
    Vertex B k := .inr (.inl (e, t))
def anchor (B : U → W → Prop) (k : ℕ) (a : Fin 2) : Vertex B k := .inr (.inr a)

/-- The position of a labelled interior vertex on its replacement path. -/
def interiorIndex {k : ℕ} (t : Fin (k - 1)) : Fin (k + 1) :=
  ⟨t.val + 1, by have := t.isLt; omega⟩

@[simp] theorem interiorIndex_val {k : ℕ} (t : Fin (k - 1)) :
    (interiorIndex t).val = t.val + 1 := rfl

/-- The canonical vertex tuple for an old edge. -/
def pathVertex (B : U → W → Prop) (k : ℕ) (e : Edge B)
    (t : Fin (k + 1)) : Vertex B k :=
  if h0 : t.val = 0 then left B k e.val.1
  else if hk : t.val = k then right B k e.val.2
  else inside B k e ⟨t.val - 1, by have := t.isLt; omega⟩

@[simp] theorem pathVertex_zero (B : U → W → Prop) (k : ℕ) (e : Edge B) :
    pathVertex B k e 0 = left B k e.val.1 := by simp [pathVertex]

@[simp] theorem pathVertex_last (B : U → W → Prop) {k : ℕ} (hk : 0 < k)
    (e : Edge B) : pathVertex B k e (Fin.last k) = right B k e.val.2 := by
  simp [pathVertex, Nat.ne_of_gt hk]

@[simp] theorem pathVertex_interior (B : U → W → Prop) (k : ℕ)
    (e : Edge B) (t : Fin (k - 1)) :
    pathVertex B k e (interiorIndex t) = inside B k e t := by
  have hne : t.val + 1 ≠ k := by have := t.isLt; omega
  simp [pathVertex, interiorIndex, hne]

/-- Along a fixed replacement path, the positions are all different. -/
theorem pathVertex_injective (B : U → W → Prop) (k : ℕ) (e : Edge B) :
    Function.Injective (pathVertex B k e) := by
  let level : Vertex B k → ℕ := Sum.elim (Sum.elim (fun _ => 0) (fun _ => k))
    (Sum.elim (fun z => z.2.val + 1) (fun _ => 0))
  have hlevel (t : Fin (k + 1)) : level (pathVertex B k e t) = t.val := by
    dsimp [pathVertex]
    split_ifs with h0 hk
    · simpa [level, left] using h0.symm
    · simpa [level, right] using hk.symm
    · simp only [inside, level, Sum.elim_inr, Sum.elim_inl]
      omega
  intro t s h
  apply Fin.ext
  rw [← hlevel t, ← hlevel s, h]

/-- Generating directed edges: consecutive path positions and anchor edges. -/
def Step (B : U → W → Prop) (k : ℕ) (x y : Vertex B k) : Prop :=
  (∃ (e : Edge B) (i : Fin k),
    x = pathVertex B k e i.castSucc ∧ y = pathVertex B k e i.succ) ∨
  (∃ u, x = anchor B k 0 ∧ y = left B k u) ∨
  (∃ w, x = anchor B k 1 ∧ y = right B k w)

theorem step_irrefl (B : U → W → Prop) (k : ℕ) (x : Vertex B k) :
    ¬ Step B k x x := by
  rintro (⟨e, i, h, h'⟩ | ⟨u, h, h'⟩ | ⟨w, h, h'⟩)
  · have hi := pathVertex_injective B k e (h.symm.trans h')
    have := congrArg Fin.val hi
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  · have := h.symm.trans h'; simp [anchor, left] at this
  · have := h.symm.trans h'; simp [anchor, right] at this

/-- Ordinary `T_k(B)`. No edges other than the specified path/anchor edges
are added. Use `0 < k` for the subdivision interpretation. -/
def Tk (B : U → W → Prop) (k : ℕ) : SimpleGraph (Vertex B k) where
  Adj x y := Step B k x y ∨ Step B k y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => by simp only [or_self]; exact step_irrefl B k x⟩

@[simp] theorem tk_adj (B : U → W → Prop) (k : ℕ) (x y : Vertex B k) :
    (Tk B k).Adj x y ↔ Step B k x y ∨ Step B k y x := Iff.rfl

theorem path_adj (B : U → W → Prop) (k : ℕ) (e : Edge B) (i : Fin k) :
    (Tk B k).Adj (pathVertex B k e i.castSucc) (pathVertex B k e i.succ) :=
  Or.inl (Or.inl ⟨e, i, rfl, rfl⟩)

theorem anchor_left_adj (B : U → W → Prop) (k : ℕ) (u : U) :
    (Tk B k).Adj (anchor B k 0) (left B k u) :=
  Or.inl (Or.inr (Or.inl ⟨u, rfl, rfl⟩))

theorem anchor_right_adj (B : U → W → Prop) (k : ℕ) (w : W) :
    (Tk B k).Adj (anchor B k 1) (right B k w) :=
  Or.inl (Or.inr (Or.inr ⟨w, rfl, rfl⟩))

theorem card_vertex (B : U → W → Prop) (k : ℕ)
    [Fintype U] [Fintype W] [DecidableRel B] :
    Fintype.card (Vertex B k) =
      Fintype.card U + Fintype.card W + (k - 1) * Fintype.card (Edge B) + 2 := by
  simp [Vertex, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm, Nat.add_assoc]


instance decidableAdj (B : U → W → Prop) (k : ℕ)
    [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W] [DecidableRel B] :
    DecidableRel (Tk B k).Adj := by
  letI : DecidableEq (Vertex B k) := inferInstance
  letI : Fintype (Edge B) := inferInstance
  intro x y
  change Decidable (Step B k x y ∨ Step B k y x)
  unfold Step
  infer_instance

theorem path_isSimple (B : U → W → Prop) (k : ℕ) (e : Edge B) :
    PathCounting.IsSimplePath (Tk B k) (pathVertex B k e) :=
  ⟨path_adj B k e, pathVertex_injective B k e⟩

/-- For even `k`, both old classes have color zero; the two anchors remain
separate vertices even when their colors agree. -/
def color (B : U → W → Prop) (k : ℕ) : Vertex B k → Fin 2 :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => ⟨k % 2, Nat.mod_lt _ (by decide)⟩))
    (Sum.elim (fun p => ⟨(p.2.val + 1) % 2, Nat.mod_lt _ (by decide)⟩)
      (fun a => if a = 0 then 1 else ⟨(k + 1) % 2, Nat.mod_lt _ (by decide)⟩))

theorem color_path (B : U → W → Prop) (k : ℕ) (e : Edge B) (t : Fin (k + 1)) :
    (color B k (pathVertex B k e t)).val = t.val % 2 := by
  unfold pathVertex
  split_ifs with h0 hk
  · simp [color, left, h0]
  · simp [color, right, hk]
  · have ht : t.val - 1 + 1 = t.val := by omega
    simp [color, inside, ht]

/-- An explicit bipartition for the ordinary anchored graph. -/
def coloring (B : U → W → Prop) (k : ℕ) : (Tk B k).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (color B k) (by
    have hs : ∀ x y, Step B k x y → color B k x ≠ color B k y := by
      intro x y h he
      rcases h with ⟨e, t, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
      · have hv := congrArg Fin.val he
        rw [color_path, color_path] at hv
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      · simp [color, anchor, left] at he
      · have hv := congrArg Fin.val he
        simp [color, anchor, right] at hv
        omega
    intro x y h
    rcases h with h | h
    · exact hs x y h
    · exact (hs y x h).symm)

theorem isBipartite (B : U → W → Prop) (k : ℕ) : (Tk B k).IsBipartite := ⟨coloring B k⟩

/-- The complete bipartite input, with `q` vertices in each old class. -/
abbrev Complete (q : ℕ) : Fin q → Fin q → Prop := fun _ _ => True

theorem card_complete_vertex (q k : ℕ) :
    Fintype.card (Vertex (Complete q) k) = 2 * q + 2 + (k - 1) * q ^ 2 := by
  classical
  simp [Vertex, Edge, Complete, Fintype.card_sum, Fintype.card_prod, pow_two]
  ring

/-- A path-only certificate for an ordinary anchored copy. The branch map
contains *all* old vertices and both anchors. Every interior slot is different
from every other slot and from every branch vertex. No nonadjacency is required. -/
structure PathCertificate (B : U → W → Prop) (k : ℕ) (G : SimpleGraph A) where
  branch : ((U ⊕ W) ⊕ Fin 2) → A
  branch_injective : Function.Injective branch
  path : Edge B → Fin (k + 1) → A
  path_start : ∀ e, path e 0 = branch (.inl (.inl e.val.1))
  path_end : ∀ e, path e (Fin.last k) = branch (.inl (.inr e.val.2))
  path_adj : ∀ e, PathCounting.IsWalkTuple G (path e)
  interiors_injective : Function.Injective
    (fun p : Edge B × Fin (k - 1) => path p.1 (interiorIndex p.2))
  interiors_avoid : ∀ e t b, path e (interiorIndex t) ≠ branch b
  anchor_left : ∀ u, G.Adj (branch (.inr 0)) (branch (.inl (.inl u)))
  anchor_right : ∀ w, G.Adj (branch (.inr 1)) (branch (.inl (.inr w)))

namespace PathCertificate

variable {B : U → W → Prop} {k : ℕ} {G : SimpleGraph A}

def vertexMap (c : PathCertificate B k G) : Vertex B k → A :=
  Sum.elim (fun v => c.branch (.inl v))
    (Sum.elim (fun p => c.path p.1 (interiorIndex p.2)) (fun a => c.branch (.inr a)))

theorem vertexMap_injective (c : PathCertificate B k G) :
    Function.Injective c.vertexMap := by
  rintro (u | (⟨e, t⟩ | a)) (v | (⟨f, s⟩ | b)) h
  · have := c.branch_injective h
    simpa using congrArg (fun z : (U ⊕ W) ⊕ Fin 2 => z) this
  · exact (c.interiors_avoid f s (.inl u) h.symm).elim
  · have := c.branch_injective h
    simp at this
  · exact (c.interiors_avoid e t (.inl v) h).elim
  · have := c.interiors_injective h
    exact congrArg (fun p => Sum.inr (Sum.inl p)) this
  · exact (c.interiors_avoid e t (.inr b) h).elim
  · have := c.branch_injective h
    simp at this
  · exact (c.interiors_avoid f s (.inr a) h.symm).elim
  · have := c.branch_injective h
    simpa using congrArg (fun a : (U ⊕ W) ⊕ Fin 2 => a) this

@[simp] theorem vertexMap_pathVertex (c : PathCertificate B k G) (e : Edge B)
    (t : Fin (k + 1)) : c.vertexMap (pathVertex B k e t) = c.path e t := by
  dsimp [pathVertex]
  split_ifs with h0 hk
  · have ht : t = 0 := Fin.ext h0
    subst t
    exact (c.path_start e).symm
  · have ht : t = Fin.last k := Fin.ext hk
    subst t
    exact (c.path_end e).symm
  · change c.path e (interiorIndex ⟨t.val - 1, _⟩) = c.path e t
    congr 1
    apply Fin.ext
    simp only [interiorIndex_val]
    omega

/-- Turn the finite disjoint-path certificate into a non-induced graph copy. -/
def toCopy (c : PathCertificate B k G) : SimpleGraph.Copy (Tk B k) G where
  toHom := {
    toFun := c.vertexMap
    map_rel' := by
      have hstep : ∀ x y, Step B k x y → G.Adj (c.vertexMap x) (c.vertexMap y) := by
        intro x y h
        rcases h with ⟨e, i, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
        · simpa using c.path_adj e i
        · exact c.anchor_left u
        · exact c.anchor_right w
      intro x y h
      rcases h with h | h
      · exact hstep x y h
      · exact (hstep y x h).symm }
  injective' := c.vertexMap_injective

end PathCertificate


section Maps

variable {U' W' : Type*} {B : U → W → Prop} {B' : U' → W' → Prop}
    (f : U ↪ U') (g : W ↪ W') (h : ∀ u w, B u w → B' (f u) (g w))

def edgeMap (e : Edge B) : Edge B' := ⟨(f e.val.1, g e.val.2), h _ _ e.property⟩

theorem edgeMap_injective : Function.Injective (edgeMap f g h) := by
  intro e e' he
  apply Subtype.ext
  exact Prod.ext (f.injective (congrArg (fun z : Edge B' => z.val.1) he))
    (g.injective (congrArg (fun z : Edge B' => z.val.2) he))

def mapVertex (k : ℕ) : Vertex B k → Vertex B' k :=
  Sum.map (Sum.map f g) (Sum.map (fun p => (edgeMap f g h p.1, p.2)) id)

theorem mapVertex_injective (k : ℕ) : Function.Injective (mapVertex f g h k) := by
  apply Sum.map_injective.mpr
  refine ⟨Sum.map_injective.mpr ⟨f.injective, g.injective⟩, Sum.map_injective.mpr ⟨?_,
    Function.injective_id⟩⟩
  intro p p' he
  exact Prod.ext (edgeMap_injective f g h (congrArg (fun z : Edge B' × Fin (k - 1) => z.1) he))
    (congrArg (fun z : Edge B' × Fin (k - 1) => z.2) he)

@[simp] theorem mapVertex_pathVertex (k : ℕ) (e : Edge B) (t : Fin (k + 1)) :
    mapVertex f g h k (pathVertex B k e t) =
      pathVertex B' k (edgeMap f g h e) t := by
  unfold pathVertex
  split_ifs <;> rfl

/-- Class-preserving relation injections induce ordinary anchored copies.
In particular this embeds any finite bipartite input in a large enough
complete bipartite input, in the correct direction. -/
def mapCopy (k : ℕ) : SimpleGraph.Copy (Tk B k) (Tk B' k) where
  toHom := {
    toFun := mapVertex f g h k
    map_rel' := by
      have hs : ∀ x y, Step B k x y →
          (Tk B' k).Adj (mapVertex f g h k x) (mapVertex f g h k y) := by
        intro x y hxy
        rcases hxy with ⟨e, i, rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
        · simpa using path_adj B' k (edgeMap f g h e) i
        · exact anchor_left_adj B' k (f u)
        · exact anchor_right_adj B' k (g w)
      intro x y hxy
      rcases hxy with hxy | hxy
      · exact hs x y hxy
      · exact (hs y x hxy).symm }
  injective' := mapVertex_injective f g h k

end Maps

/-- A convenient specialization for the reservoir target. -/
def toCompleteCopy (B : U → W → Prop) (q k : ℕ)
    (f : U ↪ Fin q) (g : W ↪ Fin q) :
    SimpleGraph.Copy (Tk B k) (Tk (Complete q) k) :=
  mapCopy f g (fun _ _ _ => True.intro) k



/-- Assemble a placement from separately injective branch and interior roles.
This is useful before replacement paths have actually been completed. -/
def roleEmbedding (B : U → W → Prop) (k : ℕ)
    (branch : ((U ⊕ W) ⊕ Fin 2) ↪ A) (middle : (Edge B × Fin (k - 1)) ↪ A)
    (hdis : ∀ p b, middle p ≠ branch b) : Vertex B k ↪ A where
  toFun := Sum.elim (fun v => branch (.inl v))
    (Sum.elim middle (fun a => branch (.inr a)))
  inj' := by
    rintro (u | (p | a)) (v | (p' | b)) he
    · simpa using branch.injective he
    · exact (hdis p' (.inl u) he.symm).elim
    · have := branch.injective he
      simp at this
    · exact (hdis p (.inl v) he).elim
    · exact congrArg (fun p => Sum.inr (Sum.inl p)) (middle.injective he)
    · exact (hdis p (.inr b) he).elim
    · have := branch.injective he
      simp at this
    · exact (hdis p' (.inr a) he.symm).elim
    · simpa using branch.injective he

namespace LinkExpansion

variable {R I : Type*}

/-- A finite geometry's reserved roles, plus strict interiors of its links. -/
abbrev Vertex (R I : Type*) (j : ℕ) := R ⊕ (I × Fin (j - 1))

def linkVertex (src dst : I → R) (j : ℕ) (e : I) (t : Fin (j + 1)) : Vertex R I j :=
  if h0 : t.val = 0 then .inl (src e)
  else if hj : t.val = j then .inl (dst e)
  else .inr (e, ⟨t.val - 1, by have := t.isLt; omega⟩)

@[simp] theorem linkVertex_zero (src dst : I → R) (j : ℕ) (e : I) :
    linkVertex src dst j e 0 = .inl (src e) := by simp [linkVertex]

@[simp] theorem linkVertex_last (src dst : I → R) {j : ℕ} (hj : 0 < j) (e : I) :
    linkVertex src dst j e (Fin.last j) = .inl (dst e) := by
  simp [linkVertex, Nat.ne_of_gt hj]

@[simp] theorem linkVertex_interior (src dst : I → R) (j : ℕ) (e : I) (t : Fin (j - 1)) :
    linkVertex src dst j e (interiorIndex t) = .inr (e, t) := by
  have hne : t.val + 1 ≠ j := by have := t.isLt; omega
  simp [linkVertex, interiorIndex, hne]

/-- Fixed edges between reserved roles, and consecutive edges of each link. -/
def Step (base : SimpleGraph R) (src dst : I → R) (j : ℕ)
    (x y : Vertex R I j) : Prop :=
  (∃ u v, x = .inl u ∧ y = .inl v ∧ base.Adj u v) ∨
  (∃ (e : I) (t : Fin j), x = linkVertex src dst j e t.castSucc ∧
    y = linkVertex src dst j e t.succ)

/-- Expanding the abstract links does not add any other host edges.
The `fromRel` convention also makes this definition harmless for degenerate
source/target data; copy certificates will supply genuine simple paths. -/
def graph (base : SimpleGraph R) (src dst : I → R) (j : ℕ) :
    SimpleGraph (Vertex R I j) := SimpleGraph.fromRel (Step base src dst j)

/-- General-purpose completion certificate for a reserved finite geometry. -/
structure Certificate (base : SimpleGraph R) (src dst : I → R) (j : ℕ)
    (G : SimpleGraph A) where
  reserved : R ↪ A
  path : I → Fin (j + 1) → A
  path_start : ∀ e, path e 0 = reserved (src e)
  path_end : ∀ e, path e (Fin.last j) = reserved (dst e)
  path_adj : ∀ e, PathCounting.IsWalkTuple G (path e)
  interiors_injective : Function.Injective
    (fun p : I × Fin (j - 1) => path p.1 (interiorIndex p.2))
  interiors_avoid : ∀ e t v, path e (interiorIndex t) ≠ reserved v
  fixed_adj : ∀ {u v}, base.Adj u v → G.Adj (reserved u) (reserved v)

namespace Certificate

variable {base : SimpleGraph R} {src dst : I → R} {j : ℕ} {G : SimpleGraph A}

def vertexMap (c : Certificate base src dst j G) : Vertex R I j → A :=
  Sum.elim c.reserved (fun p => c.path p.1 (interiorIndex p.2))

theorem vertexMap_injective (c : Certificate base src dst j G) :
    Function.Injective c.vertexMap := by
  rintro (u | ⟨e, t⟩) (v | ⟨f, s⟩) h
  · exact congrArg Sum.inl (c.reserved.injective h)
  · exact (c.interiors_avoid f s u h.symm).elim
  · exact (c.interiors_avoid e t v h).elim
  · exact congrArg Sum.inr (c.interiors_injective h)

@[simp] theorem vertexMap_linkVertex (c : Certificate base src dst j G) (e : I)
    (t : Fin (j + 1)) : c.vertexMap (linkVertex src dst j e t) = c.path e t := by
  dsimp [linkVertex]
  split_ifs with h0 hj
  · have ht : t = 0 := Fin.ext h0
    subst t
    exact (c.path_start e).symm
  · have ht : t = Fin.last j := Fin.ext hj
    subst t
    exact (c.path_end e).symm
  · change c.path e (interiorIndex ⟨t.val - 1, _⟩) = c.path e t
    congr 1
    apply Fin.ext
    simp only [interiorIndex_val]
    omega

def toCopy (c : Certificate base src dst j G) :
    SimpleGraph.Copy (graph base src dst j) G where
  toHom := {
    toFun := c.vertexMap
    map_rel' := by
      have hs : ∀ x y, Step base src dst j x y → G.Adj (c.vertexMap x) (c.vertexMap y) := by
        intro x y h
        rcases h with ⟨u, v, rfl, rfl, huv⟩ | ⟨e, t, rfl, rfl⟩
        · exact c.fixed_adj huv
        · simpa using c.path_adj e t
      intro x y h
      rcases h.2 with h | h
      · exact hs x y h
      · exact (hs y x h).symm }
  injective' := c.vertexMap_injective

end Certificate
end LinkExpansion


namespace Chain

/-- Links occupy the first `r` steps of a shorter skeleton. The last `i`
steps (fan legs) are retained as actual edges. -/
abbrev Link (B : U → W → Prop) (r : ℕ) := Edge B × Fin r

def src (B : U → W → Prop) (r i : ℕ) (e : Link B r) : Vertex B (r + i) :=
  pathVertex B (r + i) e.1 ⟨e.2.val, by have := e.2.isLt; omega⟩

def dst (B : U → W → Prop) (r i : ℕ) (e : Link B r) : Vertex B (r + i) :=
  pathVertex B (r + i) e.1 ⟨e.2.val + 1, by have := e.2.isLt; omega⟩

def FixedStep (B : U → W → Prop) (r i : ℕ) (x y : Vertex B (r + i)) : Prop :=
  (∃ u, x = anchor B (r + i) 0 ∧ y = left B (r + i) u) ∨
  (∃ w, x = anchor B (r + i) 1 ∧ y = right B (r + i) w) ∨
  (∃ (e : Edge B) (t : Fin i),
    x = pathVertex B (r + i) e ⟨r + t.val, by have := t.isLt; omega⟩ ∧
    y = pathVertex B (r + i) e ⟨r + t.val + 1, by have := t.isLt; omega⟩)

def fixedGraph (B : U → W → Prop) (r i : ℕ) : SimpleGraph (Vertex B (r + i)) :=
  SimpleGraph.fromRel (FixedStep B r i)

def expansion (B : U → W → Prop) (r i j : ℕ) :=
  LinkExpansion.graph (fixedGraph B r i) (src B r i) (dst B r i) j

/-- The position corresponding to a reserved skeleton vertex after stretching. -/
def stretchFin (r i j : ℕ) (t : Fin (r + i + 1)) : Fin (r * j + i + 1) :=
  ⟨if t.val ≤ r then t.val * j else r * j + (t.val - r), by
    split_ifs with ht
    · have := Nat.mul_le_mul_right j ht
      omega
    · have := t.isLt
      omega⟩

@[simp] theorem stretchFin_zero (r i j : ℕ) : stretchFin r i j 0 = 0 := by
  apply Fin.ext
  simp [stretchFin]

@[simp] theorem stretchFin_last (r i j : ℕ) :
    stretchFin r i j (Fin.last (r + i)) = Fin.last (r * j + i) := by
  apply Fin.ext
  dsimp [stretchFin]
  split_ifs with hi
  · have : i = 0 := by omega
    subst i
    simp
  · omega

/-- Position within an expanded link, including both endpoints. -/
def linkPosition (r i j : ℕ) (t : Fin r) (u : Fin (j + 1)) : Fin (r * j + i + 1) :=
  ⟨t.val * j + u.val, by
    have hmul := Nat.mul_le_mul_right j (Nat.succ_le_of_lt t.isLt)
    have := u.isLt
    nlinarith⟩

def tailPosition (r i j : ℕ) (t : Fin (i + 1)) : Fin (r * j + i + 1) :=
  ⟨r * j + t.val, by have := t.isLt; omega⟩

/-- Reserved vertices are sent to their stretched positions. -/
def expandReserved (B : U → W → Prop) (r i j : ℕ) :
    Vertex B (r + i) → Vertex B (r * j + i) :=
  Sum.elim Sum.inl (Sum.elim
    (fun p => pathVertex B (r * j + i) p.1 (stretchFin r i j (interiorIndex p.2)))
    (fun a => anchor B (r * j + i) a))

theorem expandReserved_path (B : U → W → Prop) (r i j : ℕ) (hr : 0 < r) (hj : 0 < j)
    (e : Edge B) (t : Fin (r + i + 1)) :
    expandReserved B r i j (pathVertex B (r + i) e t) =
      pathVertex B (r * j + i) e (stretchFin r i j t) := by
  have hk : 0 < r * j + i := by positivity
  have hri : 0 < r + i := by omega
  by_cases h0 : t.val = 0
  · have ht : t = 0 := Fin.ext h0
    subst t
    simp [expandReserved, left]
  by_cases hn : t.val = r + i
  · have ht : t = Fin.last (r + i) := Fin.ext hn
    subst t
    simp [pathVertex_last B hri, pathVertex_last B hk, expandReserved, right]
  let ti : Fin (r + i - 1) := ⟨t.val - 1, by have := t.isLt; omega⟩
  have hti : interiorIndex ti = t := by
    apply Fin.ext
    simp only [interiorIndex_val]
    dsimp [ti]
    omega
  rw [← hti, pathVertex_interior]
  rfl

/-- A retraction back to the long target. It proves that no roles collide in
the purely combinatorial stretching construction. -/
def contract (B : U → W → Prop) (r i j : ℕ) :
    LinkExpansion.Vertex (Vertex B (r + i)) (Link B r) j → Vertex B (r * j + i) :=
  Sum.elim (expandReserved B r i j)
    (fun p => pathVertex B (r * j + i) p.1.1 (linkPosition r i j p.1.2 (interiorIndex p.2)))

theorem contract_linkVertex (B : U → W → Prop) (r i j : ℕ) (hr : 0 < r) (hj : 0 < j)
    (e : Link B r) (u : Fin (j + 1)) :
    contract B r i j (LinkExpansion.linkVertex (src B r i) (dst B r i) j e u) =
      pathVertex B (r * j + i) e.1 (linkPosition r i j e.2 u) := by
  unfold LinkExpansion.linkVertex
  split_ifs with h0 hlast
  · change expandReserved B r i j (src B r i e) = _
    rw [src, expandReserved_path B r i j hr hj]
    congr 1
    apply Fin.ext
    have := e.2.isLt
    simp [stretchFin, linkPosition, Nat.le_of_lt this, h0]
  · change expandReserved B r i j (dst B r i e) = _
    rw [dst, expandReserved_path B r i j hr hj]
    congr 1
    apply Fin.ext
    have he : e.2.val + 1 ≤ r := Nat.succ_le_of_lt e.2.isLt
    simp [stretchFin, linkPosition, he, hlast, Nat.add_mul]
  · change pathVertex B (r * j + i) e.1
      (linkPosition r i j e.2 (interiorIndex ⟨u.val - 1, _⟩)) = _
    congr 1
    apply Fin.ext
    simp only [linkPosition, interiorIndex_val]
    omega

/-- The stretched path is a chain of `r` links of length `j`, followed by
`i` fixed edges. The zero-remainder case has no fictitious fan interiors. -/
def stretchedPath (B : U → W → Prop) (r i j : ℕ) (hj : 0 < j)
    (e : Edge B) (t : Fin (r * j + i + 1)) :
    LinkExpansion.Vertex (Vertex B (r + i)) (Link B r) j :=
  if ht : t.val < r * j then
    LinkExpansion.linkVertex (src B r i) (dst B r i) j
      (e, ⟨t.val / j, (Nat.div_lt_iff_lt_mul hj).mpr ht⟩)
      ⟨t.val % j, by have := Nat.mod_lt t.val hj; omega⟩
  else .inl (pathVertex B (r + i) e ⟨r + (t.val - r * j), by have := t.isLt; omega⟩)

theorem contract_stretchedPath (B : U → W → Prop) (r i j : ℕ) (hr : 0 < r) (hj : 0 < j)
    (e : Edge B) (t : Fin (r * j + i + 1)) :
    contract B r i j (stretchedPath B r i j hj e t) = pathVertex B (r * j + i) e t := by
  unfold stretchedPath
  split_ifs with ht
  · rw [contract_linkVertex B r i j hr hj]
    congr 1
    apply Fin.ext
    simpa [linkPosition, Nat.mul_comm] using Nat.div_add_mod t.val j
  · change expandReserved B r i j (pathVertex B (r + i) e _) = _
    rw [expandReserved_path B r i j hr hj]
    congr 1
    apply Fin.ext
    dsimp [stretchFin]
    split_ifs with hn
    · have hn' : r + (t.val - r * j) = r := by omega
      rw [hn']
      omega
    · omega


theorem stretchedPath_at_link (B : U → W → Prop) (r i j : ℕ) (hj : 0 < j)
    (e : Edge B) (t : Fin r) (u : Fin (j + 1)) :
    stretchedPath B r i j hj e (linkPosition r i j t u) =
      LinkExpansion.linkVertex (src B r i) (dst B r i) j (e, t) u := by
  have hmul := Nat.mul_le_mul_right j (Nat.succ_le_of_lt t.isLt)
  by_cases hu : u.val < j
  · have hlt : t.val * j + u.val < r * j := by nlinarith
    have hd : (t.val * j + u.val) / j = t.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hj, Nat.div_eq_of_lt hu]
      simp
    have hm : (t.val * j + u.val) % j = u.val := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt hu]
    simp only [stretchedPath, linkPosition, hlt, ↓reduceDIte]
    simp only [hd, hm]
  · have huj : u = Fin.last j := by
      apply Fin.ext
      simp only [Fin.val_last]
      have := u.isLt
      omega
    subst u
    rw [LinkExpansion.linkVertex_last _ _ hj]
    by_cases hlt : t.val * j + j < r * j
    · have hd : (t.val * j + j) / j = t.val + 1 := by
        have he : t.val * j + j = (t.val + 1) * j := by ring
        rw [he, Nat.mul_div_cancel _ hj]
      have hm : (t.val * j + j) % j = 0 := by
        simp
      simp only [stretchedPath, linkPosition, Fin.val_last, hlt, ↓reduceDIte, hd, hm]
      simp [LinkExpansion.linkVertex, src, dst]
    · have he : t.val * j + j = r * j := by nlinarith
      have ht : t.val + 1 = r := by nlinarith
      simp only [stretchedPath, linkPosition, Fin.val_last, he,
        Nat.sub_self, Nat.add_zero]
      simp [dst, ht]

theorem stretchedPath_at_tail (B : U → W → Prop) (r i j : ℕ) (hj : 0 < j)
    (e : Edge B) (t : Fin (i + 1)) :
    stretchedPath B r i j hj e (tailPosition r i j t) =
      Sum.inl (pathVertex B (r + i) e ⟨r + t.val, by have := t.isLt; omega⟩) := by
  simp [stretchedPath, tailPosition, Nat.not_lt.mpr (Nat.le_add_right _ _)]

theorem stretchedPath_injective (B : U → W → Prop) (r i j : ℕ) (hr : 0 < r) (hj : 0 < j)
    (e : Edge B) : Function.Injective (stretchedPath B r i j hj e) := by
  intro t u he
  apply pathVertex_injective B (r * j + i) e
  simpa only [contract_stretchedPath B r i j hr hj] using congrArg (contract B r i j) he

theorem stretchedPath_adj (B : U → W → Prop) (r i j : ℕ) (hr : 0 < r) (hj : 0 < j)
    (e : Edge B) : PathCounting.IsWalkTuple (expansion B r i j) (stretchedPath B r i j hj e) := by
  intro t
  have hne : stretchedPath B r i j hj e t.castSucc ≠ stretchedPath B r i j hj e t.succ := by
    intro he
    have hi := congrArg Fin.val (stretchedPath_injective B r i j hr hj e he)
    simp only [Fin.val_castSucc, Fin.val_succ] at hi
    omega
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨hne, Or.inl ?_⟩
  by_cases ht : t.val < r * j
  · let b : Fin r := ⟨t.val / j, (Nat.div_lt_iff_lt_mul hj).mpr ht⟩
    let u : Fin j := ⟨t.val % j, Nat.mod_lt t.val hj⟩
    have hpos : linkPosition r i j b u.castSucc = t.castSucc := by
      apply Fin.ext
      simpa [linkPosition, b, u, Nat.mul_comm] using Nat.div_add_mod t.val j
    have hpos' : linkPosition r i j b u.succ = t.succ := by
      apply Fin.ext
      have hd := Nat.div_add_mod t.val j
      dsimp [linkPosition, b, u]
      nlinarith
    rw [← hpos, ← hpos', stretchedPath_at_link, stretchedPath_at_link]
    exact Or.inr ⟨(e, b), u, rfl, rfl⟩
  · let u : Fin i := ⟨t.val - r * j, by have := t.isLt; omega⟩
    have hpos : tailPosition r i j u.castSucc = t.castSucc := by
      apply Fin.ext
      dsimp [tailPosition, u]
      omega
    have hpos' : tailPosition r i j u.succ = t.succ := by
      apply Fin.ext
      dsimp [tailPosition, u]
      omega
    rw [← hpos, ← hpos', stretchedPath_at_tail, stretchedPath_at_tail]
    refine Or.inl ⟨_, _, rfl, rfl, ?_⟩
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨e, u, rfl, ?_⟩))⟩
    · intro he
      have hi := congrArg Fin.val (pathVertex_injective B (r + i) e he)
      dsimp at hi
      omega
    · congr 2

/-- The purely finite `r j + i` chain calculation, as an ordinary graph copy.
No host geometry or ampleness is assumed in this theorem. -/
def toExpansionCopy (B : U → W → Prop) (r i j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    SimpleGraph.Copy (Tk B (r * j + i)) (expansion B r i j) := by
  let br : ((U ⊕ W) ⊕ Fin 2) →
      LinkExpansion.Vertex (Vertex B (r + i)) (Link B r) j :=
    Sum.elim (fun v => .inl (.inl v)) (fun a => .inl (anchor B (r + i) a))
  have hbr : Function.Injective br := by
    rintro (v | a) (w | b) he
    · simpa [br] using he
    · simp [br, anchor] at he
    · simp [br, anchor] at he
    · simpa [br, anchor] using he
  let c : PathCertificate B (r * j + i) (expansion B r i j) := {
    branch := br
    branch_injective := hbr
    path := stretchedPath B r i j hj
    path_start := by
      intro e
      have hpos : linkPosition r i j ⟨0, hr⟩ 0 = 0 := by apply Fin.ext; simp [linkPosition]
      rw [← hpos, stretchedPath_at_link]
      simp [src, br]
      rfl
    path_end := by
      intro e
      have hpos : tailPosition r i j (Fin.last i) = Fin.last (r * j + i) := rfl
      rw [← hpos, stretchedPath_at_tail]
      have hlast : (⟨r + (Fin.last i).val, by omega⟩ : Fin (r + i + 1)) = Fin.last (r + i) := rfl
      rw [hlast, pathVertex_last B (by omega)]
      rfl
    path_adj := stretchedPath_adj B r i j hr hj
    interiors_injective := by
      rintro ⟨e, t⟩ ⟨f, u⟩ he
      have he' := congrArg (contract B r i j) he
      simp only [contract_stretchedPath B r i j hr hj, pathVertex_interior] at he'
      simpa [inside] using he'
    interiors_avoid := by
      intro e t v he
      have he' := congrArg (contract B r i j) he
      rw [contract_stretchedPath B r i j hr hj, pathVertex_interior] at he'
      rcases v with v | a
      · simp [br, contract, expandReserved, inside] at he'
      · simp [br, contract, expandReserved, inside, anchor] at he'
    anchor_left := by
      intro u
      apply (SimpleGraph.fromRel_adj _ _ _).mpr
      refine ⟨by simp [br, anchor], Or.inl (Or.inl ⟨_, _, rfl, rfl, ?_⟩)⟩
      exact (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨by simp [anchor], Or.inl (Or.inl ⟨u, rfl, rfl⟩)⟩
    anchor_right := by
      intro w
      apply (SimpleGraph.fromRel_adj _ _ _).mpr
      refine ⟨by simp [br, anchor], Or.inl (Or.inl ⟨_, _, rfl, rfl, ?_⟩)⟩
      exact (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨by simp [anchor], Or.inl (Or.inr (Or.inl ⟨w, rfl, rfl⟩))⟩
  }
  exact c.toCopy

end Chain

end AnchoredGraph
