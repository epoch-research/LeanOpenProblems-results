import Submission.AnchoredGraph.Attachment

/-!
# The anchored constructions `Q` and `P`

`Q J c k` keeps both Boolean anchors and joins each old vertex to its anchor.
`P F c k` is rooted: the old roots and the used anchors are roots; only old
nonroots are joined to anchors. Its types are exactly
`R ⊕ {b : Bool // ∃ u, c (Sum.inr u) = b}` and
`U ⊕ (F.OrientedEdge c × Fin (k-1))`.

The constructions are defined without finiteness or connectivity assumptions.
They have exact case-based adjacency APIs, rather than existential edge unions.
-/

namespace Erdos571Proof

namespace RootedGraph

variable {R U : Type*} (F : RootedGraph R U) (c : F.Bicoloring)

instance orientedEdgeFinite [Finite R] [Finite U] : Finite (F.OrientedEdge c) :=
  inferInstanceAs (Finite (Subdivision.OrientedEdge F.graph c))

noncomputable instance orientedEdgeFintype [Fintype R] [Fintype U] :
    Fintype (F.OrientedEdge c) :=
  inferInstanceAs (Fintype (Subdivision.OrientedEdge F.graph c))

end RootedGraph

namespace AnchoredGraph

open SimpleGraph

variable {V R U : Type*}

/-- The ordinary anchored subdivision has two anchors, the old vertices, and
private vertices for each canonically oriented edge. -/
abbrev QVertex (J : SimpleGraph V) (c : J.Coloring Bool) (k : ℕ) :=
  Bool ⊕ Subdivision.Vertex J c k

namespace Q

variable (J : SimpleGraph V) (c : J.Coloring Bool) (k : ℕ)

def link : Bool → Subdivision.Vertex J c k → Prop
  | b, .inl v => c v = b
  | _, .inr _ => False

abbrev anchor (b : Bool) : QVertex J c k := .inl b
abbrev old (v : V) : QVertex J c k := .inr (.inl v)
abbrev inner (e : Subdivision.OrientedEdge J c) (i : Fin (k - 1)) : QVertex J c k :=
  .inr (.inr (e, i))

end Q

/-- Subdivide every edge into `k` edges and join every old vertex to its
Boolean anchor. Both anchors are retained, even if a color class is empty. -/
def Q (J : SimpleGraph V) (c : J.Coloring Bool) (k : ℕ) : SimpleGraph (QVertex J c k) :=
  AnchorExtension.graph (Subdivision.graph J c k) (Q.link J c k)

namespace Q

variable (J : SimpleGraph V) (c : J.Coloring Bool) (k : ℕ)

@[simp] theorem not_adj_anchors (a b : Bool) :
    ¬ (Q J c k).Adj (anchor J c k a) (anchor J c k b) := id

@[simp] theorem adj_anchor_old (a : Bool) (v : V) :
    (Q J c k).Adj (anchor J c k a) (old J c k v) ↔ c v = a := Iff.rfl

@[simp] theorem adj_old_anchor (v : V) (a : Bool) :
    (Q J c k).Adj (old J c k v) (anchor J c k a) ↔ c v = a := Iff.rfl

@[simp] theorem not_adj_anchor_inner (a : Bool) (e : Subdivision.OrientedEdge J c)
    (i : Fin (k - 1)) :
    ¬ (Q J c k).Adj (anchor J c k a) (inner J c k e i) := id

@[simp] theorem not_adj_inner_anchor (e : Subdivision.OrientedEdge J c)
    (i : Fin (k - 1)) (a : Bool) :
    ¬ (Q J c k).Adj (inner J c k e i) (anchor J c k a) := id

@[simp] theorem adj_old_old (v w : V) :
    (Q J c k).Adj (old J c k v) (old J c k w) ↔ k = 1 ∧ J.Adj v w := Iff.rfl

@[simp] theorem adj_old_inner (v : V) (e : Subdivision.OrientedEdge J c)
    (i : Fin (k - 1)) :
    (Q J c k).Adj (old J c k v) (inner J c k e i) ↔
      (i.val = 0 ∧ v = e.val.1) ∨ (i.val + 2 = k ∧ v = e.val.2) := Iff.rfl

@[simp] theorem adj_inner_old (e : Subdivision.OrientedEdge J c)
    (i : Fin (k - 1)) (v : V) :
    (Q J c k).Adj (inner J c k e i) (old J c k v) ↔
      (i.val = 0 ∧ v = e.val.1) ∨ (i.val + 2 = k ∧ v = e.val.2) := Iff.rfl

@[simp] theorem adj_inner_inner (e f : Subdivision.OrientedEdge J c)
    (i j : Fin (k - 1)) :
    (Q J c k).Adj (inner J c k e i) (inner J c k f j) ↔
      e = f ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl

noncomputable instance : DecidableRel (Q J c k).Adj := Classical.decRel _

/-- The subdivision body is an induced subgraph of `Q`. -/
def bodyEmbedding : Subdivision.graph J c k ↪g Q J c k :=
  AnchorExtension.bodyEmbedding _ _

/-- An explicit Boolean coloring, uniformly in the parity of `k`. -/
def bicoloring : (Q J c k).Coloring Bool :=
  AnchorExtension.bicoloring _ _ (Subdivision.bicoloring J c k)
    (fun b => !(Subdivision.oldColor k b)) (by
      rintro b (v | ⟨e, i⟩) h
      · change c v = b at h
        rw [Subdivision.bicoloring_old, h]
        exact Bool.not_ne_self _
      · exact h.elim)

@[simp] theorem bicoloring_anchor (b : Bool) :
    bicoloring J c k (anchor J c k b) = !(Subdivision.oldColor k b) := rfl

@[simp] theorem bicoloring_old (v : V) :
    bicoloring J c k (old J c k v) = Subdivision.oldColor k (c v) :=
  Subdivision.bicoloring_old J c k v

@[simp] theorem bicoloring_inner (e : Subdivision.OrientedEdge J c) (i : Fin (k - 1)) :
    bicoloring J c k (inner J c k e i) = Subdivision.parity (i.val + 1) := rfl

theorem isBipartite : (Q J c k).IsBipartite :=
  ⟨(Q J c k).recolorOfEquiv finTwoEquiv.symm (bicoloring J c k)⟩

/-- Both color classes must occur here: unlike `P`, `Q` deliberately does not
remove an unused anchor. -/
theorem connected (hk : 0 < k) (h : J.Connected) (hc : ∀ b, ∃ v, c v = b) :
    (Q J c k).Connected := by
  apply AnchorExtension.connected _ _ (Subdivision.connected J c hk h)
  intro b
  obtain ⟨v, hv⟩ := hc b
  exact ⟨.inl v, hv⟩

end Q

/-- Only colors actually used by old nonroots give new roots. -/
def Anchor (F : RootedGraph R U) (c : F.Bicoloring) :=
  {b : Bool // ∃ u : U, c (Sum.inr u) = b}

instance (F : RootedGraph R U) (c : F.Bicoloring) : Finite (Anchor F c) := by
  unfold Anchor
  infer_instance

noncomputable instance (F : RootedGraph R U) (c : F.Bicoloring) : Fintype (Anchor F c) := by
  classical
  unfold Anchor
  infer_instance

/-- Old roots and used anchors. -/
abbrev PRoot (F : RootedGraph R U) (c : F.Bicoloring) := R ⊕ Anchor F c
/-- Old nonroots and all private subdivision vertices. -/
abbrev PNonroot (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ) :=
  U ⊕ (F.OrientedEdge c × Fin (k - 1))
abbrev PVertex (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ) :=
  PRoot F c ⊕ PNonroot F c k

namespace P

variable (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ)

abbrev root (r : R) : PVertex F c k := .inl (.inl r)
abbrev anchor (a : Anchor F c) : PVertex F c k := .inl (.inr a)
abbrev old (u : U) : PVertex F c k := .inr (.inl u)
abbrev inner (e : F.OrientedEdge c) (i : Fin (k - 1)) : PVertex F c k :=
  .inr (.inr (e, i))

/-- Include any old vertex, whether or not it was a root. -/
def oldVertex : R ⊕ U → PVertex F c k
  | .inl r => root F c k r
  | .inr u => old F c k u

@[simp] theorem oldVertex_inl (r : R) : oldVertex F c k (.inl r) = root F c k r := rfl
@[simp] theorem oldVertex_inr (u : U) : oldVertex F c k (.inr u) = old F c k u := rfl

/-- Reassociation of the vertices: anchors first, then the whole subdivision. -/
def relabel : PVertex F c k ≃ Anchor F c ⊕ Subdivision.Vertex F.graph c k where
  toFun
    | .inl (.inl r) => .inr (.inl (.inl r))
    | .inl (.inr a) => .inl a
    | .inr (.inl u) => .inr (.inl (.inr u))
    | .inr (.inr p) => .inr (.inr p)
  invFun
    | .inl a => .inl (.inr a)
    | .inr (.inl (.inl r)) => .inl (.inl r)
    | .inr (.inl (.inr u)) => .inr (.inl u)
    | .inr (.inr p) => .inr (.inr p)
  left_inv := by rintro ((r | a) | (u | p)) <;> rfl
  right_inv := by rintro (a | ((r | u) | p)) <;> rfl

/-- New anchors attach only to old nonroots, never to old roots or private vertices. -/
def link : Anchor F c → Subdivision.Vertex F.graph c k → Prop
  | a, .inl (.inr u) => c (.inr u) = a.val
  | _, _ => False

end P

/-- The rooted anchored subdivision. Independence is part of its construction,
not an extra assumption on the output. -/
def P (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ) :
    RootedGraph (PRoot F c) (PNonroot F c k) where
  graph := (AnchorExtension.graph (Subdivision.graph F.graph c k) (P.link F c k)).comap
    (P.relabel F c k)
  root_independent := by
    rintro (r | a) (s | b) h
    · exact F.root_independent r s h.2
    · exact h
    · exact h
    · exact h

namespace P

variable (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ)

/-- A graph isomorphism to the generic attachment construction. -/
def attachmentIso : (P F c k).graph ≃g
    AnchorExtension.graph (Subdivision.graph F.graph c k) (link F c k) :=
  SimpleGraph.Iso.comap (relabel F c k) _

@[simp] theorem not_adj_anchor_root (a : Anchor F c) (r : R) :
    ¬ (P F c k).graph.Adj (anchor F c k a) (root F c k r) := id
@[simp] theorem not_adj_root_anchor (r : R) (a : Anchor F c) :
    ¬ (P F c k).graph.Adj (root F c k r) (anchor F c k a) := id
@[simp] theorem not_adj_anchors (a b : Anchor F c) :
    ¬ (P F c k).graph.Adj (anchor F c k a) (anchor F c k b) := id

@[simp] theorem adj_anchor_old (a : Anchor F c) (u : U) :
    (P F c k).graph.Adj (anchor F c k a) (old F c k u) ↔ c (.inr u) = a.val := Iff.rfl
@[simp] theorem adj_old_anchor (u : U) (a : Anchor F c) :
    (P F c k).graph.Adj (old F c k u) (anchor F c k a) ↔ c (.inr u) = a.val := Iff.rfl

@[simp] theorem not_adj_anchor_inner (a : Anchor F c) (e : F.OrientedEdge c)
    (i : Fin (k - 1)) :
    ¬ (P F c k).graph.Adj (anchor F c k a) (inner F c k e i) := id
@[simp] theorem not_adj_inner_anchor (e : F.OrientedEdge c) (i : Fin (k - 1))
    (a : Anchor F c) :
    ¬ (P F c k).graph.Adj (inner F c k e i) (anchor F c k a) := id

/-- Constructor-level old-vertex adjacency cases, convenient for `simp`. -/
@[simp] theorem adj_root_old (r : R) (u : U) :
    (P F c k).graph.Adj (root F c k r) (old F c k u) ↔
      k = 1 ∧ F.graph.Adj (.inl r) (.inr u) := Iff.rfl

@[simp] theorem adj_old_root (u : U) (r : R) :
    (P F c k).graph.Adj (old F c k u) (root F c k r) ↔
      k = 1 ∧ F.graph.Adj (.inr u) (.inl r) := Iff.rfl

@[simp] theorem adj_old_old (u v : U) :
    (P F c k).graph.Adj (old F c k u) (old F c k v) ↔
      k = 1 ∧ F.graph.Adj (.inr u) (.inr v) := Iff.rfl

@[simp] theorem adj_root_inner (r : R) (e : F.OrientedEdge c) (i : Fin (k - 1)) :
    (P F c k).graph.Adj (root F c k r) (inner F c k e i) ↔
      (i.val = 0 ∧ Sum.inl r = e.val.1) ∨ (i.val + 2 = k ∧ Sum.inl r = e.val.2) := Iff.rfl

@[simp] theorem adj_inner_root (e : F.OrientedEdge c) (i : Fin (k - 1)) (r : R) :
    (P F c k).graph.Adj (inner F c k e i) (root F c k r) ↔
      (i.val = 0 ∧ Sum.inl r = e.val.1) ∨ (i.val + 2 = k ∧ Sum.inl r = e.val.2) := Iff.rfl

@[simp] theorem adj_old_inner (u : U) (e : F.OrientedEdge c) (i : Fin (k - 1)) :
    (P F c k).graph.Adj (old F c k u) (inner F c k e i) ↔
      (i.val = 0 ∧ Sum.inr u = e.val.1) ∨ (i.val + 2 = k ∧ Sum.inr u = e.val.2) := Iff.rfl

@[simp] theorem adj_inner_old (e : F.OrientedEdge c) (i : Fin (k - 1)) (u : U) :
    (P F c k).graph.Adj (inner F c k e i) (old F c k u) ↔
      (i.val = 0 ∧ Sum.inr u = e.val.1) ∨ (i.val + 2 = k ∧ Sum.inr u = e.val.2) := Iff.rfl

@[simp] theorem adj_oldVertex_oldVertex (v w : R ⊕ U) :
    (P F c k).graph.Adj (oldVertex F c k v) (oldVertex F c k w) ↔
      k = 1 ∧ F.graph.Adj v w := by cases v <;> cases w <;> rfl

@[simp] theorem adj_oldVertex_inner (v : R ⊕ U) (e : F.OrientedEdge c) (i : Fin (k - 1)) :
    (P F c k).graph.Adj (oldVertex F c k v) (inner F c k e i) ↔
      (i.val = 0 ∧ v = e.val.1) ∨ (i.val + 2 = k ∧ v = e.val.2) := by cases v <;> rfl

@[simp] theorem adj_inner_oldVertex (e : F.OrientedEdge c) (i : Fin (k - 1)) (v : R ⊕ U) :
    (P F c k).graph.Adj (inner F c k e i) (oldVertex F c k v) ↔
      (i.val = 0 ∧ v = e.val.1) ∨ (i.val + 2 = k ∧ v = e.val.2) := by cases v <;> rfl

@[simp] theorem adj_inner_inner (e f : F.OrientedEdge c) (i j : Fin (k - 1)) :
    (P F c k).graph.Adj (inner F c k e i) (inner F c k f j) ↔
      e = f ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl

noncomputable instance : DecidableRel (P F c k).graph.Adj := Classical.decRel _

end P
end AnchoredGraph
end Erdos571Proof
