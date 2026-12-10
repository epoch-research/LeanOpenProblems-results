import Submission.Upper.PathInteriors

/-!
# An independent two-apex subdivision and its path-copy interface

For a properly two-coloured core `H`, `graph H side k` is `A_(k+1)(H)`:
every core edge is replaced by a path with `k` internal vertices, and every
core vertex has a direct edge to the apex of its original part. Both apices
are retained. No rooted-graph conventions enter this definition.

`PathSystem.toCopy` assembles an actual injective graph copy from disjoint
indexed paths. `CopyProperty` is the only interface the eventual upper proof
needs from a particular new forbidden graph.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper.ApexSubdivision

open Function SimpleGraph

variable {W V : Type*}

/-- Orient a core edge from the false side to the true side, exactly once. -/
abbrev Edge (H : SimpleGraph W) (side : W → Bool) :=
  {e : W × W // H.Adj e.1 e.2 ∧ side e.1 = false ∧ side e.2 = true}

namespace Edge

variable {H : SimpleGraph W} {side : W → Bool}

def left (e : Edge H side) : W := e.val.1
def right (e : Edge H side) : W := e.val.2

theorem ne (e : Edge H side) : e.left ≠ e.right := H.ne_of_adj e.property.1

/-- A proper colouring ensures that every edge has exactly one of the two
orientations represented by `Edge`. -/
theorem covers (hside : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v)
    {u v : W} (huv : H.Adj u v) :
    ∃ e : Edge H side, (e.left = u ∧ e.right = v) ∨ (e.left = v ∧ e.right = u) := by
  cases hu : side u <;> cases hv : side v
  · exact ((hside huv) (hu.trans hv.symm)).elim
  · exact ⟨⟨(u, v), huv, hu, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(v, u), huv.symm, hv, hu⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ((hside huv) (hu.trans hv.symm)).elim

end Edge

/-- Original core vertices, internal vertices indexed by oriented edge, and
both direct apices. The index `k` counts internal vertices, not edges. -/
abbrev Vertex (H : SimpleGraph W) (side : W → Bool) (k : ℕ) :=
  (W ⊕ (Edge H side × Fin k)) ⊕ Bool

/-- The vertex sequence of a canonical subdivided core edge. -/
def chainVertex (H : SimpleGraph W) (side : W → Bool) (k : ℕ) (e : Edge H side) :
    Fin (k + 2) → Vertex H side k :=
  Fin.cons (.inl (.inl e.left))
    (Fin.snoc (fun i => .inl (.inr (e, i))) (.inl (.inl e.right)))

/-- A canonical edge chain never repeats a vertex. -/
theorem chainVertex_injective (H : SimpleGraph W) (side : W → Bool) (k : ℕ)
    (e : Edge H side) : Injective (chainVertex H side k e) := by
  rw [chainVertex, Fin.cons_injective_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.lastCases ?_ (fun i hi => ?_) j hj
    · intro he
      have h : e.right = e.left := by simpa using he
      exact e.ne h.symm
    · simp at hi
  · rw [Fin.snoc_injective_iff]
    constructor
    · intro i j hij
      simpa using hij
    · rintro ⟨i, hi⟩
      cases hi

/-- Directed generating edges: consecutive chain positions and direct apex
edges. Symmetrizing this relation gives the ordinary, non-induced target. -/
def Step (H : SimpleGraph W) (side : W → Bool) (k : ℕ)
    (a b : Vertex H side k) : Prop :=
  (∃ (e : Edge H side) (i : Fin (k + 1)),
    a = chainVertex H side k e i.castSucc ∧ b = chainVertex H side k e i.succ) ∨
  (∃ w : W, a = .inr (side w) ∧ b = .inl (.inl w))

/-- `A_(k+1)(H)` for a proper side colouring. -/
def graph (H : SimpleGraph W) (side : W → Bool) (k : ℕ) :
    SimpleGraph (Vertex H side k) := SimpleGraph.fromRel (Step H side k)

theorem chain_adj (H : SimpleGraph W) (side : W → Bool) (k : ℕ)
    (e : Edge H side) (i : Fin (k + 1)) :
    (graph H side k).Adj (chainVertex H side k e i.castSucc) (chainVertex H side k e i.succ) := by
  rw [graph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨e, i, rfl, rfl⟩)⟩
  intro he
  have hi := chainVertex_injective H side k e he
  have hv := congrArg Fin.val hi
  simp at hv

theorem apex_adj (H : SimpleGraph W) (side : W → Bool) (k : ℕ) (w : W) :
    (graph H side k).Adj (.inr (side w)) (.inl (.inl w)) := by
  rw [graph, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inr ⟨w, rfl, rfl⟩)⟩

/-- Its vertex count is the expected subdivision count plus two. -/
theorem card_vertex [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (side : W → Bool) (k : ℕ) :
    Fintype.card (Vertex H side k) = Fintype.card W + Fintype.card (Edge H side) * k + 2 := by
  simp

/-- A concrete apex/subdivision path system in a host graph. Every separation
condition is explicit: shared endpoints are allowed only at designated cores;
interiors avoid every core and both apices and are mutually disjoint. -/
structure PathSystem (H : SimpleGraph W) (side : W → Bool) (k : ℕ) (G : SimpleGraph V) where
  proper_side : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v
  core : W ↪ V
  apex : Bool ↪ V
  core_apex : ∀ w s, core w ≠ apex s
  path : Edge H side → FPath G (k + 1)
  start : ∀ e, (path e).val.start = core e.left
  finish : ∀ e, (path e).val.finish = core e.right
  apex_adj : ∀ w, G.Adj (apex (side w)) (core w)
  inner_core : ∀ e i w, (path e).vertex (FPath.innerIndex k i) ≠ core w
  inner_apex : ∀ e i s, (path e).vertex (FPath.innerIndex k i) ≠ apex s
  inner_disjoint : ∀ e e', e ≠ e' → ∀ i j,
    (path e).vertex (FPath.innerIndex k i) ≠ (path e').vertex (FPath.innerIndex k j)

namespace PathSystem

variable {H : SimpleGraph W} {side : W → Bool} {k : ℕ} {G : SimpleGraph V}
variable (P : PathSystem H side k G)

/-- The placement of all actual target vertices. -/
def placement : Vertex H side k → V
  | .inl (.inl w) => P.core w
  | .inl (.inr (e, i)) => (P.path e).vertex (FPath.innerIndex k i)
  | .inr s => P.apex s

/-- Interior separation gives global injectivity, not merely edgewise
injectivity of the paths. -/
theorem placement_injective : Injective P.placement := by
  classical
  intro a b hab
  rcases a with (w | ⟨e, i⟩) | s <;> rcases b with (w' | ⟨e', j⟩) | s' <;>
    simp only [placement] at hab
  · cases P.core.injective hab; rfl
  · exact (P.inner_core e' j w hab.symm).elim
  · exact (P.core_apex w s' hab).elim
  · exact (P.inner_core e i w' hab).elim
  · by_cases he : e = e'
    · subst e'
      have hi := (P.path e).property hab
      have hij : i = j := by
        apply Fin.ext
        have := congrArg Fin.val hi
        dsimp [FPath.innerIndex] at this
        omega
      subst j
      rfl
    · exact (P.inner_disjoint e e' he i j hab).elim
  · exact (P.inner_apex e i s' hab).elim
  · exact (P.core_apex w' s hab.symm).elim
  · exact (P.inner_apex e' j s hab.symm).elim
  · cases P.apex.injective hab; rfl

/-- Placing a canonical chain gives exactly the supplied host path. -/
theorem placement_chain (e : Edge H side) (i : Fin (k + 2)) :
    P.placement (chainVertex H side k e i) = (P.path e).vertex i := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i
  · simpa [chainVertex, placement, FPath.vertex, FWalk.start] using (P.start e).symm
  · simpa [chainVertex, placement, FPath.vertex, FWalk.finish] using (P.finish e).symm
  · simp only [chainVertex, Fin.cons_succ, Fin.snoc_castSucc, placement]
    rfl

/-- Assemble a genuine ordinary graph copy of `A_(k+1)(H)`. -/
def toCopy : (graph H side k).Copy G where
  toHom := {
    toFun := P.placement
    map_rel' := by
      have hstep : ∀ a b, Step H side k a b → G.Adj (P.placement a) (P.placement b) := by
        intro a b hab
        rcases hab with ⟨e, i, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
        · rw [P.placement_chain, P.placement_chain]
          exact (P.path e).val.property i
        · exact P.apex_adj w
      intro a b hab
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_, hab | hba⟩
      · exact hstep a b hab
      · exact (hstep b a hba).symm }
  injective' := P.placement_injective

/-- Setwise-disjoint interiors imply the pointwise separation field needed by
`PathSystem`, so finite packings can be connected without recoding paths. -/
theorem inner_ne_of_disjoint {e e' : Edge H side}
    (hdisj : Disjoint (P.path e).interior (P.path e').interior) (i j : Fin k) :
    (P.path e).vertex (FPath.innerIndex k i) ≠ (P.path e').vertex (FPath.innerIndex k j) := by
  intro he
  exact (Finset.disjoint_left.mp hdisj) ((P.path e).inner_mem i)
    (he ▸ (P.path e').inner_mem j)

end PathSystem

/-- Abstract interface for a particular new forbidden graph. It only asks for
containment whenever an actual two-apex path system is supplied. It does not
assume an extremal bound, regularization, or the upper-transfer conclusion. -/
def CopyProperty {T : Type*} (F : SimpleGraph T) (H : SimpleGraph W)
    (side : W → Bool) (k : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Nonempty (PathSystem H side k G) → F ⊑ G

/-- Any fixed graph contained in the augmentation has the required copy
property. This is the intended bridge for the rooted framework's Ψ-powers. -/
theorem copyProperty_of_contained {T : Type*} (F : SimpleGraph T) (H : SimpleGraph W)
    (side : W → Bool) (k : ℕ) (hF : F ⊑ graph H side k) :
    CopyProperty F H side k := by
  intro n G ⟨P⟩
  exact hF.trans ⟨P.toCopy⟩

theorem graph_copyProperty (H : SimpleGraph W) (side : W → Bool) (k : ℕ) :
    CopyProperty (graph H side k) H side k := by
  intro n G ⟨P⟩
  exact ⟨P.toCopy⟩

end Erdos571.Upper.ApexSubdivision
