import Mathlib

/-!
# Finite rooted graphs with explicit edge labels

`Incidence V E` is a simple graph presented by a type of edge labels.  The labels are
in bijection with the actual unordered edges (`Incidence.edgeEquiv`).  `Graph` packs
finite root, nonroot and edge types, with independent roots.  Connectedness,
nonemptiness and a bipartition are recorded separately by `Graph.Admissible`.

All cardinalities and balance inequalities below are ordinary natural-number
cardinalities; no rational-density convention is hidden in the definitions.
-/

namespace Erdos571.Rooted

open Function Finset

/-- An edge-labelled presentation of a loopless simple graph. -/
structure Incidence (V E : Type*) where
  left : E → V
  right : E → V
  ne : ∀ e, left e ≠ right e
  unique : ∀ e f, (left e = left f ∧ right e = right f) ∨
    (left e = right f ∧ right e = left f) → e = f

namespace Incidence

variable {V E W : Type*} (I : Incidence V E)

/-- The ordinary simple graph underlying an edge presentation. -/
def graph : SimpleGraph V where
  Adj u v := ∃ e, (u = I.left e ∧ v = I.right e) ∨
    (u = I.right e ∧ v = I.left e)
  symm := ⟨by
    rintro u v ⟨e, h | h⟩
    · exact ⟨e, Or.inr h.symm⟩
    · exact ⟨e, Or.inl h.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨e, h | h⟩
    · exact I.ne e (h.1.symm.trans h.2)
    · exact I.ne e (h.2.symm.trans h.1)⟩

@[simp] theorem adj_iff (u v : V) : I.graph.Adj u v ↔
    ∃ e, (u = I.left e ∧ v = I.right e) ∨
      (u = I.right e ∧ v = I.left e) := Iff.rfl

theorem left_adj_right (e : E) : I.graph.Adj (I.left e) (I.right e) :=
  ⟨e, Or.inl ⟨rfl, rfl⟩⟩

/-- Edge labels really are the unordered edges, not a multigraph surrogate. -/
noncomputable def edgeEquiv : E ≃ I.graph.edgeSet :=
  Equiv.ofBijective (fun e => ⟨s(I.left e, I.right e), I.left_adj_right e⟩) (by
    constructor
    · intro e f h
      exact I.unique e f (Sym2.eq_iff.mp (congrArg Subtype.val h))
    · rintro ⟨uv, huv⟩
      induction uv using Sym2.inductionOn with
      | hf u v =>
        obtain ⟨e, h | h⟩ := huv
        · exact ⟨e, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨h.1.symm, h.2.symm⟩))⟩
        · exact ⟨e, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨h.2.symm, h.1.symm⟩))⟩)

@[simp] theorem edgeEquiv_val (e : E) :
    (I.edgeEquiv e).val = s(I.left e, I.right e) := rfl

theorem card_edgeSet [Fintype E] [Fintype I.graph.edgeSet] :
    Fintype.card I.graph.edgeSet = Fintype.card E :=
  (Fintype.card_congr I.edgeEquiv).symm

theorem card_edgeFinset [Fintype E] [Fintype I.graph.edgeSet] :
    I.graph.edgeFinset.card = Fintype.card E := by
  rw [SimpleGraph.edgeFinset_card, I.card_edgeSet]

/-- Transport an edge presentation along an injective vertex map. -/
def map (f : V ↪ W) : Incidence W E where
  left := f ∘ I.left
  right := f ∘ I.right
  ne e h := I.ne e (f.injective h)
  unique e d h := I.unique e d (by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨f.injective h₁, f.injective h₂⟩
    · exact Or.inr ⟨f.injective h₁, f.injective h₂⟩)

/-- A two-colouring given on edge endpoints proves bipartiteness. -/
theorem bipartite (c : V → Bool) (hc : ∀ e, c (I.left e) ≠ c (I.right e)) :
    I.graph.IsBipartite := by
  apply SimpleGraph.IsBipartiteWith.isBipartite
    (s := {v | c v = false}) (t := {v | c v = true})
  constructor
  · simp [Set.disjoint_left]
  · rintro u v ⟨e, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
    · have := hc e
      cases h₁ : c (I.left e) <;> cases h₂ : c (I.right e) <;> simp_all
    · have := hc e
      cases h₁ : c (I.left e) <;> cases h₂ : c (I.right e) <;> simp_all

/-- Replace every edge of a connected graph by a reachable pair. -/
theorem reachable_map {H : SimpleGraph W} (f : V → W)
    (hf : ∀ e, H.Reachable (f (I.left e)) (f (I.right e)))
    {u v : V} (h : I.graph.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | @cons u v w h p ih =>
    apply SimpleGraph.Reachable.trans ?_ ih
    obtain ⟨e, h | h⟩ := h
    · rcases h with ⟨rfl, rfl⟩
      exact hf e
    · rcases h with ⟨rfl, rfl⟩
      exact (hf e).symm

end Incidence

/-- A finite rooted simple graph with independent roots.  Empty root/nonroot types
are allowed here; the nondegenerate connected bipartite class is `Admissible`. -/
structure Graph where
  Root : Type
  Nonroot : Type
  Edge : Type
  rootFintype : Fintype Root
  nonrootFintype : Fintype Nonroot
  edgeFintype : Fintype Edge
  ends : Incidence (Root ⊕ Nonroot) Edge
  independent : ∀ e, (∃ n, ends.left e = Sum.inr n) ∨
    (∃ n, ends.right e = Sum.inr n)

attribute [instance] Graph.rootFintype Graph.nonrootFintype Graph.edgeFintype

namespace Graph

variable (F : Graph)

abbrev Vertex := F.Root ⊕ F.Nonroot
abbrev toSimpleGraph : SimpleGraph F.Vertex := F.ends.graph

def a : ℕ := Fintype.card F.Nonroot
def b : ℕ := Fintype.card F.Edge
def r : ℕ := Fintype.card F.Root

@[simp] theorem card_vertex : Fintype.card F.Vertex = F.r + F.a :=
  Fintype.card_sum

theorem card_edges [Fintype F.toSimpleGraph.edgeSet] :
    F.toSimpleGraph.edgeFinset.card = F.b := F.ends.card_edgeFinset

theorem roots_independent (u v : F.Root) :
    ¬ F.toSimpleGraph.Adj (Sum.inl u) (Sum.inl v) := by
  rintro ⟨e, h | h⟩ <;> rcases h with ⟨h₁, h₂⟩ <;>
    rcases F.independent e with ⟨n, hn⟩ | ⟨n, hn⟩ <;> simp_all

/-- Whether a vertex belongs to a selected set of nonroots. -/
def Selected (S : Finset F.Nonroot) : F.Vertex → Prop
  | .inl _ => False
  | .inr n => n ∈ S

@[simp] theorem selected_root (S : Finset F.Nonroot) (r : F.Root) :
    ¬ F.Selected S (.inl r) := id

@[simp] theorem selected_nonroot (S : Finset F.Nonroot) (n : F.Nonroot) :
    F.Selected S (.inr n) ↔ n ∈ S := Iff.rfl

/-- The labels of all edges with at least one endpoint in `S`. -/
noncomputable def incidentEdges (S : Finset F.Nonroot) : Finset F.Edge := by
  classical
  exact univ.filter (fun e => F.Selected S (F.ends.left e) ∨ F.Selected S (F.ends.right e))

@[simp] theorem mem_incidentEdges (S : Finset F.Nonroot) (e : F.Edge) :
    e ∈ F.incidentEdges S ↔
      F.Selected S (F.ends.left e) ∨ F.Selected S (F.ends.right e) := by
  classical
  simp [incidentEdges]

@[simp] theorem incidentEdges_empty : F.incidentEdges ∅ = ∅ := by
  classical
  ext e
  simp only [mem_incidentEdges, Finset.notMem_empty, iff_false, not_or]
  cases h : F.ends.left e <;> cases h' : F.ends.right e <;> simp [Selected]

@[simp] theorem incidentEdges_univ : F.incidentEdges univ = univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro e
  rw [mem_incidentEdges]
  rcases F.independent e with ⟨n, hn⟩ | ⟨n, hn⟩
  · simp [hn]
  · simp [hn]

/-- Incident-edge balancedness.  Including the empty set is harmless and convenient. -/
def Balanced : Prop :=
  ∀ S : Finset F.Nonroot, F.b * S.card ≤ F.a * (F.incidentEdges S).card

theorem balanced_iff_nonempty : F.Balanced ↔
    ∀ S : Finset F.Nonroot, S.Nonempty →
      F.b * S.card ≤ F.a * (F.incidentEdges S).card := by
  constructor
  · intro h S _
    exact h S
  · intro h S
    by_cases hS : S.Nonempty
    · exact h S hS
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [this]

/-- Explicit bipartition data, also used to determine which new apices are retained. -/
structure Bicoloring where
  side : F.Vertex → Bool
  proper : ∀ e, side (F.ends.left e) ≠ side (F.ends.right e)

theorem Bicoloring.isBipartite (c : F.Bicoloring) : F.toSimpleGraph.IsBipartite :=
  F.ends.bipartite c.side c.proper

/-- The class of finite rooted graphs used in the Erdős 571 construction. -/
structure Admissible : Prop where
  roots_nonempty : Nonempty F.Root
  nonroots_nonempty : Nonempty F.Nonroot
  connected : F.toSimpleGraph.Connected
  bipartite : F.toSimpleGraph.IsBipartite

/-- Relabeling on `Fin` for direct use with `extremalNumber`. -/
noncomputable def finGraph : SimpleGraph (Fin (F.r + F.a)) :=
  F.toSimpleGraph.map ((Fintype.equivFin F.Vertex).trans (finCongr F.card_vertex))

noncomputable def finIso : F.toSimpleGraph ≃g F.finGraph :=
  SimpleGraph.Iso.map ((Fintype.equivFin F.Vertex).trans (finCongr F.card_vertex)) _

theorem finGraph_bipartite (h : F.toSimpleGraph.IsBipartite) : F.finGraph.IsBipartite := by
  exact h.map ((Fintype.equivFin F.Vertex).trans (finCongr F.card_vertex)).toEmbedding

theorem finGraph_connected (h : F.toSimpleGraph.Connected) : F.finGraph.Connected :=
  h.map F.finIso.toHom F.finIso.toEquiv.surjective

theorem exists_fin_relabel (h : F.toSimpleGraph.IsBipartite) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite ∧ Nonempty (F.toSimpleGraph ≃g G) :=
  ⟨F.r + F.a, F.finGraph, F.finGraph_bipartite h, ⟨F.finIso⟩⟩

end Graph
end Erdos571.Rooted
