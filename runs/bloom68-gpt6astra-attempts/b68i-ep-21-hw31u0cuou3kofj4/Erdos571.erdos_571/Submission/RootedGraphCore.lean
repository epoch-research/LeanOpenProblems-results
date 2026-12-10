import Submission.AnchoredGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Finite edge-indexed rooted graphs

An edge index is certified to specify exactly one unordered edge, without loops
or repetitions. Thus the counts below are counts of ordinary simple-graph edges,
not multigraph counts. The orientation is only bookkeeping for a bipartition.
-/

open scoped BigOperators

namespace RootedGraph

structure EdgeGraph (V E : Type*) where
  src : E → V
  dst : E → V
  ne : ∀ e, src e ≠ dst e
  unique : ∀ e f, (src e = src f ∧ dst e = dst f) ∨
    (src e = dst f ∧ dst e = src f) → e = f

namespace EdgeGraph
variable {V E : Type*} (N : EdgeGraph V E)

def graph : SimpleGraph V where
  Adj x y := ∃ e, (x = N.src e ∧ y = N.dst e) ∨ (x = N.dst e ∧ y = N.src e)
  symm := ⟨by rintro x y ⟨e, h | h⟩ <;> exact ⟨e, by tauto⟩⟩
  loopless := ⟨by
    rintro x ⟨e, h | h⟩
    · exact N.ne e (h.1.symm.trans h.2)
    · exact N.ne e (h.2.symm.trans h.1)⟩

theorem edge_adj (e : E) : N.graph.Adj (N.src e) (N.dst e) :=
  ⟨e, Or.inl ⟨rfl, rfl⟩⟩

def edgeMap (e : E) : N.graph.edgeSet := ⟨s(N.src e, N.dst e), N.edge_adj e⟩

theorem edgeMap_bijective : Function.Bijective N.edgeMap := by
  constructor
  · intro e f h
    exact N.unique e f (Sym2.eq_iff.mp (congrArg Subtype.val h))
  · rintro ⟨q, hq⟩
    induction q using Sym2.inductionOn with
    | _ x y =>
      rcases hq with ⟨e, h | h⟩
      · exact ⟨e, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨h.1.symm, h.2.symm⟩))⟩
      · exact ⟨e, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨h.2.symm, h.1.symm⟩))⟩

noncomputable def edgeEquiv : E ≃ N.graph.edgeSet := Equiv.ofBijective _ N.edgeMap_bijective

noncomputable def incident [Fintype E] (S : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => N.src e ∈ S ∨ N.dst e ∈ S)).card

theorem card_edges [Fintype V] [Fintype E] :
    Nat.card N.graph.edgeSet = Fintype.card E := by
  rw [Nat.card_congr N.edgeEquiv.symm, Nat.card_eq_fintype_card]

/-- The incident-edge count agrees with the usual unordered-edge definition. -/
theorem incident_eq [Fintype E] (S : Finset V) :
    N.incident S = Nat.card {e : N.graph.edgeSet // ∃ v ∈ S, v ∈ e.val} := by
  classical
  let f : {e : E // N.src e ∈ S ∨ N.dst e ∈ S} ≃
      {e : N.graph.edgeSet // ∃ v ∈ S, v ∈ e.val} :=
    N.edgeEquiv.subtypeEquiv (by
      intro e
      simp only [edgeEquiv, Equiv.ofBijective_apply, edgeMap, Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · exact ⟨N.src e, h, Or.inl rfl⟩
        · exact ⟨N.dst e, h, Or.inr rfl⟩
      · rintro ⟨v, hv, rfl | rfl⟩ <;> tauto)
  rw [← Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Reorient an edge without changing the ordinary graph or incident counts. -/
def orient (c : V → Fin 2) : EdgeGraph V E where
  src e := if c (N.src e) = 0 then N.src e else N.dst e
  dst e := if c (N.src e) = 0 then N.dst e else N.src e
  ne e := by split <;> exact (by first | exact N.ne e | exact (N.ne e).symm)
  unique e f h := by
    split_ifs at h <;> apply N.unique e f <;> tauto

@[simp] theorem orient_graph (c : V → Fin 2) : (N.orient c).graph = N.graph := by
  ext x y
  change (∃ e, _) ↔ ∃ e, _
  apply exists_congr
  intro e
  dsimp [orient]
  split_ifs <;> tauto

@[simp] theorem orient_incident [Fintype E] (c : V → Fin 2) (S : Finset V) :
    (N.orient c).incident S = N.incident S := by
  classical
  unfold incident
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp [orient]
  split_ifs <;> tauto

end EdgeGraph

/-- A bipartite graph, with a specified (not necessarily one-sided) root set. -/
structure Frame (V E : Type*) where
  net : EdgeGraph V E
  root : V → Prop
  color : V → Fin 2
  src_color : ∀ e, color (net.src e) = 0
  dst_color : ∀ e, color (net.dst e) = 1

namespace Frame
variable {V E : Type*} (F : Frame V E)
abbrev Root := {v : V // F.root v}
abbrev Nonroot := {v : V // ¬ F.root v}
noncomputable instance [Finite V] : Fintype F.Root := Fintype.ofFinite _
noncomputable instance [Finite V] : Fintype F.Nonroot := Fintype.ofFinite _
abbrev graph := F.net.graph

def Independent : Prop := ∀ e, ¬ (F.root (F.net.src e) ∧ F.root (F.net.dst e))

structure Valid : Prop where
  independent : F.Independent
  root_nonempty : Nonempty F.Root
  nonroot_nonempty : Nonempty F.Nonroot
  connected : F.graph.Connected

noncomputable def a [Finite V] : ℕ := Fintype.card F.Nonroot
noncomputable def b (_F : Frame V E) [Fintype E] : ℕ := Fintype.card E

/-- Cross-multiplied, integral incident-edge balance, including the empty set. -/
def Balanced [Finite V] [Fintype E] : Prop :=
  ∀ S : Finset V, (∀ v ∈ S, ¬ F.root v) →
    (F.b : ℤ) * S.card ≤ (F.a : ℤ) * F.net.incident S

def coloring : F.graph.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk F.color (by
    rintro x y ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp [F.src_color, F.dst_color])

theorem isBipartite : F.graph.IsBipartite := ⟨F.coloring⟩

/-- Construct an oriented frame from any proper two-coloring. -/
def ofColor (N : EdgeGraph V E) (R : V → Prop) (c : V → Fin 2)
    (hc : ∀ e, c (N.src e) ≠ c (N.dst e)) : Frame V E where
  net := N.orient c
  root := R
  color := c
  src_color e := by
    dsimp [EdgeGraph.orient]
    split_ifs with h
    · exact h
    · have := hc e; have := (c (N.src e)).isLt; have := (c (N.dst e)).isLt
      apply Fin.ext; simp only [Fin.val_zero]; omega
  dst_color e := by
    dsimp [EdgeGraph.orient]
    split_ifs with h
    · have := hc e; have := (c (N.dst e)).isLt
      apply Fin.ext; simp only [Fin.val_one]; have := congrArg Fin.val h; omega
    · have := (c (N.src e)).isLt
      apply Fin.ext; simp only [Fin.val_one]; omega

end Frame

/-- Transport reachability when an edge is replaced by a walk. -/
theorem reachable_lift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ {x y}, G.Adj x y → H.Reachable (f x) (f y))
    {x y : V} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h p ih => exact (hf h).trans ih

end RootedGraph
