import Submission.Construction.AnchoredRoots

/-!
# The public two-anchor constructions `Bm` and `Am`

For `m ≥ 1`, `Bm G c m` replaces every edge of `G` by a private length-`m` path and
adds two distinct anchors, one for each old colour class, adjacent to all old vertices in
that class. `Am G c R m` instead joins the anchors only to old nonroots and discards
exactly those anchors that would be isolated. All old roots are retained in `AmRoots`.

The definitions are total at `m = 0`, where the convention is length one. All edge-count
statements referring to length `m` assume `1 ≤ m`.
-/

open SimpleGraph

namespace Erdos571Proof

open Classical

variable {V : Type*}

/-- The old nonroots, as a finset. -/
noncomputable def oldNonroots [Fintype V] (R : Finset V) : Finset V := Finset.univ \ R

@[simp] theorem mem_oldNonroots [Fintype V] (R : Finset V) (v : V) :
    v ∈ oldNonroots R ↔ v ∉ R := by simp [oldNonroots]

@[simp] theorem card_oldNonroots [Fintype V] (R : Finset V) :
    (oldNonroots R).card = Fintype.card V - R.card := by
  simp [oldNonroots, Finset.card_sdiff]

/-- The retained root anchors: precisely old colours containing a nonroot. -/
abbrev ActiveAnchor {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (R : Finset V) :=
  {i : Fin 2 // ∃ v : V, v ∉ R ∧ c v = i}

noncomputable instance {G : SimpleGraph V} (c : G.Coloring (Fin 2)) (R : Finset V) :
    Fintype (ActiveAnchor c R) := by infer_instance

/-- Assign an old nonroot to its retained anchor. -/
noncomputable def nonrootAnchor [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) (R : Finset V) (v : {v // v ∈ oldNonroots R}) :
    ActiveAnchor c R := ⟨c v, v, (mem_oldNonroots R v).mp v.property, rfl⟩

/-- Vertex type for `Bm`, including both anchors even when an old class is empty. -/
abbrev BmVertex (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (m : ℕ) :=
  AnchoredVertex G c (m - 1) (Fin 2)

/-- Replace every old edge by a private length-`m` path, and join two new anchors to
all vertices in the respective old bipartition classes (`m ≥ 1`). -/
noncomputable def Bm [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (m : ℕ) :
    SimpleGraph (BmVertex G c m) :=
  anchoredGraph G c (m - 1) Finset.univ (fun v => c v)

/-- Vertex type for `Am`; anchors with no old nonroot neighbours are omitted. -/
abbrev AmVertex (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (R : Finset V) (m : ℕ) :=
  AnchoredVertex G c (m - 1) (ActiveAnchor c R)

/-- Rooted two-anchor construction: subdivide all old edges, attach retained anchors
only to old nonroots, and keep all old roots. It is an ordinary simple graph. -/
noncomputable def Am [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) : SimpleGraph (AmVertex G c R m) :=
  anchoredGraph G c (m - 1) (oldNonroots R) (nonrootAnchor c R)

/-- The roots of `Am`: the old roots together with all retained anchors. -/
noncomputable def AmRoots (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) : Finset (AmVertex G c R m) :=
  anchoredRoots G c (m - 1) R

variable [Fintype V] {G : SimpleGraph V} {c : G.Coloring (Fin 2)} {R : Finset V} {m : ℕ}

/-- An explicit proper colouring of `Bm`, including both parity cases for `m`. -/
noncomputable def BmColoring (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (m : ℕ) :
    (Bm G c m).Coloring (Fin 2) :=
  anchoredColoring (G := G) (c := c) (k := m - 1) Finset.univ
    (fun v => c v) id (fun _ => rfl)

/-- An explicit proper colouring of `Am`, including both parity cases for `m`. -/
noncomputable def AmColoring (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) : (Am G c R m).Coloring (Fin 2) :=
  anchoredColoring (oldNonroots R) (nonrootAnchor c R) Subtype.val (fun _ => rfl)

/-- Both-anchor subdivisions are bipartite. -/
theorem Bm_isBipartite (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (m : ℕ) :
    (Bm G c m).IsBipartite := ⟨BmColoring G c m⟩

/-- Rooted anchor subdivisions are bipartite. -/
theorem Am_isBipartite (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) : (Am G c R m).IsBipartite := ⟨AmColoring G c R m⟩

/-- `Bm` is connected if the old graph is connected and both old colours occur.
The additional hypothesis is necessary for a singleton old graph, since `Bm` keeps both anchors. -/
theorem Bm_connected_of_surjective (hG : G.Connected) (hc : Function.Surjective c) (m : ℕ) :
    (Bm G c m).Connected := by
  apply anchoredGraph_connected _ _ hG
  intro i
  obtain ⟨v, hv⟩ := hc i
  exact ⟨⟨v, Finset.mem_univ _⟩, hv⟩

/-- A connected old graph with an edge gives connected `Bm`. -/
theorem Bm_connected (hG : G.Connected) (hE : ∃ v w, G.Adj v w) (m : ℕ) :
    (Bm G c m).Connected := by
  apply Bm_connected_of_surjective hG
  obtain ⟨v, w, h⟩ := hE
  rcases edge_color_orientation (c := c) h with hc | hc
  · intro i
    fin_cases i
    · exact ⟨v, hc.1⟩
    · exact ⟨w, hc.2⟩
  · intro i
    fin_cases i
    · exact ⟨w, hc.2⟩
    · exact ⟨v, hc.1⟩

/-- Discarding unused new anchors makes `Am` connected whenever the old graph is connected. -/
theorem Am_connected (hG : G.Connected) (R : Finset V) (m : ℕ) :
    (Am G c R m).Connected := by
  apply anchoredGraph_connected _ _ hG
  intro i
  obtain ⟨v, hv, hc⟩ := i.property
  refine ⟨⟨v, (mem_oldNonroots R v).mpr hv⟩, ?_⟩
  exact Subtype.ext hc

@[simp] theorem oldVertex_mem_AmRoots (v : V) :
    oldVertex v ∈ AmRoots G c R m ↔ v ∈ R := oldVertex_mem_anchoredRoots R v

@[simp] theorem innerVertex_not_mem_AmRoots (e : OrientedEdge G c) (j : Fin (m - 1)) :
    innerVertex e j ∉ AmRoots G c R m := innerVertex_not_mem_anchoredRoots R e j

@[simp] theorem anchorVertex_mem_AmRoots (i : ActiveAnchor c R) :
    anchorVertex i ∈ AmRoots G c R m := anchorVertex_mem_anchoredRoots R i

/-- Nonempty roots are preserved. -/
theorem Am_roots_nonempty (hR : R.Nonempty) (m : ℕ) : (AmRoots G c R m).Nonempty :=
  anchoredRoots_nonempty hR

/-- Independent roots are preserved, for arbitrary old bipartite graphs including cycles. -/
theorem Am_roots_independent (hR : G.IsIndepSet (R : Set V)) (m : ℕ) :
    (Am G c R m).IsIndepSet (AmRoots G c R m : Set _) := by
  apply anchoredGraph_roots_independent _ _ _ hR
  exact Finset.disjoint_left.mpr (fun v hv hr => (mem_oldNonroots R v).mp hv hr)

/-- Exact rooted vertex parameter: `a' = a + (m - 1)b`. -/
theorem Am_nonrootCount (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (m : ℕ) :
    Fintype.card (AmVertex G c R m) - (AmRoots G c R m).card =
      (Fintype.card V - R.card) + (m - 1) * G.edgeSet.ncard :=
  anchoredGraph_nonrootCount R

/-- Exact rooted edge parameter: `b' = a + mb`, for genuine positive path lengths. -/
theorem Am_edgeCount (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (R : Finset V) (hm : 1 ≤ m) :
    (Am G c R m).edgeSet.ncard = (Fintype.card V - R.card) + m * G.edgeSet.ncard := by
  rw [Am, anchoredGraph_edgeCount, card_oldNonroots, Nat.sub_add_cancel hm, Nat.add_comm]

/-- Total vertices of the unrooted construction. -/
theorem Bm_vertexCount (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (m : ℕ) :
    Fintype.card (BmVertex G c m) = Fintype.card V + (m - 1) * G.edgeSet.ncard + 2 := by
  simpa using (anchoredVertex_card (G := G) (c := c) (k := m - 1) (A := Fin 2))

/-- Exact edge count of the unrooted construction. -/
theorem Bm_edgeCount (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (hm : 1 ≤ m) :
    (Bm G c m).edgeSet.ncard = Fintype.card V + m * G.edgeSet.ncard := by
  rw [Bm, anchoredGraph_edgeCount, Finset.card_univ, Nat.sub_add_cancel hm, Nat.add_comm]

end Erdos571Proof
