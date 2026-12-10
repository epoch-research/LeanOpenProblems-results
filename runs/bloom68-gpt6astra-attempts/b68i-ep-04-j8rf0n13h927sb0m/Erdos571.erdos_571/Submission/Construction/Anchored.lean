import Submission.Construction.Oriented

/-!
# Ordinary subdivisions with anchor spokes

The internal parameter `k` counts inserted vertices on each old edge; paths therefore have
length `k + 1`. The public `Bm` and `Am` definitions use `k = m - 1`.
The arbitrary anchor type and spoke assignment allow unused anchors to be removed without
changing any old vertex, path vertex, or edge.
-/

open SimpleGraph

namespace Erdos571Proof

open Classical

/-- Tagged old vertices, private path interiors, and anchors. -/
abbrev AnchoredVertex {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2))
    (k : ℕ) (A : Type*) := V ⊕ ((OrientedEdge G c × Fin k) ⊕ A)

/-- The old-vertex inclusion. -/
abbrev oldVertex {V A : Type*} {G : SimpleGraph V} {c : G.Coloring (Fin 2)} {k : ℕ}
    (v : V) : AnchoredVertex G c k A := Sum.inl v

/-- The private internal vertex at position `j + 1` on an oriented old edge. -/
abbrev innerVertex {V A : Type*} {G : SimpleGraph V} {c : G.Coloring (Fin 2)} {k : ℕ}
    (e : OrientedEdge G c) (j : Fin k) : AnchoredVertex G c k A :=
  Sum.inr (Sum.inl (e, j))

/-- An anchor vertex; it is never an old vertex or a path interior. -/
abbrev anchorVertex {V A : Type*} {G : SimpleGraph V} {c : G.Coloring (Fin 2)} {k : ℕ}
    (a : A) : AnchoredVertex G c k A := Sum.inr (Sum.inr a)

noncomputable instance {V A : Type*} [Fintype V] [Fintype A] (G : SimpleGraph V)
    (c : G.Coloring (Fin 2)) (k : ℕ) : Fintype (AnchoredVertex G c k A) := by
  unfold AnchoredVertex
  infer_instance

variable {V A : Type*} {G : SimpleGraph V} {c : G.Coloring (Fin 2)} {k : ℕ}

/-- The `k + 2` consecutive vertices along one old edge's replacement path. -/
def pathVertex (e : OrientedEdge G c) (i : Fin (k + 2)) : AnchoredVertex G c k A :=
  if h₀ : i.val = 0 then oldVertex e.1.1
  else if h₁ : i.val = k + 1 then oldVertex e.1.2
  else innerVertex e ⟨i.val - 1, by omega⟩

@[simp] theorem pathVertex_zero (e : OrientedEdge G c) :
    pathVertex (A := A) (k := k) e 0 = oldVertex e.1.1 := by simp [pathVertex]

@[simp] theorem pathVertex_last (e : OrientedEdge G c) :
    pathVertex (A := A) e (Fin.last (k + 1)) = oldVertex e.1.2 := by
  simp [pathVertex]

@[simp] theorem pathVertex_inner (e : OrientedEdge G c) (j : Fin k) :
    pathVertex (A := A) e ⟨j.val + 1, by omega⟩ = innerVertex e j := by
  simp [pathVertex, Nat.ne_of_lt j.isLt]

/-- A coordinate used only to distinguish consecutive edges, not to identify vertices. -/
def pathCoordinate : AnchoredVertex G c k A → ℕ
  | Sum.inl v => (k + 1) * (c v).val
  | Sum.inr (Sum.inl (_, j)) => j.val + 1
  | Sum.inr (Sum.inr _) => 0

@[simp] theorem pathCoordinate_pathVertex (e : OrientedEdge G c) (i : Fin (k + 2)) :
    pathCoordinate (pathVertex (A := A) e i) = i.val := by
  unfold pathVertex
  split_ifs with h₀ h₁
  · simp [pathCoordinate, e.2.2.1, h₀]
  · simp [pathCoordinate, e.2.2.2, h₁]
  · simp only [pathCoordinate]
    omega

/-- Each replacement path has distinct vertices. -/
theorem pathVertex_injective (e : OrientedEdge G c) :
    Function.Injective (pathVertex (A := A) (k := k) e) := by
  intro i j h
  apply Fin.ext
  simpa using congrArg pathCoordinate h

/-- Path interiors are private to the old edge carrying them. -/
theorem pathVertex_eq_internal_edge {e f : OrientedEdge G c} {i j : Fin (k + 2)}
    (hi : 0 < i.val) (hi' : i.val < k + 1)
    (h : pathVertex (A := A) e i = pathVertex f j) : e = f := by
  have hij : i = j := Fin.ext (by simpa using congrArg pathCoordinate h)
  subst j
  have h₀ : i.val ≠ 0 := by omega
  have h₁ : i.val ≠ k + 1 := by omega
  simpa [pathVertex, h₀, h₁] using h

/-- No replacement-path vertex is an anchor. -/
theorem pathVertex_ne_anchor (e : OrientedEdge G c) (i : Fin (k + 2)) (a : A) :
    pathVertex e i ≠ anchorVertex a := by
  unfold pathVertex
  split_ifs <;> simp

/-- A consecutive ordered endpoint pair determines its old edge and its position. -/
theorem pathSegment_injective :
    Function.Injective (fun ei : OrientedEdge G c × Fin (k + 1) =>
      (pathVertex (A := A) ei.1 ei.2.castSucc, pathVertex (A := A) ei.1 ei.2.succ)) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  have h₀ := congrArg Prod.fst h
  have h₁ := congrArg Prod.snd h
  have hij : i = j := Fin.ext (by simpa using congrArg pathCoordinate h₀)
  subst j
  suffices he : e = f from Prod.ext he rfl
  by_cases hi : i.val = 0
  · by_cases hk : k = 0
    · subst k
      have hi' : i = 0 := Fin.ext hi
      subst i
      have he₀ : e.1.1 = f.1.1 := by simpa [pathVertex] using h₀
      have he₁ : e.1.2 = f.1.2 := by simpa [pathVertex] using h₁
      exact Subtype.ext (Prod.ext he₀ he₁)
    · exact pathVertex_eq_internal_edge (i := i.succ) (j := i.succ)
        (by change 0 < i.val + 1; omega) (by change i.val + 1 < k + 1; omega) h₁
  · exact pathVertex_eq_internal_edge (i := i.castSucc) (j := i.castSucc)
      (by change 0 < i.val; omega) (by simpa using i.isLt) h₀

/-- Edge labels: one label for each path segment, and one for each spoke. -/
abbrev AnchoredEdge (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (k : ℕ) (T : Finset V) :=
  (OrientedEdge G c × Fin (k + 1)) ⊕ {v // v ∈ T}

/-- First endpoints of path-segment and spoke labels. -/
def anchoredLeft (T : Finset V) : AnchoredEdge G c k T → AnchoredVertex G c k A
  | Sum.inl (e, i) => pathVertex e i.castSucc
  | Sum.inr v => oldVertex v

/-- Second endpoints; `a` assigns each eligible old vertex to its anchor. -/
def anchoredRight (T : Finset V) (a : {v // v ∈ T} → A) :
    AnchoredEdge G c k T → AnchoredVertex G c k A
  | Sum.inl (e, i) => pathVertex e i.succ
  | Sum.inr v => anchorVertex (a v)

/-- The ordinary simple graph consisting of private subdivision paths and anchor spokes. -/
def anchoredGraph (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (k : ℕ)
    (T : Finset V) (a : {v // v ∈ T} → A) : SimpleGraph (AnchoredVertex G c k A) :=
  presentedGraph (anchoredLeft T) (anchoredRight T a)

/-- All presented edges have distinct endpoints. -/
theorem anchored_endpoints_ne (T : Finset V) (a : {v // v ∈ T} → A)
    (e : AnchoredEdge G c k T) : anchoredLeft T e ≠ anchoredRight T a e := by
  rcases e with ⟨e, i⟩ | v
  · intro h
    have hh := congrArg pathCoordinate h
    simp [anchoredLeft, anchoredRight] at hh
  · simp [anchoredLeft, anchoredRight]

/-- There are no repeated unoriented edges in the anchored construction. -/
theorem anchored_edge_injective (T : Finset V) (a : {v // v ∈ T} → A) :
    Function.Injective (fun e : AnchoredEdge G c k T =>
      s(anchoredLeft (A := A) T e, anchoredRight T a e)) := by
  rintro (⟨e, i⟩ | v) (⟨f, j⟩ | w) h
  · rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact congrArg Sum.inl (pathSegment_injective (A := A) (Prod.ext h₀ h₁))
    · have hc₀ := congrArg pathCoordinate h₀
      have hc₁ := congrArg pathCoordinate h₁
      simp [anchoredLeft, anchoredRight] at hc₀ hc₁
      omega
  · rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact False.elim (pathVertex_ne_anchor e i.succ (a w) h₁)
    · exact False.elim (pathVertex_ne_anchor e i.castSucc (a w) h₀)
  · rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact False.elim (pathVertex_ne_anchor f j.succ (a v) h₁.symm)
    · exact False.elim (pathVertex_ne_anchor f j.castSucc (a v) h₁.symm)
  · rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact congrArg Sum.inr (Subtype.ext (Sum.inl_injective h₀))
    · cases h₀

/-- Every consecutive pair on a replacement path is an edge. -/
theorem anchoredGraph_path_adj (T : Finset V) (a : {v // v ∈ T} → A)
    (e : OrientedEdge G c) (i : Fin (k + 1)) :
    (anchoredGraph G c k T a).Adj (pathVertex e i.castSucc) (pathVertex e i.succ) :=
  presentedGraph_adj _ _ (anchored_endpoints_ne T a) (Sum.inl (e, i))

/-- Every eligible old vertex is adjacent to its designated anchor. -/
theorem anchoredGraph_spoke_adj (T : Finset V) (a : {v // v ∈ T} → A)
    (v : {v // v ∈ T}) :
    (anchoredGraph G c k T a).Adj (oldVertex v) (anchorVertex (a v)) :=
  presentedGraph_adj _ _ (anchored_endpoints_ne T a) (Sum.inr v)

/-- The exact ordinary edge count, valid for arbitrary old bipartite graphs including cycles. -/
theorem anchoredGraph_edgeCount [Fintype V] [Fintype A] (T : Finset V)
    (a : {v // v ∈ T} → A) :
    (anchoredGraph G c k T a).edgeSet.ncard =
      (k + 1) * G.edgeSet.ncard + T.card := by
  rw [anchoredGraph, presentedGraph_edgeCount _ _ (anchored_endpoints_ne T a)
    (anchored_edge_injective T a)]
  simp [AnchoredEdge, card_orientedEdge, Nat.mul_comm]

/-- Proper output colouring: parity along each path, with each anchor opposite its old class. -/
def anchoredColor (d : A → Fin 2) : AnchoredVertex G c k A → Fin 2
  | Sum.inl v => ⟨((k + 1) * (c v).val) % 2, Nat.mod_lt _ (by decide)⟩
  | Sum.inr (Sum.inl (_, j)) => ⟨(j.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  | Sum.inr (Sum.inr a) => ⟨((k + 1) * (d a).val + 1) % 2, Nat.mod_lt _ (by decide)⟩

@[simp] theorem anchoredColor_pathVertex (d : A → Fin 2) (e : OrientedEdge G c)
    (i : Fin (k + 2)) :
    (anchoredColor d (pathVertex e i)).val = i.val % 2 := by
  unfold pathVertex
  split_ifs with h₀ h₁
  · simp [anchoredColor, e.2.2.1, h₀]
  · simp [anchoredColor, e.2.2.2, h₁]
  · simp only [anchoredColor]
    congr 1
    omega

/-- The anchored subdivision is properly two-colourable. -/
def anchoredColoring (T : Finset V) (a : {v // v ∈ T} → A) (d : A → Fin 2)
    (hd : ∀ v, d (a v) = c v) : (anchoredGraph G c k T a).Coloring (Fin 2) := by
  apply SimpleGraph.Coloring.mk (anchoredColor d)
  intro u v h
  obtain ⟨e, he⟩ := (presentedGraph_adj_iff _ _ (anchored_endpoints_ne T a) u v).mp h
  suffices hall : ∀ e : AnchoredEdge G c k T,
      anchoredColor d (anchoredLeft T e) ≠ anchoredColor d (anchoredRight T a e) by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hall e
    · exact (hall e).symm
  rintro (⟨e, i⟩ | v) heq
  · have hh := congrArg Fin.val heq
    simp only [anchoredLeft, anchoredRight, anchoredColor_pathVertex,
      Fin.val_castSucc, Fin.val_succ] at hh
    omega
  · have hh := congrArg Fin.val heq
    simp only [anchoredLeft, anchoredRight, anchoredColor, hd] at hh
    omega

/-- Bipartiteness of the ordinary anchored subdivision. -/
theorem anchoredGraph_isBipartite (T : Finset V) (a : {v // v ∈ T} → A)
    (d : A → Fin 2) (hd : ∀ v, d (a v) = c v) :
    (anchoredGraph G c k T a).IsBipartite := ⟨anchoredColoring T a d hd⟩

/-- Every vertex on a replacement path is reachable from its initial old endpoint. -/
theorem anchoredGraph_path_reachable (T : Finset V) (a : {v // v ∈ T} → A)
    (e : OrientedEdge G c) (i : Fin (k + 2)) :
    (anchoredGraph G c k T a).Reachable (oldVertex e.1.1) (pathVertex e i) := by
  induction i using Fin.induction with
  | zero => simp only [pathVertex_zero]; exact .rfl
  | succ i ih => exact ih.trans (anchoredGraph_path_adj T a e i).reachable

/-- An old edge is replaced by a reachable pair of old vertices. -/
theorem anchoredGraph_old_adj_reachable (T : Finset V) (a : {v // v ∈ T} → A)
    {v w : V} (h : G.Adj v w) :
    (anchoredGraph G c k T a).Reachable (oldVertex v) (oldVertex w) := by
  rcases edge_color_orientation (c := c) h with hc | hc
  · simpa using anchoredGraph_path_reachable T a ⟨(v, w), h, hc⟩ (Fin.last (k + 1))
  · have hh := anchoredGraph_path_reachable (k := k) T a
      (⟨(w, v), h.symm, hc.2, hc.1⟩ : OrientedEdge G c) (Fin.last (k + 1))
    simpa using hh.symm

/-- Old reachability survives replacement of every edge by a path. -/
theorem anchoredGraph_old_reachable (T : Finset V) (a : {v // v ∈ T} → A)
    {v w : V} (h : G.Reachable v w) :
    (anchoredGraph G c k T a).Reachable (oldVertex v) (oldVertex w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (anchoredGraph_old_adj_reachable T a h).trans ih

/-- Connectedness provided that every retained anchor receives a spoke. -/
theorem anchoredGraph_connected (T : Finset V) (a : {v // v ∈ T} → A)
    (hG : G.Connected) (ha : Function.Surjective a) :
    (anchoredGraph G c k T a).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨oldVertex v₀, ?_⟩
  rintro (v | (⟨e, j⟩ | b))
  · exact anchoredGraph_old_reachable T a (hG v₀ v)
  · have h := anchoredGraph_path_reachable (k := k) T a e ⟨j.val + 1, by omega⟩
    rw [pathVertex_inner] at h
    exact (anchoredGraph_old_reachable T a (hG v₀ e.1.1)).trans h
  · obtain ⟨v, rfl⟩ := ha b
    exact (anchoredGraph_old_reachable T a (hG v₀ v)).trans
      (anchoredGraph_spoke_adj T a v).reachable

end Erdos571Proof
