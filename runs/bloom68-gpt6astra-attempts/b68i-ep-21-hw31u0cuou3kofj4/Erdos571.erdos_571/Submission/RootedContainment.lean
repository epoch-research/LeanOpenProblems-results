import Submission.RootedStructure

/-! # Rooted-power containment in the ordinary two-anchor target

`relation` is the bipartition-class representation of a frame's ordinary graph.
The explicit copy below shares precisely the old roots and the retained anchors.
Distinct-copy edge labels remain distinct because the old roots are independent.
-/

namespace RootedGraph
namespace Frame
variable {V E : Type*} (F : Frame V E)

abbrev Left := {v : V // F.color v = 0}
abbrev Right := {v : V // F.color v = 1}
def relation (u : F.Left) (w : F.Right) : Prop := F.graph.Adj u.val w.val

def split (v : V) : F.Left ⊕ F.Right :=
  if h : F.color v = 0 then .inl ⟨v, h⟩ else .inr ⟨v, by
    have := (F.color v).isLt
    apply Fin.ext
    simp only [Fin.val_one]
    omega⟩

@[simp] theorem split_left (v : F.Left) : F.split v.val = .inl v := by
  simp [split, v.property]
@[simp] theorem split_right (v : F.Right) : F.split v.val = .inr v := by
  simp [split, v.property]

def splitEquiv : V ≃ F.Left ⊕ F.Right where
  toFun := F.split
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp [split]; split_ifs <;> rfl
  right_inv v := by rcases v with v | v; exact F.split_left v; exact F.split_right v

def relationEdge (e : E) : AnchoredGraph.Edge F.relation :=
  ⟨(⟨F.net.src e, F.src_color e⟩, ⟨F.net.dst e, F.dst_color e⟩), F.net.edge_adj e⟩

theorem relationEdge_injective : Function.Injective F.relationEdge := by
  intro e f h
  have h₀ := congrArg (fun q : AnchoredGraph.Edge F.relation => q.val.1.val) h
  have h₁ := congrArg (fun q : AnchoredGraph.Edge F.relation => q.val.2.val) h
  exact F.net.unique e f (Or.inl ⟨h₀, h₁⟩)

theorem relationEdge_surjective : Function.Surjective F.relationEdge := by
  rintro ⟨⟨u, w⟩, e, h | h⟩
  · refine ⟨e, ?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext h.1.symm) (Subtype.ext h.2.symm)
  · have hc := u.property
    rw [h.1, F.dst_color] at hc
    contradiction

noncomputable def relationEdgeEquiv : E ≃ AnchoredGraph.Edge F.relation :=
  Equiv.ofBijective _ ⟨F.relationEdge_injective, F.relationEdge_surjective⟩

def branch (k : ℕ) (v : V) : AnchoredGraph.Vertex F.relation k := .inl (F.split v)
@[simp] theorem branch_src (k : ℕ) (e : E) :
    F.branch k (F.net.src e) = AnchoredGraph.left F.relation k (F.relationEdge e).val.1 := by
  simp [branch, split, F.src_color, relationEdge, AnchoredGraph.left]
@[simp] theorem branch_dst (k : ℕ) (e : E) :
    F.branch k (F.net.dst e) = AnchoredGraph.right F.relation k (F.relationEdge e).val.2 := by
  simp [branch, split, F.dst_color, relationEdge, AnchoredGraph.right]

theorem branch_anchor_adj (k : ℕ) (v : V) :
    (AnchoredGraph.Tk F.relation k).Adj (AnchoredGraph.anchor F.relation k (F.color v))
      (F.branch k v) := by
  unfold branch split
  split_ifs with h
  · rw [h]
    exact AnchoredGraph.anchor_left_adj _ _ _
  · have hc : F.color v = 1 := by
      have := (F.color v).isLt
      apply Fin.ext
      simp only [Fin.val_one]
      omega
    rw [hc]
    exact AnchoredGraph.anchor_right_adj _ _ _

/-- Canonical role ordering after identifying roots in the subdivided graph. -/
abbrev Commuted (k t : ℕ) := F.PowerVertex t ⊕ (((Fin t × E) × Fin (k - 1)) ⊕ F.Anchor)

def commute (k t : ℕ) : (F.Ak k).PowerVertex t ≃ F.Commuted k t where
  toFun v := match v with
    | .inl ⟨.inl v, h⟩ => .inl (.inl ⟨v, h⟩)
    | .inl ⟨.inr (.inl _), h⟩ => False.elim h
    | .inl ⟨.inr (.inr c), _⟩ => .inr (.inr c)
    | .inr (i, ⟨.inl v, h⟩) => .inl (.inr (i, ⟨v, h⟩))
    | .inr (i, ⟨.inr (.inl (e, j)), _⟩) => .inr (.inl ((i, e), j))
    | .inr (_, ⟨.inr (.inr _), h⟩) => False.elim (h trivial)
  invFun v := match v with
    | .inl (.inl r) => .inl ⟨F.old k r.val, r.property⟩
    | .inl (.inr (i, v)) => .inr (i, ⟨F.old k v.val, v.property⟩)
    | .inr (.inl ((i, e), j)) => .inr (i, ⟨F.inside k e j, not_false⟩)
    | .inr (.inr c) => .inl ⟨F.anchor k c, trivial⟩
  left_inv := by
    rintro (⟨v | (p | c), h⟩ | ⟨i, ⟨v | (⟨e, j⟩ | c), h⟩⟩)
    · rfl
    · exact h.elim
    · rfl
    · rfl
    · rfl
    · exact (h trivial).elim
  right_inv := by rintro ((r | ⟨i, v⟩) | (⟨⟨i, e⟩, j⟩ | c)) <;> rfl

noncomputable def targetMap (hR : F.Independent) (k t : ℕ) :
    F.Commuted k t → AnchoredGraph.Vertex (F.power hR t).relation k :=
  Sum.map (F.power hR t).split
    (Sum.map (Prod.map (F.power hR t).relationEdge id) Subtype.val)

theorem targetMap_injective (hR : F.Independent) (k t : ℕ) :
    Function.Injective (F.targetMap hR k t) := by
  apply Sum.map_injective.mpr
  refine ⟨(F.power hR t).splitEquiv.injective, ?_⟩
  apply Sum.map_injective.mpr
  refine ⟨?_, Subtype.val_injective⟩
  intro p q h
  exact Prod.ext ((F.power hR t).relationEdge_injective (congrArg Prod.fst h))
    (congrArg (fun z : AnchoredGraph.Edge (F.power hR t).relation × Fin (k - 1) => z.2) h)

noncomputable def powerTargetMap (hR : F.Independent) (k t : ℕ) :
    (F.Ak k).PowerVertex t → AnchoredGraph.Vertex (F.power hR t).relation k :=
  F.targetMap hR k t ∘ F.commute k t

noncomputable def mapAt (hR : F.Independent) (k : ℕ) {t : ℕ} (i : Fin t) :
    F.AVertex k → AnchoredGraph.Vertex (F.power hR t).relation k :=
  Sum.elim (fun v => (F.power hR t).branch k (F.lift i v))
    (Sum.elim (fun p => AnchoredGraph.inside _ k ((F.power hR t).relationEdge (i, p.1)) p.2)
      (fun c => AnchoredGraph.anchor _ k c.val))

theorem powerTargetMap_lift (hR : F.Independent) (k : ℕ) {t : ℕ} (i : Fin t) (v : F.AVertex k) :
    F.powerTargetMap hR k t ((F.Ak k).lift i v) = F.mapAt hR k i v := by
  classical
  rcases v with v | (⟨e, j⟩ | c)
  · by_cases h : F.root v
    · simp [powerTargetMap, lift, Ak, ofColor, aRoot, h, commute, targetMap, mapAt, branch]
      rfl
    · simp [powerTargetMap, lift, Ak, ofColor, aRoot, h, commute, targetMap, mapAt, branch]
      rfl
  · simp [powerTargetMap, lift, Ak, ofColor, aRoot, commute, targetMap, mapAt, AnchoredGraph.inside]
    rfl
  · simp [powerTargetMap, lift, Ak, ofColor, aRoot, commute, targetMap, mapAt, AnchoredGraph.anchor]
    rfl

theorem mapAt_path (hR : F.Independent) (k : ℕ) {t : ℕ} (i : Fin t) (e : E)
    (j : Fin (k + 1)) :
    F.mapAt hR k i (F.path k e j) =
      AnchoredGraph.pathVertex (F.power hR t).relation k ((F.power hR t).relationEdge (i, e)) j := by
  unfold path AnchoredGraph.pathVertex
  split_ifs with h₀ h₁
  · change (F.power hR t).branch k ((F.power hR t).net.src (i, e)) = _
    exact (F.power hR t).branch_src k (i, e)
  · change (F.power hR t).branch k ((F.power hR t).net.dst (i, e)) = _
    exact (F.power hR t).branch_dst k (i, e)
  · rfl

theorem mapAt_adj (hR : F.Independent) (k : ℕ) {t : ℕ} (i : Fin t)
    {x y : F.AVertex k} (h : (F.Ak k).graph.Adj x y) :
    (AnchoredGraph.Tk (F.power hR t).relation k).Adj
      (F.mapAt hR k i x) (F.mapAt hR k i y) := by
  rw [Ak_graph] at h
  have hedge (p : F.AEdge k) :
      (AnchoredGraph.Tk (F.power hR t).relation k).Adj
        (F.mapAt hR k i ((F.rawNet k).src p)) (F.mapAt hR k i ((F.rawNet k).dst p)) := by
    rcases p with ⟨e, j⟩ | v
    · change (AnchoredGraph.Tk _ _).Adj (F.mapAt hR k i (F.path k e j.castSucc))
        (F.mapAt hR k i (F.path k e j.succ))
      rw [mapAt_path, mapAt_path]
      exact AnchoredGraph.path_adj _ _ _ _
    · have h := (F.power hR t).branch_anchor_adj k (F.lift i v.val)
      simpa [power, powerNet, project_lift, mapAt, rawNet, rawSrc, rawDst,
        anchor, old, anchorOf, project] using h
  rcases h with ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hedge p
  · exact (hedge p).symm

/-- Genuine ordinary containment. Extra anchor edges to old roots in `Tk` are
allowed, because this is a copy, not an induced copy. -/
noncomputable def powerCopy (hR : F.Independent) (k t : ℕ) :
    SimpleGraph.Copy ((F.Ak k).power (F.Ak_independent hR k) t).graph
      (AnchoredGraph.Tk (F.power hR t).relation k) where
  toHom := {
    toFun := F.powerTargetMap hR k t
    map_rel' := by
      rintro x y ⟨⟨i, e⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · change (AnchoredGraph.Tk _ _).Adj
          (F.powerTargetMap hR k t ((F.Ak k).lift i ((F.Ak k).net.src e)))
          (F.powerTargetMap hR k t ((F.Ak k).lift i ((F.Ak k).net.dst e)))
        rw [powerTargetMap_lift, powerTargetMap_lift]
        exact F.mapAt_adj hR k i ((F.Ak k).net.edge_adj e)
      · change (AnchoredGraph.Tk _ _).Adj
          (F.powerTargetMap hR k t ((F.Ak k).lift i ((F.Ak k).net.dst e)))
          (F.powerTargetMap hR k t ((F.Ak k).lift i ((F.Ak k).net.src e)))
        rw [powerTargetMap_lift, powerTargetMap_lift]
        exact (F.mapAt_adj hR k i ((F.Ak k).net.edge_adj e)).symm
  }
  injective' := (F.targetMap_injective hR k t).comp (F.commute k t).injective

theorem power_contained (hR : F.Independent) (k t : ℕ) :
    SimpleGraph.IsContained ((F.Ak k).power (F.Ak_independent hR k) t).graph
      (AnchoredGraph.Tk (F.power hR t).relation k) := ⟨F.powerCopy hR k t⟩

end Frame
end RootedGraph
