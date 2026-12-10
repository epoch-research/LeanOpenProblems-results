import Submission.Graph.ConstructionsSubdivision

/-! Explicit private replacement paths. The path has `m + 2` vertices and
`m + 1` edges, and its internal positions are the tagged vertices `(e,i)`. -/
namespace Erdos571Proof
namespace Subdivision

open Function SimpleGraph
attribute [local instance] Classical.propDecidable
variable {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (m : ℕ)

 def pathVertex (e : Edge G c) : Fin (m + 2) → Vertex G c m :=
  Fin.lastCases (.inl e.1.2) (fun i => leftPoint G c m (e, i))

@[simp] theorem pathVertex_castSucc (e : Edge G c) (i : Fin (m + 1)) :
    pathVertex G c m e i.castSucc = leftPoint G c m (e, i) := by simp [pathVertex]

@[simp] theorem pathVertex_last (e : Edge G c) :
    pathVertex G c m e (Fin.last (m + 1)) = .inl e.1.2 := by simp [pathVertex]

@[simp] theorem pathVertex_zero (e : Edge G c) :
    pathVertex G c m e 0 = .inl e.1.1 := by
  change pathVertex G c m e (0 : Fin (m + 1)).castSucc = _
  rw [pathVertex_castSucc, leftPoint_zero]

@[simp] theorem pathVertex_succ (e : Edge G c) (i : Fin (m + 1)) :
    pathVertex G c m e i.succ = rightPoint G c m (e, i) := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => rw [Fin.succ_castSucc, pathVertex_castSucc, leftPoint_succ, rightPoint_castSucc]

@[simp] theorem pathVertex_internal (e : Edge G c) (i : Fin m) :
    pathVertex G c m e i.succ.castSucc = .inr (e, i) := by simp

@[simp] theorem level_pathVertex (e : Edge G c) (i : Fin (m + 2)) :
    level G c m (pathVertex G c m e i) = i.val := by
  induction i using Fin.lastCases with
  | last => simp [level, e.2.2.2]
  | cast i => simp

 theorem pathVertex_injective (e : Edge G c) : Injective (pathVertex G c m e) := by
  intro i j h
  apply Fin.ext
  simpa only [level_pathVertex] using congrArg (level G c m) h

 theorem pathVertex_adj (e : Edge G c) (i : Fin (m + 1)) :
    (graph G c m).Adj (pathVertex G c m e i.castSucc) (pathVertex G c m e i.succ) := by
  simpa only [pathVertex_castSucc, pathVertex_succ] using segment_adj G c m (e, i)

/-- Each named edge has an injective copy of the path on `m+2` vertices. -/
def pathCopy (e : Edge G c) : (SimpleGraph.pathGraph (m + 2)).Copy (graph G c m) where
  toHom :=
    { toFun := pathVertex G c m e
      map_rel' := by
        have hf : ∀ x y : Fin (m + 2), x.val + 1 = y.val →
            (graph G c m).Adj (pathVertex G c m e x) (pathVertex G c m e y) := by
          intro x y hxy
          let i : Fin (m + 1) := ⟨x.val, by have := y.isLt; omega⟩
          have hx : i.castSucc = x := Fin.ext rfl
          have hy : i.succ = y := Fin.ext hxy
          simpa only [hx, hy] using pathVertex_adj G c m e i
        intro x y h
        rcases SimpleGraph.pathGraph_adj.mp h with h | h
        · exact hf x y h
        · exact (hf y x h).symm }
  injective' := pathVertex_injective G c m e

/-- Different edge labels have disjoint private interiors. -/
theorem internal_private {e f : Edge G c} (hef : e ≠ f) (i j : Fin m) :
    pathVertex G c m e i.succ.castSucc ≠ pathVertex G c m f j.succ.castSucc := by
  intro h
  rw [pathVertex_internal, pathVertex_internal] at h
  exact hef (congrArg Prod.fst (Sum.inr.inj h))

/-- A private interior vertex is never an old vertex. -/
theorem internal_ne_old (e : Edge G c) (i : Fin m) (v : V) :
    pathVertex G c m e i.succ.castSucc ≠ .inl v := by simp

end Subdivision
end Erdos571Proof
