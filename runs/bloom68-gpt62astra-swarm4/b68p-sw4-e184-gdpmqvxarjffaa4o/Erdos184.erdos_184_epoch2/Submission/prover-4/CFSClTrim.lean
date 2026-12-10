import Submission.CFSClPaths

/-! # Trimming a guest line against saturated terminals

Peeling a saturated first or last vertex only loses an edge incident with it.
This also handles a path whose entire edge set must be discarded.
-/

namespace EG.CFS.ClosureProof

variable {V : Type*} [DecidableEq V]

/-- Edges in `U` either belong to the kept set `D` or hit a vertex in `H`. -/
def Accounts (U D : Finset (Sym2 V)) (H : Finset V) : Prop :=
  ∀ e ∈ U, e ∈ D ∨ ∃ z ∈ H, z ∈ e

/-- Either discard the path, or retain a single nonempty line. -/
def Trimmed (l : List V) (H : Finset V) : Prop :=
  cover (pathEdges l) H ∨ ∃ (x y : V) (i : List V), x ∉ H ∧ y ∉ H ∧
    (line x y i).Nodup ∧ pathEdges (line x y i) ⊆ pathEdges l ∧
    Accounts (pathEdges l) (pathEdges (line x y i)) H

private theorem lift_trimmed {l l' : List V} {H : Finset V} (hs : pathEdges l' ⊆ pathEdges l)
    (ha : Accounts (pathEdges l) (pathEdges l') H) (ht : Trimmed l' H) : Trimmed l H := by
  rcases ht with hc | ⟨x,y,i,hx,hy,hn,hs',ha'⟩
  · exact Or.inl (fun e he ↦ (ha e he).elim (hc e) id)
  · exact Or.inr ⟨x,y,i,hx,hy,hn,hs'.trans hs, fun e he ↦ (ha e he).elim (ha' e) Or.inr⟩

private theorem peel_front {a : V} {H : Finset V} (ha : a ∈ H) (t : List V) :
    pathEdges t ⊆ pathEdges (a :: t) ∧ Accounts (pathEdges (a :: t)) (pathEdges t) H := by
  cases t with
  | nil => simp [pathEdges, Accounts]
  | cons b t =>
    refine ⟨Finset.subset_insert _ _, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Or.inr ⟨a, ha, Sym2.mem_mk_left _ _⟩
    · exact Or.inl he

private theorem peel_back {b : V} {H : Finset V} (hb : b ∈ H) (p : List V) :
    pathEdges p ⊆ pathEdges (p ++ [b]) ∧ Accounts (pathEdges (p ++ [b])) (pathEdges p) H := by
  rcases p.eq_nil_or_concat' with rfl | ⟨q,z,rfl⟩
  · simp [pathEdges, Accounts]
  rw [List.append_assoc, List.singleton_append, pathEdges_join q z [b]]
  refine ⟨Finset.subset_union_left, ?_⟩
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · exact Or.inl he
  · have : e = s(z,b) := by simpa [pathEdges] using he
    exact Or.inr ⟨b, hb, this ▸ Sym2.mem_mk_right _ _⟩

/-- Move either heavy endpoint inward until both endpoints can be served, or no edge remains. -/
theorem trim_path (H : Finset V) (l : List V) (hn : l.Nodup) : Trimmed l H := by
  cases l with
  | nil => exact Or.inl (by simp [cover, pathEdges])
  | cons a t =>
    rcases t.eq_nil_or_concat' with rfl | ⟨j,b,rfl⟩
    · exact Or.inl (by simp [cover, pathEdges])
    by_cases ha : a ∈ H
    · obtain ⟨hs, hc⟩ := peel_front ha (j ++ [b])
      exact lift_trimmed hs hc (trim_path H _ hn.of_cons)
    by_cases hb : b ∈ H
    · obtain ⟨hs, hc⟩ := peel_back hb (a :: j)
      exact lift_trimmed hs hc (trim_path H _ (show ((a::j) ++ [b]).Nodup from hn).of_append_left)
    · exact Or.inr ⟨a,b,j,ha,hb,hn,Finset.Subset.refl _, fun _ he ↦ Or.inl he⟩
termination_by l.length
decreasing_by all_goals subst_vars; simp

end EG.CFS.ClosureProof
