import Submission.ThetaFamilyInteredges

/-!
# Rooted, level-respecting path systems

These data abstract the root-to-leaf paths of a rooted tree.  Shared path
vertices have the same depth and their paths agree at all earlier depths.
The terminal set and the outer set avoid all earlier path vertices.  The
structure is stable under passing to any child branch.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamily

/-- Root-to-`A` paths of a common depth, with the prefix property of a
tree and with internal vertices disjoint from the terminal and outer sets. -/
structure LayerPaths {V : Type*} (G : SimpleGraph V) (t : ℕ)
    (A B : Finset V) where
  root : V
  path : V → Fin (t+1) → V
  root_eq : ∀ w ∈ A, path w ⟨0, by omega⟩ = root
  tip_eq : ∀ w ∈ A, path w ⟨t, by omega⟩ = w
  adj : ∀ w ∈ A, ∀ u v, (pathGraph (t+1)).Adj u v → G.Adj (path w u) (path w v)
  level_eq : ∀ w ∈ A, ∀ w' ∈ A, ∀ u v, path w u = path w' v → u = v
  prefix_eq : ∀ w ∈ A, ∀ w' ∈ A, ∀ u v, u.val ≤ v.val →
    path w v = path w' v → path w u = path w' u
  interior : ∀ w ∈ A, ∀ u, u.val < t → path w u ∉ A ∧ path w u ∉ B

/-- Distinct first-branch labels can meet only at the root. -/
theorem LayerPaths.first_branch_meet {V : Type*} {G : SimpleGraph V}
    {t : ℕ} {A B : Finset V} (D : LayerPaths G (t+1) A B)
    (w : V) (hw : w ∈ A) (w' : V) (hw' : w' ∈ A) (u v : Fin (t+1+1))
    (heq : D.path w u = D.path w' v) :
    u = v ∧ (u.val = 0 ∨ D.path w ⟨1, by omega⟩ = D.path w' ⟨1, by omega⟩) := by
  have huv := D.level_eq w hw w' hw' u v heq
  refine ⟨huv, ?_⟩
  by_cases hz : u.val = 0
  · exact Or.inl hz
  · right
    subst v
    apply D.prefix_eq w hw w' hw' ⟨1, by omega⟩ u
    · change 1 ≤ u.val
      omega
    · exact heq

/-- Restrict to any first-child class and delete the first edge. -/
noncomputable def LayerPaths.tail {V : Type*} {G : SimpleGraph V}
    {t : ℕ} {A B : Finset V} (D : LayerPaths G (t+1) A B)
    (A' B' : Finset V) (hA : A' ⊆ A) (hB : B' ⊆ B) (child : V)
    (hchild : ∀ w ∈ A', D.path w ⟨1, by omega⟩ = child) :
    LayerPaths G t A' B' where
  root := child
  path w u := D.path w ⟨u.val+1, by have := u.isLt; omega⟩
  root_eq := by
    intro w hw
    simpa using hchild w hw
  tip_eq := by
    intro w hw
    have h := D.tip_eq w (hA hw)
    simpa using h
  adj := by
    intro w hw u v huv
    apply D.adj w (hA hw)
    simp only [pathGraph_adj] at huv ⊢
    rcases huv with h | h
    · left
      change (u.val+1)+1 = v.val+1
      omega
    · right
      change (v.val+1)+1 = u.val+1
      omega
  level_eq := by
    intro w hw w' hw' u v heq
    have h := D.level_eq w (hA hw) w' (hA hw') _ _ heq
    have hv : (⟨u.val+1, by have := u.isLt; omega⟩ : Fin (t+1+1)).val =
        (⟨v.val+1, by have := v.isLt; omega⟩ : Fin (t+1+1)).val := congrArg Fin.val h
    apply Fin.ext
    change u.val+1 = v.val+1 at hv
    omega
  prefix_eq := by
    intro w hw w' hw' u v huv heq
    exact D.prefix_eq w (hA hw) w' (hA hw')
      ⟨u.val+1, by have := u.isLt; omega⟩
      ⟨v.val+1, by have := v.isLt; omega⟩
      (by change u.val+1 ≤ v.val+1; omega) heq
  interior := by
    intro w hw u hu
    have h := D.interior w (hA hw) ⟨u.val+1, by have := u.isLt; omega⟩ (by
      change u.val+1 < t+1
      omega)
    exact ⟨fun hw' => h.1 (hA hw'), fun hw' => h.2 (hB hw')⟩

/-- A depth-zero layer has at most one terminal. -/
theorem LayerPaths.card_terminal_le_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} (D : LayerPaths G 0 A B) : A.card ≤ 1 := by
  have hsub : A ⊆ {D.root} := by
    intro w hw
    have h := (D.tip_eq w hw).symm.trans (D.root_eq w hw)
    simpa using h
  exact (Finset.card_le_card hsub).trans (by simp)

end E571ThetaFamily
