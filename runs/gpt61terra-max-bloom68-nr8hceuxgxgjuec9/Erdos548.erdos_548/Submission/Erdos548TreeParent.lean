import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Every tree has an explicit rooted parent map. This file supplies the
orientation used by the local-homomorphism collision bound. -/
open SimpleGraph SimpleGraph.Walk
open scoped Classical
namespace Erdos548TreeParent
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false

variable {V : Type} (T : SimpleGraph V) (hT : T.IsTree) (root : V)

/-- The chosen shortest path from the root to a target vertex. -/
noncomputable def rootPath (x : V) : T.Walk root x :=
  Classical.choose (hT.connected.exists_path_of_dist root x)

theorem rootPath_isPath (x : V) : (rootPath T hT root x).IsPath :=
  (Classical.choose_spec (hT.connected.exists_path_of_dist root x)).1

theorem rootPath_length (x : V) : (rootPath T hT root x).length = T.dist root x :=
  (Classical.choose_spec (hT.connected.exists_path_of_dist root x)).2

/-- The parent is the penultimate vertex on the chosen root path. -/
noncomputable def parent (x : V) : V := (rootPath T hT root x).penultimate

@[simp] theorem parent_root : parent T hT root root = root := by
  have hh := (hT.isAcyclic.subsingleton_path root root).elim
    ⟨rootPath T hT root root,rootPath_isPath T hT root root⟩ ⟨Walk.nil,Walk.IsPath.nil⟩
  have hp : rootPath T hT root root = Walk.nil := congrArg Subtype.val hh
  simp [parent,hp]

theorem parent_adj (x : V) (hx : x ≠ root) : T.Adj (parent T hT root x) x := by
  have hn : ¬(rootPath T hT root x).Nil := by
    intro h
    exact hx h.eq.symm
  exact (rootPath T hT root x).adj_penultimate hn

theorem parent_dist_lt (x : V) (hx : x ≠ root) :
    T.dist root (parent T hT root x) < T.dist root x := by
  let p := rootPath T hT root x
  have hn : ¬p.Nil := by
    intro h
    exact hx h.eq.symm
  have hlen : p.length = T.dist root x := rootPath_length T hT root x
  have hp : 0 < p.length := Walk.not_nil_iff_lt_length.mp hn
  have hd := SimpleGraph.dist_le p.dropLast
  rw [Walk.length_dropLast] at hd
  change T.dist root p.penultimate < T.dist root x
  omega

theorem parent_reaches (x : V) : ∃ n : ℕ, ((parent T hT root)^[n]) x = root := by
  have h : ∀ n : ℕ, ∀ x : V, T.dist root x = n →
      ∃ j : ℕ, ((parent T hT root)^[j]) x = root := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      by_cases hxr : x = root
      · exact ⟨0,by simpa using hxr⟩
      · have hd := parent_dist_lt T hT root x hxr
        obtain ⟨j,hj⟩ := ih (T.dist root (parent T hT root x)) (by omega)
          (parent T hT root x) rfl
        refine ⟨j+1,?_⟩
        simpa only [Function.iterate_succ_apply] using hj
  exact h (T.dist root x) x rfl

/-- Each tree edge joins a child to its parent. -/
theorem edge_parent (x y : V) (hxy : T.Adj x y) :
    (x ≠ root ∧ parent T hT root x = y) ∨
      (y ≠ root ∧ parent T hT root y = x) := by
  classical
  let px := rootPath T hT root x
  let py := rootPath T hT root y
  have hpx : px.IsPath := rootPath_isPath T hT root x
  have hpy : py.IsPath := rootPath_isPath T hT root y
  by_cases hm : x ∈ py.support
  · have heq : x = parent T hT root y :=
      hT.isAcyclic.eq_penultimate_of_adj_end hpy hxy.symm hm
    have hy : y ≠ root := by
      intro hy
      subst y
      rw [parent_root] at heq
      exact hxy.ne heq
    exact Or.inr ⟨hy,heq.symm⟩
  · have hm' : y ∈ px.support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpx hpy hxy hm
    have heq : y = parent T hT root x :=
      hT.isAcyclic.eq_penultimate_of_adj_end hpx hxy hm'
    have hx : x ≠ root := by
      intro hx
      subst x
      rw [parent_root] at heq
      exact hxy.ne heq.symm
    exact Or.inl ⟨hx,heq.symm⟩

#print axioms parent_root
#print axioms parent_adj
#print axioms parent_dist_lt
#print axioms parent_reaches
#print axioms edge_parent
end Erdos548TreeParent
