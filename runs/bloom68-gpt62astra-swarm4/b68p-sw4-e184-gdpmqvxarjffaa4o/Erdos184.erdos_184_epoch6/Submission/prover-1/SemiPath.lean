import Submission.SemiSchema

/-! Routes with explicitly controlled interior, length, and edges. -/

namespace Erdos184.Semi
open Finset SimpleGraph
open scoped Classical

/-- An ambient walk of bounded length whose vertices, other than the two ports, belong to `S`,
and every edge of which has an end in `S`. This predicate has good concatenation behavior. -/
def Via {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : V) (l : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.length ≤ l ∧ (∀ x ∈ p.support, x = u ∨ x = v ∨ x ∈ S) ∧
    ∀ e ∈ p.edges, ∃ x ∈ S, x ∈ e

lemma Via.mono_length {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V} {l m : ℕ}
    (H : Via G S u v l) (hle : l ≤ m) : Via G S u v m := by
  obtain ⟨p,hp,hv,he⟩ := H
  exact ⟨p,hp.trans hle,hv,he⟩

lemma Via.append {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v w : V} {l m : ℕ}
    (A : Via G S u v l) (B : Via G S v w m) (hv : v ∈ S) : Via G S u w (l+m) := by
  obtain ⟨p,hp,hv',he⟩ := A
  obtain ⟨q,hq,hv'',hf⟩ := B
  refine ⟨p.append q,by simpa using Nat.add_le_add hp hq,?_,?_⟩
  · intro x hx
    rcases (Walk.mem_support_append_iff _ _).1 hx with hl | hr
    · rcases hv' x hl with rfl | rfl | hs <;> simp [*]
    · rcases hv'' x hr with rfl | rfl | hs <;> simp [*]
  · intro e hx
    rw [Walk.edges_append, List.mem_append] at hx
    exact hx.elim (he _) (hf _)

lemma Via.one {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V} (h : G.Adj u v)
    (hu : u ∈ S) : Via G S u v 1 := by
  refine ⟨h.toWalk,by simp,?_,?_⟩
  · simp [Adj.toWalk]
  · intro e he
    have hh : e = s(u,v) := by simpa using he
    subst e
    exact ⟨u,hu,by simp⟩

/-- With two distinct ports outside S, any such walk can be loop-erased to length at least two. -/
lemma Via.finish {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {u v : V} {l : ℕ}
    (H : Via G S u v l) (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ 2 ≤ p.length ∧ p.length ≤ l ∧
      ∀ x ∈ p.support, x = u ∨ x = v ∨ x ∈ S := by
  classical
  obtain ⟨q,hq,hs,he⟩ := H
  have notE : s(u,v) ∉ q.bypass.edges := by
    intro h
    obtain ⟨x,hx,hxe⟩ := he _ (q.edges_bypass_subset_edges h)
    rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> contradiction
  have lb (p : G.Walk u v) (h : s(u,v) ∉ p.edges) : 2 ≤ p.length := by
    cases p with
    | nil => contradiction
    | cons h1 p =>
      cases p with
      | nil => simp at h
      | cons h2 p => simp
  exact ⟨q.bypass,q.bypass_isPath,lb _ notE,q.length_bypass_le_length.trans hq,
    fun x hx => hs _ (q.support_bypass_subset_support hx)⟩

end Erdos184.Semi
