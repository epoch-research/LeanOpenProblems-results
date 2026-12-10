import FormalConjecturesUtil

/-! # Endpoint rotations of a path

Lists are written starting at the movable endpoint, ending at the fixed one.
A rotation at a pivot `v` reverses the (nonempty) prefix preceding `v`.
-/

namespace Erdos184Prep.Posa
open SimpleGraph

variable {V : Type*}

inductive Reach (G : SimpleGraph V) (P : List V) : List V → Prop
  | base : Reach G P P
  | rot {s : List V} {v : V} {t : List V} (h : Reach G P (s ++ v :: t))
      (hn : s ≠ []) (ha : G.Adj (s.head hn) v) : Reach G P (s.reverse ++ v :: t)

variable {G : SimpleGraph V} {P Q : List V}

lemma Reach.perm (h : Reach G P Q) : Q.Perm P := by
  induction h with
  | base => rfl
  | @rot s v t _ _ _ ih => exact ((List.reverse_perm s).append_right _).trans ih

lemma isChain_rot {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {s t : List V} {v : V} (h : (s ++ v :: t).IsChain R) (hn : s ≠ [])
    (ha : R (s.head hn) v) : (s.reverse ++ v :: t).IsChain R := by
  refine (List.isChain_reverse.mpr (h.left_of_append.imp (fun _ _ h => sym h))).append
    h.right_of_append ?_
  simpa [List.head?_eq_some_head hn] using ha

lemma Reach.chain (h : Reach G P Q) (hc : P.IsChain G.Adj) : Q.IsChain G.Adj := by
  induction h with
  | base => exact hc
  | rot _ hn ha ih => exact isChain_rot (fun h => h.symm) ih hn ha

noncomputable def ends [Fintype V] (G : SimpleGraph V) (P : List V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ l : List V, Reach G P (x :: l))

lemma mem_ends [Fintype V] {x : V} : x ∈ ends G P ↔ ∃ l, Reach G P (x :: l) := by
  classical
  simp [ends]

lemma Reach.head_mem [Fintype V] (h : Reach G P Q) (hn : Q ≠ []) : Q.head hn ∈ ends G P := by
  cases Q with
  | nil => contradiction
  | cons a t => exact mem_ends.mpr ⟨t,h⟩

lemma Reach.head_mem_of_append [Fintype V] {s t : List V} (h : Reach G P (s ++ t))
    (hn : s ≠ []) : s.head hn ∈ ends G P := by
  cases s with
  | nil => contradiction
  | cons a l => exact mem_ends.mpr ⟨l ++ t, h⟩

lemma Reach.rot_end_mem [Fintype V] {s t : List V} {v : V} (h : Reach G P (s ++ v :: t))
    (hn : s ≠ []) (ha : G.Adj (s.head hn) v) : s.getLast hn ∈ ends G P := by
  rw [List.getLast_eq_head_reverse hn]
  exact (h.rot hn ha).head_mem_of_append (by simpa)

end Erdos184Prep.Posa
