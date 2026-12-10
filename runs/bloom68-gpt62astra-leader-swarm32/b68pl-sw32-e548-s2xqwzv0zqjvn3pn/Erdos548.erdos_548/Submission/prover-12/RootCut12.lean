import FormalConjecturesUtil

/-! # Root deletion in finite trees

Deleting the root of a tree leaves connected components with unique attachment
vertices. For each component this vertex is the root of the next subtree.
-/

namespace Erdos548.RootCut
open SimpleGraph Set Function

/-- The graph obtained by removing the designated root. -/
abbrev cut {A : Type*} (T : SimpleGraph A) (r : A) : SimpleGraph {a : A // a ≠ r} :=
  T.induce {a | a ≠ r}

abbrev Br {A : Type*} (T : SimpleGraph A) (r : A) := (cut T r).ConnectedComponent

private lemma closed_walk {A : Type*} {T : SimpleGraph A} (s : Set A)
    (h : ∀ ⦃x y⦄, x ∈ s → T.Adj x y → y ∈ s) {x y : A} (w : T.Walk x y) (hx : x ∈ s) : y ∈ s := by
  induction w with
  | nil => exact hx
  | cons e _ ih => exact ih (h hx e)

/-- Each component below a root contains exactly one neighbor of the root. -/
theorem existsUnique_gate {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r : A)
    (j : Br T r) : ∃! a : j, T.Adj r a.1.1 := by
  classical
  have ex : ∃ a : j, T.Adj r a.1.1 := by
    by_contra! hn
    let s : Set A := {v | ∃ (h : v ≠ r), (⟨v,h⟩ : {a : A // a ≠ r}) ∈ j.supp}
    have hcl : ∀ ⦃x y⦄, x ∈ s → T.Adj x y → y ∈ s := by
      rintro x y ⟨hx,hj⟩ e
      have hy : y ≠ r := by
        rintro rfl
        exact hn ⟨⟨x,hx⟩,hj⟩ e.symm
      exact ⟨hy,j.mem_supp_of_adj_mem_supp hj (show (cut T r).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e)⟩
    have hu : j.out.1 ∈ s := ⟨j.out.2,j.out_eq⟩
    obtain ⟨h,_⟩ := closed_walk s hcl (ht.connected j.out.1 r).some hu
    exact h rfl
  obtain ⟨a,ha⟩ := ex
  refine ⟨a,ha,fun b hb => ?_⟩
  let e := (SimpleGraph.Embedding.induce (G:=T) {v | v≠r})
  let w : (cut T r).Path a.1 b.1 := (j.reachable_of_mem_supp a.2 b.2).some.toPath
  let w' := w.val.map e.toHom
  have hp : w'.IsPath := Walk.IsPath.map e.injective w.isPath
  have hns : r ∉ w'.support := by
    rw [Walk.support_map]; intro h
    obtain ⟨z,_,hz⟩ := List.mem_map.mp h
    exact z.2 hz
  have hc : (Walk.cons ha w').IsPath := hp.cons hns
  have hs := ht.isAcyclic.eq_snd_of_adj_start hc hb (Walk.cons ha w').end_mem_support
  exact Subtype.ext (Subtype.ext (hs.trans (Walk.snd_cons w' ha)))

/-- Root choice for the current branch. -/
noncomputable def gate {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r : A) (j : Br T r) : j :=
  Classical.choose (existsUnique_gate ht r j).exists

@[simp] theorem gate_adj {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r : A) (j : Br T r) :
    T.Adj r (gate ht r j).1.1 := Classical.choose_spec (existsUnique_gate ht r j).exists

theorem eq_gate_of_adj {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r : A) {j : Br T r}
    (x : j) (h : T.Adj r x.1.1) : x = gate ht r j :=
  (existsUnique_gate ht r j).unique h (gate_adj ht r j)

theorem isTree_branch {A : Type*} {T : SimpleGraph A} (ht : T.IsTree) (r : A) (j : Br T r) :
    j.toSimpleGraph.IsTree :=
  ⟨j.connected_toSimpleGraph, (ht.isAcyclic.induce {v | v≠r}).induce j.supp⟩

end Erdos548.RootCut
