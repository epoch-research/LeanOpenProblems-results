import Submission.Slots
import Submission.Gluing

/-! Assemble a routed family of strong paths and paired weak paths into a cheap
subgraph covering all the incident edges of the target. -/
namespace Erdos184.Gluing
open SimpleGraph

variable {V S P : Type*} {G : SimpleGraph V}

private def root (one : S → PackedPath G) (left : P → PackedPath G) : S ⊕ P → V
  | .inl i => (one i).src
  | .inr i => (left i).src

private def cycle (one : S → PackedPath G) (left right : P → PackedPath G)
    (route : ∀ r, G.Walk (source one left right r) (target one left right r)) :
    ∀ i, G.Walk (root one left i) (root one left i)
  | .inl i => (one i).walk.append (route (.inl i))
  | .inr i => ((((left i).walk.append (route (.inr (i,true)))).append (right i).walk.reverse).append
      (route (.inr (i,false))))

set_option backward.isDefEq.respectTransparency false in
private lemma mem_cycle (one : S → PackedPath G) (left right : P → PackedPath G)
    (route : ∀ r, G.Walk (source one left right r) (target one left right r))
    (i : S ⊕ P) (e : Sym2 V) : e ∈ (cycle one left right route i).edgeSet ↔
      ∃ r, group r = i ∧ (e ∈ (base one left right r).walk.edgeSet ∨ e ∈ (route r).edgeSet) := by
  cases i <;> simp [cycle, Walk.edgeSet_append, Walk.edgeSet_reverse, Sum.exists, Prod.exists,
    Bool.exists_bool, group, base, exists_or] <;> tauto

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- `one` indexes paths to close individually; `left, right` index disjoint pairs of paths
to close jointly. `E` is a permitted set of exceptional edges inside `A`. -/
theorem finish [Fintype S] [Fintype P] [Fintype V] {A : Finset V} {E : Finset (Sym2 V)} {b : ℕ}
    (one : S → PackedPath G) (left right : P → PackedPath G)
    (route : ∀ r, G.Walk (source one left right r) (target one left right r))
    (hpA : ∀ r x, x ∈ (base one left right r).walk.support → x ∈ A)
    (hbase : Pairwise (fun i j ↦
      Disjoint (base one left right i).walk.edgeSet (base one left right j).walk.edgeSet))
    (hpair : ∀ j, Disjoint (left j).walk.support.toFinset (right j).walk.support.toFinset)
    (hcov : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → s(u,v) ∈ E ∨ ∃ r, s(u,v) ∈ (base one left right r).walk.edgeSet)
    (hrp : ∀ r, (route r).IsPath)
    (hrA : ∀ r x, x ∈ (route r).support → x ∈ A → x = source one left right r ∨ x = target one left right r)
    (hrE : ∀ r x y, s(x,y) ∈ (route r).edgeSet → x ∉ A ∨ y ∉ A)
    (hrd : Pairwise (fun i j ↦ Disjoint (route i).edgeSet (route j).edgeSet))
    (hgrp : ∀ i j, i ≠ j → group i = group j →
      Disjoint (route i).support.toFinset (route j).support.toFinset)
    (hbip : ∀ B : SimpleGraph V, B.IsBipartite → Reduction.Good B b) :
    ∃ H ≤ G, Reduction.Good H (Fintype.card S + Fintype.card P + E.card + b) ∧
      ∀ u ∈ A, ∀ v, G.Adj u v → H.Adj u v := by
  classical
  have hsep (i j) : Disjoint (base one left right i).walk.edgeSet (route j).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he hr
    induction e using Sym2.ind with | _ x y =>
      have xA := hpA i x ((base one left right i).walk.fst_mem_support_of_mem_edges he)
      have yA := hpA i y ((base one left right i).walk.snd_mem_support_of_mem_edges he)
      exact (hrE j x y hr).elim (· xA) (· yA)
  let C := cycle one left right route
  have hC (i) : (C i).IsCycle := by
    cases i with
    | inl i =>
      refine join_one (A := (A : Set V)) _ _ (one i).isPath (hrp (.inl i))
        (hpA (.inl i)) (hrA (.inl i)) ?_ (hsep (.inl i) (.inl i))
      exact ((one i).isPath.nil_iff_eq.not).mp ((one i).walk.not_nil_iff_lt_length.mpr (one i).pos)
    | inr j =>
      refine join_two (A := (A : Set V)) _ _ _ _ (left j).isPath (right j).isPath
        (hrp (.inr (j,true))) (hrp (.inr (j,false))) (hpA (.inr (j,true))) (hpA (.inr (j,false)))
        (hrA (.inr (j,true))) (hrA (.inr (j,false))) ?_ ?_
      · simpa using hpair j
      · simpa using hgrp (.inr (j,true)) (.inr (j,false)) (by simp) rfl
  have hCD : Pairwise (fun i j ↦ Disjoint (C i).edgeSet (C j).edgeSet) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro e hei hej
    obtain ⟨p,hp,hp'⟩ := (mem_cycle one left right route i e).mp hei
    obtain ⟨q,hq,hq'⟩ := (mem_cycle one left right route j e).mp hej
    have hpq : p ≠ q := fun h ↦ hij (hp.symm.trans (h ▸ hq))
    rcases hp' with h₁|h₁ <;> rcases hq' with h₂|h₂
    · exact Set.disjoint_left.mp (hbase hpq) h₁ h₂
    · exact Set.disjoint_left.mp (hsep p q) h₁ h₂
    · exact Set.disjoint_left.mp (hsep q p) h₂ h₁
    · exact Set.disjoint_left.mp (hrd hpq) h₁ h₂
  have hh : ∀ u ∈ (A : Set V), ∀ v ∈ (A : Set V), G.Adj u v → s(u,v) ∈ E ∨ ∃ i, s(u,v) ∈ (C i).edgeSet := by
    intro u hu v hv huv
    refine (hcov u hu v hv huv).imp id ?_
    rintro ⟨r,hr⟩
    exact ⟨group r, (mem_cycle one left right route _ _).mpr ⟨r,rfl,Or.inl hr⟩⟩
  simpa only [Fintype.card_sum, Finset.mem_coe] using retire_with_cycles C hC hCD hh hbip

end Erdos184.Gluing