import Submission.Cost

/-!
## Lifting cycles from an auxiliary graph

If the edges of a cycle are replaced by paths with disjoint sets of new
internal vertices, we still have a cycle. We keep track of the number of
edges by counting vertices.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {a b : V} {A : Finset V} {P : ES V}
  {B : Sym2 V → Finset V} {D : Sym2 V → ES V}

lemma disj_tail {α β : Type*} [DecidableEq α] [DecidableEq β]
    {I : Finset α} {f : α → Finset β} {i : α} (hi : i ∉ I)
    (d : Set.PairwiseDisjoint (↑(insert i I) : Set α) f) : Disjoint (f i) (I.biUnion f) := by
  rw [disjoint_biUnion_right]
  exact fun j hj => d (mem_insert_self ..) (mem_insert_of_mem hj) (fun e => hi (e ▸ hj))

lemma Line.inflate (p : Line a b A P)
    (d : ∀ e ∈ P, Disjoint A (B e)) (pd : Set.PairwiseDisjoint (P : Set (Sym2 V)) B)
    (l : ∀ x y, s(x,y) ∈ P → Line x y (insert x (insert y (B s(x,y)))) (D s(x,y))) :
    Line a b (A ∪ P.biUnion B) (P.biUnion D) := by
  induction p with
  | nil => simpa using Line.nil _
  | @cons a x b A P h p ih =>
    have step := l a x (mem_insert_self ..)
    have t : P ⊆ insert s(a,x) P := subset_insert ..
    have rest := ih (fun e he => (d e (t he)).mono_left (subset_insert ..))
      (pd.subset (coe_subset.mpr t)) (fun _ _ he => l _ _ (t he))
    have sep := disj_tail (p.on.notMem h) pd
    have aB : a ∉ P.biUnion B := by
      intro e
      obtain ⟨i,hi,ai⟩ := mem_biUnion.mp e
      exact disjoint_left.mp (d i (t hi)) (mem_insert_self ..) ai
    have s : Disjoint (B s(a,x)) (A ∪ P.biUnion B) :=
      disjoint_union_right.mpr ⟨(d _ (mem_insert_self s(a,x) _)).symm.mono_right
        (subset_insert ..),sep⟩
    have hs : ∀ z ∈ insert a (insert x (B s(a,x))), z ∈ A ∪ P.biUnion B → z = x := by
      intro z hz he
      rcases mem_insert.mp hz with rfl|hz
      · exact ((mem_union.mp he).elim h aB).elim
      exact (mem_insert.mp hz).resolve_right (fun e => disjoint_left.mp s e he)
    have eq : insert a A ∪ P.biUnion B ∪ B s(a,x) =
        insert a (insert x (B s(a,x))) ∪ (A ∪ P.biUnion B) := by
      ext z
      have := p.first
      simp only [mem_union,mem_insert]; grind
    rw [biUnion_insert,biUnion_insert,union_comm (B _), ← union_assoc,eq]
    exact step.concat rest hs

lemma Circuit.inflate (c : Circuit A P)
    (d : ∀ e ∈ P, Disjoint A (B e)) (pd : Set.PairwiseDisjoint (P : Set (Sym2 V)) B)
    (l : ∀ x y, s(x,y) ∈ P → Line x y (insert x (insert y (B s(x,y)))) (D s(x,y))) :
    Circuit (A ∪ P.biUnion B) (P.biUnion D) := by
  cases c with
  | @close a b P p h =>
    have t : P ⊆ insert s(a,b) P := subset_insert ..
    have rest := p.inflate (fun e he => d e (t he)) (pd.subset (coe_subset.mpr t))
      (fun _ _ he => l _ _ (t he))
    have step := l a b (mem_insert_self ..)
    have sep := disj_tail (p.outside h) pd
    have s : Disjoint (B s(a,b)) (A ∪ P.biUnion B) :=
      disjoint_union_right.mpr ⟨(d _ (mem_insert_self s(a,b) _)).symm,sep⟩
    have eq : A ∪ (B s(a,b) ∪ P.biUnion B) =
        insert a (insert b (B s(a,b))) ∪ (A ∪ P.biUnion B) := by
      ext z
      have := p.first
      have := p.last
      simp only [mem_union,mem_insert]; grind
    rw [biUnion_insert,biUnion_insert,eq]
    apply Circuit.of_pair step rest (h.trans (card_le_card subset_union_left))
    intro z hz he
    simp only [mem_insert] at hz
    exact hz.imp_right fun hh => hh.resolve_right (fun e => disjoint_left.mp s e he)

lemma Circuit.inflated_card (c : Circuit A P)
    (d : ∀ e ∈ P, Disjoint A (B e)) (pd : Set.PairwiseDisjoint (P : Set (Sym2 V)) B)
    (l : ∀ x y, s(x,y) ∈ P → Line x y (insert x (insert y (B s(x,y)))) (D s(x,y))) :
    (P.biUnion D).card = P.card + ∑ e ∈ P, (B e).card := by
  rw [(c.inflate d pd l).card, card_union_of_disjoint ((disjoint_biUnion_right ..).mpr d),
    c.card, card_biUnion pd]

lemma cost_biUnion {ι : Type*} {I : Finset ι} {f : ι → ES V}
    (d : Set.PairwiseDisjoint (I : Set ι) f) (hf : ∀ i ∈ I, cost (f i) ≤ 1) :
    cost (I.biUnion f) ≤ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have sub := subset_insert i I
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.add_comm]
    exact (cost_union (disj_tail hi d)).trans (Nat.add_le_add (hf _ (mem_insert_self ..))
      (ih (d.subset (coe_subset.mpr sub)) fun j hj => hf j (sub hj)))
end EG
