import Submission.Line

/-!
## Alternating matchings on a set

For each vertex outside a small vertex cover we will arrange its neighbours
in a cycle (leaving out at most three vertices), and use either the even or
the odd edges as pairs to be joined through the vertex. These matchings and
cycle are in an auxiliary graph; no edges *between* the neighbours are needed.
-/
namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {M A B P : ES V} {x y a b : V} {N : Finset V}

/-- A matching: distinct pairs have disjoint sets of vertices. -/
def Pairs (M : ES V) : Prop := Set.PairwiseDisjoint (M : Set (Sym2 V)) Sym2.toFinset

lemma pairs_empty : Pairs (∅ : ES V) := by simp [Pairs]
lemma Pairs.insert (m : Pairs M) (xM : x ∉ vs M) (yM : y ∉ vs M) :
    Pairs (insert s(x,y) M) := by
  have d : Disjoint s(x,y).toFinset (M.biUnion Sym2.toFinset) := by
    rw [Sym2.toFinset_mk_eq,disjoint_insert_left,disjoint_singleton_left]
    exact ⟨xM,yM⟩
  rw [disjoint_biUnion_right] at d
  intro e he f hf ne
  rcases mem_insert.mp he with rfl|he <;> rcases mem_insert.mp hf with rfl|hf
  · exact (ne rfl).elim
  · exact d f hf
  · exact (d e he).symm
  · exact m he hf ne

lemma vs_insert (x y : V) (M : ES V) : vs (insert s(x,y) M) = insert x (insert y (vs M)) := by
  rw [vs,biUnion_insert,Sym2.toFinset_mk_eq,insert_union,singleton_union]; rfl

lemma Line.alternate (p : Line a b N P) :
    ∃ A B, P = A ∪ B ∧ Disjoint A B ∧ Pairs A ∧ Pairs B ∧ a ∉ vs B ∧
      ((b ∉ vs B ∧ A.card = B.card + 1) ∨ (b ∉ vs A ∧ A.card = B.card)) := by
  induction p with
  | nil =>
    refine ⟨∅,∅,by simp,by simp,pairs_empty,pairs_empty,?_,Or.inr ⟨?_,rfl⟩⟩ <;> simp [vs]
  | @cons a x b N P h p ih =>
    obtain ⟨A,B,rfl,d,ma,mb,xB,tail⟩ := ih
    have aA : a ∉ vs A := fun e => h ((p.on.sub subset_union_left).vs_sub e)
    have aB : a ∉ vs B := fun e => h ((p.on.sub subset_union_right).vs_sub e)
    have no : s(a,x) ∉ A := (p.on.sub subset_union_left).notMem h
    have no' : s(a,x) ∉ B := (p.on.sub subset_union_right).notMem h
    refine ⟨insert s(a,x) B,A,by rw [insert_union,union_comm],
      disjoint_insert_left.mpr ⟨no,d.symm⟩,mb.insert aB xB,ma,aA,?_⟩
    rw [card_insert_of_notMem no']
    rcases tail with ⟨bB,c⟩|⟨bA,c⟩
    · right
      have ba : b ≠ a := fun e => h (e ▸ p.last)
      have bx : b ≠ x := by
        intro e
        subst b
        have eq := p.trivial.2
        have z : A.card = 0 := card_eq_zero.mpr (union_eq_empty.mp eq).1
        omega
      rw [vs_insert]
      exact ⟨by simp [ba,bx,bB],c.symm⟩
    · exact .inl ⟨bA,by omega⟩

lemma line_through (N : Finset V) (h : N.Nonempty) : ∃ a b P, Line a b N P := by
  induction N using Finset.induction_on with
  | empty => simp at h
  | @insert a N ha ih =>
    rcases N.eq_empty_or_nonempty with rfl|ne
    · exact ⟨_,_,_,.nil a⟩
    obtain ⟨x,y,P,p⟩ := ih ne
    exact ⟨_,_,_,p.cons ha⟩

structure Pattern (N : Finset V) (A B : ES V) : Prop where
  on : On (A ∪ B) N
  sep : Disjoint A B
  left : Pairs A
  right : Pairs B
  eq : A.card = B.card
  size : N.card ≤ 2*A.card + 3
  cycle : A ∪ B = ∅ ∨ ∃ T, Circuit T (A ∪ B)

lemma pattern (N : Finset V) : ∃ A B, Pattern N A B := by
  by_cases sm : N.card ≤ 3
  · exact ⟨∅,∅,by constructor <;> simp [On, Pairs, sm]⟩
  obtain ⟨S,s,hs⟩ := exists_subset_card_eq (s := N) (n := 2*(N.card / 2)) (by omega)
  obtain ⟨x,y,P,p⟩ := line_through S (card_pos.mp (by omega))
  obtain ⟨A,B,rfl,d,m,n,xB,hb⟩ := p.alternate
  have c := p.card
  rw [card_union_of_disjoint d] at c
  have h : 3 ≤ S.card := by omega
  have out := p.outside h
  rw [mem_union,not_or] at out
  have cl := Circuit.close p h
  have e : A ∪ insert s(x,y) B = insert s(x,y) (A ∪ B) := union_insert ..
  rcases hb with ⟨yB,b⟩|⟨_,b⟩
  · refine ⟨A,insert s(x,y) B,?_⟩
    exact ⟨by rw [e]; exact cl.on.mono s,
      disjoint_insert_right.mpr ⟨out.1,d⟩,m,n.insert xB yB,
      by rw [card_insert_of_notMem out.2,b],by omega, .inr ⟨S,by rw [e]; exact cl⟩⟩
  · omega
end EG
