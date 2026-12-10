import FormalConjecturesUtil

/-! # Edge sets and finite packings of cycles and singletons -/

namespace Erdos184.EG

abbrev ESet (V : Type*) := Finset (Sym2 V)

variable {V : Type*} [DecidableEq V]

/-- Unordered edges between consecutive entries of a vertex list. -/
def pathEdges : List V → ESet V
  | [] | [_] => ∅
  | x :: y :: l => insert s(x,y) (pathEdges (y::l))

@[simp] theorem pathEdges_nil : pathEdges ([] : List V) = ∅ := rfl
@[simp] theorem pathEdges_singleton (v : V) : pathEdges [v] = ∅ := rfl
@[simp] theorem pathEdges_cons_cons (x y : V) (xs : List V) :
    pathEdges (x::y::xs) = insert s(x,y) (pathEdges (y::xs)) := rfl

def cycleEdges : List V → ESet V
  | [] => ∅
  | x :: xs => pathEdges (x :: xs ++ [x])

def IsPiece (s : ESet V) : Prop :=
  (∃ x y : V, x ≠ y ∧ s = {s(x,y)}) ∨
  (∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧ s = cycleEdges l)

/-- The elements are nonloops with endpoints in `U`. -/
def On (E : ESet V) (U : Finset V) : Prop :=
  ∀ e ∈ E, ¬e.IsDiag ∧ ∀ x ∈ e, x ∈ U

/-- A cycle/edge partition of size at most `k`, written entirely with edge finsets. -/
def Cost (E : ESet V) (k : ℕ) : Prop :=
  ∃ D : Finset (ESet V), (∀ t ∈ D, IsPiece t) ∧ (D : Set (ESet V)).PairwiseDisjoint id ∧
    D.biUnion id = E ∧ D.card ≤ k

lemma IsPiece.nonempty {e : ESet V} (he : IsPiece e) : e.Nonempty := by
  rcases he with ⟨a, b, _, rfl⟩ | ⟨l, _, hl, rfl⟩
  · exact Finset.singleton_nonempty _
  · match l with
    | [] => simp at hl
    | [_] => simp at hl
    | a::b::cs => exact ⟨s(a,b), Finset.mem_insert_self _ _⟩

lemma Cost.mono {E : ESet V} {a b : ℕ} (h : Cost E a) (hab : a ≤ b) : Cost E b := by
  obtain ⟨D, hD, hd, hc, hn⟩ := h
  exact ⟨D, hD, hd, hc, hn.trans hab⟩

lemma Cost.empty : Cost (∅ : ESet V) 0 := ⟨∅, by simp, by simp, by simp, by simp⟩

lemma Cost.piece {E : ESet V} (h : IsPiece E) : Cost E 1 :=
  ⟨{E}, by simpa using h, by simp, by simp, by simp⟩

lemma Cost.union {s t : ESet V} {a b : ℕ} (hs : Cost s a) (ht : Cost t b) (hd : Disjoint s t) :
    Cost (s ∪ t) (a + b) := by
  obtain ⟨A, hA, hdA, rfl, hcA⟩ := hs
  obtain ⟨B, hB, hdB, rfl, hcB⟩ := ht
  refine ⟨A ∪ B, ?_, ?_, Finset.union_biUnion .., (Finset.card_union_le _ _).trans (Nat.add_le_add hcA hcB)⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hA _) (hB _)
  · have hcross : ∀ x ∈ A, ∀ y ∈ B, Disjoint x y := by
      intro x hx y hy
      exact hd.mono (Finset.subset_biUnion_of_mem id hx) (Finset.subset_biUnion_of_mem id hy)
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hdA hx hy hxy
    · exact hcross _ hx _ hy
    · exact (hcross _ hy _ hx).symm
    · exact hdB hx hy hxy

lemma Cost.of_loopless {E : ESet V} (hE : ∀ e ∈ E, ¬e.IsDiag) : Cost E E.card := by
  induction E using Finset.induction_on with
  | empty => exact Cost.empty
  | @insert x E hx ih =>
    induction x using Sym2.ind with | _ a b =>
    have hp : Cost ({s(a,b)} : ESet V) 1 := Cost.piece (Or.inl ⟨a,b,by simpa using hE _ (Finset.mem_insert_self ..),rfl⟩)
    have he := ih (fun _ h ↦ hE _ (Finset.mem_insert_of_mem h))
    simpa [hx, Nat.add_comm] using hp.union he (by simpa using hx)

lemma Cost.biUnion {ι : Type*} (I : Finset ι) (S : ι → ESet V) (k : ι → ℕ)
    (hd : (I : Set ι).PairwiseDisjoint S) (h : ∀ i ∈ I, Cost (S i) (k i)) :
    Cost (I.biUnion S) (∑ i ∈ I, k i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Cost.empty (V := V))
  | @insert i I hi ih =>
    have h' : (I : Set ι).PairwiseDisjoint S := fun a ha b hb => hd (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    have hc := ih h' (fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj))
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    apply (h i (Finset.mem_insert_self ..)).union hc
    apply Finset.disjoint_left.mpr
    intro x hxi hxt
    obtain ⟨j, hj, hxy⟩ := Finset.mem_biUnion.mp hxt
    exact Finset.disjoint_left.mp (hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
      (by rintro rfl; exact hi hj)) hxi hxy

end Erdos184.EG
