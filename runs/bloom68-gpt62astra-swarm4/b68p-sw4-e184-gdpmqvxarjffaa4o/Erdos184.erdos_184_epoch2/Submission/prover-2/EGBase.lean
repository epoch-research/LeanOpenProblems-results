import FormalConjecturesUtil
/-! # Finite graphs presented by edge sets -/

open scoped Classical

namespace EG
variable {V : Type*} [DecidableEq V]
def pathEdges : List V → Finset (Sym2 V)
  | a :: b :: l => insert s(a,b) (pathEdges (b :: l))
  | _ => ∅
def cycEdges (l : List V) : Finset (Sym2 V) := pathEdges (l ++ l.take 1)
def verts (E : Finset (Sym2 V)) : Finset V := E.biUnion Sym2.toFinset
def adj (E : Finset (Sym2 V)) (x y : V) : Prop := s(x,y) ∈ E
def simple (E : Finset (Sym2 V)) : Prop := ∀ x : V, s(x,x) ∉ E
def deg (E : Finset (Sym2 V)) (v : V) : ℕ := (E.filter (fun e ↦ v ∈ e)).card
def cover (E : Finset (Sym2 V)) (Y : Finset V) : Prop := ∀ e ∈ E, ∃ y ∈ Y, y ∈ e
def Good (P : Finset (Sym2 V)) : Prop := P.card = 1 ∨ ∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧ P = cycEdges l
def Partition (E : Finset (Sym2 V)) (D : Finset (Finset (Sym2 V))) : Prop := (∀ P∈D, Good P) ∧ (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.biUnion id = E
private theorem ex_part_card (E : Finset (Sym2 V)) :
    ∃ k : ℕ, ∃ D, Partition E D ∧ D.card = k := by
  let D := E.image (fun e ↦ {e} : Sym2 V → Finset (Sym2 V))
  refine ⟨D.card, D, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro P hP
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    exact Or.inl (Finset.card_singleton e)
  · intro P hP Q hQ hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hQ
    change Disjoint {e} ({f} : Finset (Sym2 V))
    simpa using (fun eq ↦ hne (congrArg (fun e : Sym2 V ↦ ({e} : Finset (Sym2 V))) eq) : e ≠ f)
  · ext e
    simp [D]

noncomputable def cost (E : Finset (Sym2 V)) := Nat.find (ex_part_card E)

theorem exists_partition (E : Finset (Sym2 V)) : ∃ D, Partition E D ∧ D.card = cost E :=
  Nat.find_spec (ex_part_card E)

theorem cost_le_of_partition {E : Finset (Sym2 V)} {D} (h : Partition E D) :
    cost E ≤ D.card := Nat.find_min' _ ⟨D, h, rfl⟩

theorem cost_le_card (E : Finset (Sym2 V)) : cost E ≤ E.card := by
  let D := E.image (fun e ↦ {e} : Sym2 V → Finset (Sym2 V))
  apply le_trans (cost_le_of_partition (D := D) ?_) Finset.card_image_le
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    exact Or.inl (Finset.card_singleton e)
  · intro P hP Q hQ hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hQ
    change Disjoint {e} ({f} : Finset (Sym2 V))
    simpa using (fun eq ↦ hne (congrArg (fun e : Sym2 V ↦ ({e} : Finset (Sym2 V))) eq) : e ≠ f)
  · ext e; simp [D]

theorem Partition.subset {E : Finset (Sym2 V)} {D} (h : Partition E D) {P} (hP : P ∈ D) : P ⊆ E := by
  intro e he; rw [← h.2.2]; exact Finset.mem_biUnion.mpr ⟨P, hP, he⟩

theorem Partition.union {E F : Finset (Sym2 V)} {D D'} (h : Partition E D)
    (h' : Partition F D') (hd : Disjoint E F) : Partition (E ∪ F) (D ∪ D') := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP; rcases Finset.mem_union.mp hP with hP|hP <;> first | exact h.1 P hP | exact h'.1 P hP
  · intro P hP Q hQ hPQ
    rcases Finset.mem_union.mp hP with hP|hP <;> rcases Finset.mem_union.mp hQ with hQ|hQ
    · exact h.2.1 hP hQ hPQ
    · exact hd.mono (h.subset hP) (h'.subset hQ)
    · exact hd.symm.mono (h'.subset hP) (h.subset hQ)
    · exact h'.2.1 hP hQ hPQ
  · simp [Finset.union_biUnion, h.2.2, h'.2.2]

theorem cost_union_le {E F : Finset (Sym2 V)} (h : Disjoint E F) :
    cost (E ∪ F) ≤ cost E + cost F := by
  obtain ⟨D,hD,e⟩ := exists_partition E
  obtain ⟨D',hD',e'⟩ := exists_partition F
  rw [←e,←e']
  exact (cost_le_of_partition (hD.union hD' h)).trans (Finset.card_union_le D D')

theorem cost_le_one_of_good {E : Finset (Sym2 V)} (h : Good E) : cost E ≤ 1 := by
  apply (cost_le_of_partition (D := {E}) ?_).trans_eq (Finset.card_singleton _)
  exact ⟨by simpa, by simp, by simp⟩

end EG
