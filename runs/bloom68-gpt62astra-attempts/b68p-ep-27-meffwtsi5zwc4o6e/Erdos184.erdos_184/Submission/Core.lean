import FormalConjecturesUtil

namespace EG
open SimpleGraph
open scoped Classical

abbrev VS := Finset ℕ
abbrev ES := Finset (Sym2 ℕ)
abbrev Full := (⊤ : SimpleGraph ℕ)

def verts (E : ES) : VS := E.biUnion Sym2.toFinset

def Valid (S : VS) (E : ES) : Prop := verts E ⊆ S ∧ ∀ e ∈ E, ¬e.IsDiag

def deg (E : ES) (x : ℕ) : ℕ := (E.filter (x ∈ ·)).card

def Cycle (C : ES) : Prop := ∃ (v : ℕ) (p : Full.Walk v v), p.IsCycle ∧ p.edges.toFinset = C

def Piece (C : ES) : Prop := Cycle C ∨ C.card = 1

def Parts (E : ES) (D : Finset ES) : Prop :=
  (∀ C ∈ D, Piece C) ∧ (D : Set ES).PairwiseDisjoint id ∧ D.biUnion id = E

lemma single_parts (E : ES) : Parts E (E.image fun e ↦ {e}) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Piece]
  · intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    change Disjoint {i} ({j} : ES); simpa using hne
  · ext; simp

lemma partsExist (E : ES) : ∃ n : ℕ, ∃ D, Parts E D ∧ D.card = n :=
  ⟨_, _, single_parts E, rfl⟩

noncomputable def cost (E : ES) := Nat.find (partsExist E)

lemma cost_spec (E : ES) : ∃ D, Parts E D ∧ D.card = cost E := Nat.find_spec (partsExist E)

lemma cost_le_of_parts {E : ES} {D : Finset ES} (h : Parts E D) : cost E ≤ D.card :=
  Nat.find_min' (partsExist E) ⟨D, h, rfl⟩

lemma cost_le_card (E : ES) : cost E ≤ E.card :=
  (cost_le_of_parts (single_parts E)).trans Finset.card_image_le

@[simp] lemma cost_empty : cost ∅ = 0 := Nat.eq_zero_of_le_zero (cost_le_card ∅)

lemma cost_piece {C : ES} (h : Piece C) : cost C ≤ 1 := by
  simpa using (cost_le_of_parts (E := C) (D := {C}) (by simpa [Parts] using h))

lemma parts_subset {E : ES} {D : Finset ES} (h : Parts E D) {C : ES} (hc : C ∈ D) : C ⊆ E := by
  rw [← h.2.2]; exact Finset.subset_biUnion_of_mem id hc

lemma cost_union {A B : ES} (hd : Disjoint A B) : cost (A ∪ B) ≤ cost A + cost B := by
  obtain ⟨D, hD, heD⟩ := cost_spec A
  obtain ⟨T, hT, heT⟩ := cost_spec B
  rw [← heD, ← heT]
  apply le_trans (cost_le_of_parts (D := D ∪ T) ?_) (Finset.card_union_le _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro C hc; rcases Finset.mem_union.mp hc with h | h
    · exact hD.1 C h
    · exact hT.1 C h
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hD.2.1 hx hy hne
    · exact hd.mono (parts_subset hD hx) (parts_subset hT hy)
    · exact hd.symm.mono (parts_subset hT hx) (parts_subset hD hy)
    · exact hT.2.1 hx hy hne
  · rw [Finset.union_biUnion, hD.2.2, hT.2.2]

lemma cost_del_cycle {C E : ES} (hc : Cycle C) (hs : C ⊆ E) : cost E ≤ 1 + cost (E \ C) := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset hs]
  exact (cost_union Finset.disjoint_sdiff).trans (Nat.add_le_add_right (cost_piece (Or.inl hc)) _)

end EG
