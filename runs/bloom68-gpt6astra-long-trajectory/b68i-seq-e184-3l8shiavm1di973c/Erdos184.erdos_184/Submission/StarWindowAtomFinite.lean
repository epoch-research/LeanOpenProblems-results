import Submission.StarWindowAtomInterface

/-!
# Finite choices and pairing with at most one leftover

Both existence results below are finite greedy constructions. They have only
cardinality/finite-incidence hypotheses, not a matching or coloring oracle.
`Pairing` retains the actual two labels of every pair and its leftover set.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section

namespace StarWindowAtom

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- Greedy choices from literal rows, forbidding equality on a symmetric
conflict relation. The strict row-size condition includes every conflict. -/
theorem finite_greedy_choices [Nonempty V] (D : Finset I) (row : I → Finset V)
    (C : I → I → Prop) (hsym : Symmetric C) (hloop : Irreflexive C)
    (hroom : ∀ i ∈ D, (D.filter (C i)).card < (row i).card) :
    ∃ f : I → V, (∀ i ∈ D, f i ∈ row i) ∧
      ∀ i ∈ D, ∀ j ∈ D, C i j → f i ≠ f j := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice ‹Nonempty V›, by simp, by simp⟩
  | @insert i D hi ih =>
    obtain ⟨f, hf, hC⟩ := ih (by
      intro j hj
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans_lt
        (hroom j (Finset.mem_insert_of_mem hj)))
    let blocked := (D.filter (C i)).image f
    have hb : blocked.card < (row i).card :=
      Finset.card_image_le.trans_lt ((Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans_lt
          (hroom i (Finset.mem_insert_self _ _)))
    obtain ⟨v, hv, hnv⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
    refine ⟨Function.update f i v, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa using hv
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hf j hj
    · intro j hj k hk hjk
      by_cases hji : j = i
      · by_cases hki : k = i
        · exact (hloop i (by simpa [hji, hki] using hjk)).elim
        · have hkD := (Finset.mem_insert.mp hk).resolve_left hki
          have hik : C i k := hji ▸ hjk
          simp only [hji, Function.update_self, Function.update_of_ne hki]
          intro he
          exact hnv (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkD, hik⟩, he.symm⟩)
      · have hjD := (Finset.mem_insert.mp hj).resolve_left hji
        by_cases hki : k = i
        · have hij : C i j := hsym (hki ▸ hjk)
          simp only [hki, Function.update_self, Function.update_of_ne hji]
          intro he
          exact hnv (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjD, hij⟩, he⟩)
        · have hkD := (Finset.mem_insert.mp hk).resolve_left hki
          simpa [Function.update_of_ne hji, Function.update_of_ne hki] using hC j hjD k hkD hjk

/-- The physical label set of an ordered pair; the order is only bookkeeping. -/
def pairLabels (p : V × V) : Finset V := {p.1, p.2}

/-- Finite exact pairing, with zero or one labels deliberately left unpaired. -/
structure Pairing (s : Finset V) where
  pairs : Finset (V × V)
  distinct : ∀ p ∈ pairs, p.1 ≠ p.2
  disjoint : (↑pairs : Set (V × V)).PairwiseDisjoint pairLabels
  rest : Finset V
  rest_card : rest.card ≤ 1
  rest_disjoint : Disjoint (pairs.biUnion pairLabels) rest
  cover : pairs.biUnion pairLabels ∪ rest = s

namespace Pairing
variable {s : Finset V} (P : Pairing s)

lemma pair_subset {p : V × V} (hp : p ∈ P.pairs) : pairLabels p ⊆ s := by
  rw [← P.cover]
  exact (Finset.subset_biUnion_of_mem pairLabels hp).trans Finset.subset_union_left

lemma rest_subset : P.rest ⊆ s := by
  calc P.rest ⊆ P.pairs.biUnion pairLabels ∪ P.rest := Finset.subset_union_right
       _ = s := P.cover

lemma card_identity : 2 * P.pairs.card + P.rest.card = s.card := by
  have hc := congrArg Finset.card P.cover
  rw [Finset.card_union_of_disjoint P.rest_disjoint,
    Finset.card_biUnion P.disjoint] at hc
  rw [← hc]
  congr 1
  calc
    2 * P.pairs.card = ∑ _p ∈ P.pairs, 2 := by simp [Nat.mul_comm]
    _ = ∑ p ∈ P.pairs, (pairLabels p).card := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [pairLabels, P.distinct p hp]

lemma rest_parity : P.rest.card % 2 = s.card % 2 := by have := P.card_identity; omega

lemma unique_pair {x : V} (hx : x ∈ s) (hn : x ∉ P.rest) :
    ∃! p : P.pairs, x ∈ pairLabels p.val := by
  have hx' : x ∈ P.pairs.biUnion pairLabels := by
    rw [← P.cover] at hx
    exact (Finset.mem_union.mp hx).resolve_right hn
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx'
  refine ⟨⟨p, hp⟩, hx, ?_⟩
  intro q hq
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint q.property hp hne) hq hx
end Pairing

/-- Remove two actual labels at a time. No parity/matching theorem is assumed. -/
theorem exists_pairing (s : Finset V) : Nonempty (Pairing s) := by
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hs : s.card ≤ 1
  · exact ⟨{
      pairs := ∅
      distinct := by simp
      disjoint := by simp
      rest := s
      rest_card := hs
      rest_disjoint := by simp
      cover := by simp }⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  let r := s \ {x, y}
  have hrs : r ⊂ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro he
    have : x ∈ r := he.symm ▸ hx
    simp [r] at this
  obtain ⟨P⟩ := ih r hrs
  have hdis : ∀ p ∈ P.pairs, Disjoint (pairLabels (x, y)) (pairLabels p) := by
    intro p hp
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have hzR := P.pair_subset hp hz'
    exact (Finset.mem_sdiff.mp hzR).2 hz
  refine ⟨{
    pairs := insert (x, y) P.pairs
    distinct := ?_
    disjoint := ?_
    rest := P.rest
    rest_card := P.rest_card
    rest_disjoint := ?_
    cover := ?_
  }⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hxy
    · exact P.distinct p hp
  · intro p hp q hq hne
    rcases Finset.mem_insert.mp hp with rfl | hp <;>
      rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (hne rfl).elim
    · exact hdis q hq
    · exact (hdis p hp).symm
    · exact P.disjoint hp hq hne
  · rw [Finset.biUnion_insert]
    apply Finset.disjoint_union_left.mpr
    refine ⟨?_, P.rest_disjoint⟩
    apply Finset.disjoint_left.mpr
    intro z hz hr
    exact (Finset.mem_sdiff.mp (P.rest_subset hr)).2 hz
  · rw [Finset.biUnion_insert, Finset.union_assoc, P.cover]
    change {x, y} ∪ (s \ {x, y}) = s
    exact Finset.union_sdiff_of_subset (by simp [Finset.insert_subset_iff, hx, hy])

namespace Pairing
variable {s : Finset V} {x y : V}

/-- Restore one removed pair, retaining all the original-label ownership. -/
def addPair (P : Pairing (s \ {x, y})) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    Pairing s where
  pairs := insert (x, y) P.pairs
  distinct := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hxy
    · exact P.distinct p hp
  disjoint := by
    have hdis : ∀ p ∈ P.pairs, Disjoint (pairLabels (x, y)) (pairLabels p) := by
      intro p hp
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (Finset.mem_sdiff.mp (P.pair_subset hp hz')).2 hz
    intro p hp q hq hne
    rcases Finset.mem_insert.mp hp with rfl | hp <;>
      rcases Finset.mem_insert.mp hq with rfl | hq
    · exact (hne rfl).elim
    · exact hdis q hq
    · exact (hdis p hp).symm
    · exact P.disjoint hp hq hne
  rest := P.rest
  rest_card := P.rest_card
  rest_disjoint := by
    rw [Finset.biUnion_insert]
    apply Finset.disjoint_union_left.mpr
    refine ⟨?_, P.rest_disjoint⟩
    apply Finset.disjoint_left.mpr
    intro z hz hr
    exact (Finset.mem_sdiff.mp (P.rest_subset hr)).2 hz
  cover := by
    rw [Finset.biUnion_insert, Finset.union_assoc, P.cover]
    exact Finset.union_sdiff_of_subset (by simp [pairLabels, Finset.insert_subset_iff, hx, hy])

lemma rest_empty_of_even (P : Pairing s) (he : Even s.card) : P.rest = ∅ := by
  have hmod := P.rest_parity
  have he' := Nat.even_iff.mp he
  have hr := P.rest_card
  apply Finset.card_eq_zero.mp
  omega
end Pairing

/-- Ambient parity and EXACTLY THREE spoke classes leave at most one mixed
pair. The same-class pairs are actually removed, not charged abstractly. -/
theorem exists_three_class_pairing (s : Finset V) (c : V → Fin 3) (he : Even s.card) :
    ∃ P : Pairing s, P.rest = ∅ ∧
      (P.pairs.filter fun p => c p.1 ≠ c p.2).card ≤ 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hsame : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ c x = c y
    · obtain ⟨x, hx, y, hy, hxy, hc⟩ := hsame
      have hs : s \ {x, y} ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro hh
        have hm : x ∈ s \ {x, y} := hh.symm ▸ hx
        simp at hm
      have hcard : (s \ {x, y}).card + 2 = s.card := by
        have hc' := Finset.card_sdiff_add_card_eq_card
          (show ({x, y} : Finset V) ⊆ s by simp [Finset.insert_subset_iff, hx, hy])
        simpa [hxy] using hc'
      have hev : Even (s \ {x, y}).card := by
        rw [Nat.even_iff] at he ⊢
        omega
      obtain ⟨P, hP, hb⟩ := ih _ hs hev
      refine ⟨P.addPair hx hy hxy, hP, ?_⟩
      simpa [Pairing.addPair, Finset.filter_insert, hc] using hb
    · obtain ⟨P⟩ := exists_pairing s
      have hinj : Set.InjOn c s := by
        intro x hx y hy hxy
        by_contra hn
        exact hsame ⟨x, hx, y, hy, hn, hxy⟩
      have hcard : s.card ≤ 3 := by
        calc s.card = (s.image c).card := (Finset.card_image_of_injOn hinj).symm
             _ ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
             _ = 3 := by simp
      have hr := P.rest_empty_of_even he
      have hc := P.card_identity
      rw [hr, Finset.card_empty] at hc
      refine ⟨P, hr, (Finset.card_filter_le _ _).trans ?_⟩
      omega

end StarWindowAtom
