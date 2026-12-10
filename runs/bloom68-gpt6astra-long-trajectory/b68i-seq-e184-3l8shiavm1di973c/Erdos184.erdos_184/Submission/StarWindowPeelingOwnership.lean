import Submission.StarWindowCoreIncidence

/-!
# Exact and exclusive edge ownership in a peeling execution

Every original planning edge is owned by exactly one of a cut record, its
first trimmed endpoint, or a surviving induced core. All first-trim records
are pairwise disjoint, and none meets a cut or a surviving supply. Thus the
loss count is an exact identity, not merely a union-bound estimate.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow.Peeling

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d a : ℝ} {U : Finset V}

lemma record_endpoint (T : Peeling G d a U) (x : V) {e : Sym2 V} (he : e ∈ T.record x) :
    x ∈ e := by
  induction T with
  | empty => simp [record] at he
  | core h => simp [record] at he
  | @trim W v hv low next ih =>
    by_cases hx : x = v
    · subst x
      have he' : e ∈ trimEdges G W v := by simpa [record] using he
      exact (Finset.mem_filter.mp he').2
    · exact ih (by simpa [record, hx] using he)
  | split S hSU hS small ready low left right ihl ihr =>
    rcases Finset.mem_union.mp he with hl | hr
    · exact ihl hl
    · exact ihr hr

lemma record_subset_loss (T : Peeling G d a U) (x : V) : T.record x ⊆ T.loss := by
  intro e he
  refine Finset.mem_sdiff.mpr ⟨T.record_subset x he, ?_⟩
  have hxt : x ∈ T.trimmed := by
    by_contra hn
    rw [T.record_empty_of_not_trimmed hn] at he
    simp at he
  intro hk
  obtain ⟨W, hW, heW⟩ := Finset.mem_biUnion.mp hk
  have hxW := (Finset.mem_filter.mp heW).2
    ((Sym2.mem_toFinset).mpr (T.record_endpoint x he))
  exact T.trimmed_not_in_core hxt hW hxW

lemma records_pairwise (T : Peeling G d a U) : Pairwise (fun x y => Disjoint (T.record x) (T.record y)) := by
  intro x y hxy
  induction T with
  | empty => simp [record]
  | core h => simp [record]
  | @trim W v hv low next ih =>
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact (hxy (hx.trans hy.symm)).elim
    · simp only [record, hx, if_true, hy, if_false]
      exact (trimEdges_disjoint_remainder G W v).mono_right (next.record_subset y)
    · simp only [record, hx, if_false, hy, if_true]
      exact ((trimEdges_disjoint_remainder G W v).mono_right (next.record_subset x)).symm
    · simpa only [record, hx, hy, if_false] using ih
  | @split W S hSU hS small ready low left right ihl ihr =>
    have hLR : Disjoint (internalEdges G S) (internalEdges G (W \ S)) :=
      internalEdges_disjoint G Finset.disjoint_sdiff
    apply Finset.disjoint_left.mpr
    intro e he hf
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact Finset.disjoint_left.mp ihl he hf
    · exact Finset.disjoint_left.mp hLR (left.record_subset x he) (right.record_subset y hf)
    · exact Finset.disjoint_left.mp hLR (left.record_subset y hf) (right.record_subset x he)
    · exact Finset.disjoint_left.mp ihr he hf

lemma cuts_disjoint_record (T : Peeling G d a U) (x : V) : Disjoint T.cuts (T.record x) := by
  induction T with
  | empty => simp [cuts]
  | core h => simp [cuts]
  | @trim W v hv low next ih =>
    by_cases hx : x = v
    · simp only [cuts, record, hx, if_true]
      exact ((trimEdges_disjoint_remainder G W v).mono_right next.cuts_subset).symm
    · simpa only [cuts, record, hx, if_false] using ih
  | @split W S hSU hS small ready low left right ihl ihr =>
    have hcut := cutEdges_disjoint_pieces G W S
    have hLR : Disjoint (internalEdges G S) (internalEdges G (W \ S)) :=
      internalEdges_disjoint G Finset.disjoint_sdiff
    apply Finset.disjoint_left.mpr
    intro e he hf
    rcases Finset.mem_union.mp he with he | he
    · apply Finset.disjoint_left.mp hcut he
      rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.mem_union_left _ (left.record_subset x hf)
      · exact Finset.mem_union_right _ (right.record_subset x hf)
    · rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.disjoint_left.mp ihl he hf
      · exact Finset.disjoint_left.mp hLR (left.cuts_subset he) (right.record_subset x hf)
      · exact Finset.disjoint_left.mp hLR (left.record_subset x hf) (right.cuts_subset he)
      · exact Finset.disjoint_left.mp ihr he hf

lemma cuts_disjoint_kept (T : Peeling G d a U) : Disjoint T.cuts T.kept := by
  induction T with
  | empty => simp [cuts]
  | core h => simp [cuts]
  | trim v hv low next ih => exact ih
  | @split W S hSU hS small ready low left right ihl ihr =>
    have hcut := cutEdges_disjoint_pieces G W S
    have hLR : Disjoint (internalEdges G S) (internalEdges G (W \ S)) :=
      internalEdges_disjoint G Finset.disjoint_sdiff
    apply Finset.disjoint_left.mpr
    intro e he hf
    rw [kept_split, Finset.mem_union] at hf
    rcases Finset.mem_union.mp he with he | he
    · apply Finset.disjoint_left.mp hcut he
      rcases hf with hf | hf
      · exact Finset.mem_union_left _ (left.kept_subset hf)
      · exact Finset.mem_union_right _ (right.kept_subset hf)
    · rcases Finset.mem_union.mp he with he | he <;> rcases hf with hf | hf
      · exact Finset.disjoint_left.mp ihl he hf
      · exact Finset.disjoint_left.mp hLR (left.cuts_subset he) (right.kept_subset hf)
      · exact Finset.disjoint_left.mp hLR (left.kept_subset hf) (right.cuts_subset he)
      · exact Finset.disjoint_left.mp ihr he hf

lemma cuts_subset_loss (T : Peeling G d a U) : T.cuts ⊆ T.loss := by
  intro e he
  exact Finset.mem_sdiff.mpr ⟨T.cuts_subset he, Finset.disjoint_left.mp T.cuts_disjoint_kept he⟩

lemma loss_eq_records (T : Peeling G d a U) :
    T.loss = T.cuts ∪ Finset.univ.biUnion T.record := by
  ext e
  constructor
  · intro he
    have he' := Finset.mem_sdiff.mp he
    rcases (T.edge_ownership e).mp he'.1 with hc | ⟨x, hx⟩ | hk
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hx⟩)
    · exact (he'.2 hk).elim
  · intro he
    rcases Finset.mem_union.mp he with hc | hr
    · exact T.cuts_subset_loss hc
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hr
      exact T.record_subset_loss x hx

/-- Exact cut-plus-first-trim loss identity. -/
theorem loss_card_eq (T : Peeling G d a U) :
    T.loss.card = T.cuts.card + ∑ x, (T.record x).card := by
  rw [T.loss_eq_records, Finset.card_union_of_disjoint, Finset.card_biUnion]
  · intro x _ y _ hxy
    exact T.records_pairwise hxy
  · apply (Finset.disjoint_biUnion_right _ _ _).mpr
    intro x _
    exact T.cuts_disjoint_record x

/-- Cut edges at distinct recursive split nodes are never counted twice. -/
lemma cuts_split_card {W S : Finset V} (hSU : S ⊆ W) (hS : S.Nonempty)
    (small : 2 * S.card ≤ W.card) (ready : ∀ v ∈ W, d ≤ (degreeWithin G W v : ℝ))
    (low : ((cutEdges G W S).card : ℝ) < a * (S.card : ℝ))
    (left : Peeling G d a S) (right : Peeling G d a (W \ S)) :
    (Peeling.split S hSU hS small ready low left right).cuts.card =
      (cutEdges G W S).card + left.cuts.card + right.cuts.card := by
  have hLR : Disjoint left.cuts right.cuts :=
    (internalEdges_disjoint G (show Disjoint S (W \ S) from Finset.disjoint_sdiff)).mono left.cuts_subset right.cuts_subset
  have hc : Disjoint (cutEdges G W S) (left.cuts ∪ right.cuts) :=
    (cutEdges_disjoint_pieces G W S).mono_right (Finset.union_subset_union left.cuts_subset right.cuts_subset)
  rw [cuts, Finset.card_union_of_disjoint hc, Finset.card_union_of_disjoint hLR]
  omega

end StarWindow.Peeling
