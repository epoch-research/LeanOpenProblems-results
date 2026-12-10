import Submission.StarWindowPeeling

/-!
# Halving charges and the original loss budget

The charge at a split belongs only to its smaller shore. For every label with
`k` charges, `2^k` is at most the original piece order. This proves the
logarithmic charge bound, rather than assuming a split-count certificate.
All bounds refer to the pre-discard execution ledger.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow.Peeling

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d a : ℝ} {U : Finset V}

/-- Number of smaller-shore charges at a particular original label. -/
def charge : {U : Finset V} → Peeling G d a U → V → ℕ
  | _, .empty, _ => 0
  | _, .core _, _ => 0
  | _, .trim _ _ _ next, x => next.charge x
  | _, .split S _ _ _ _ _ left right, x =>
      (if x ∈ S then 1 else 0) + left.charge x + right.charge x

/-- Sum of the cardinalities of all charged smaller shores. -/
def splitWeight : {U : Finset V} → Peeling G d a U → ℕ
  | _, .empty => 0
  | _, .core _ => 0
  | _, .trim _ _ _ next => next.splitWeight
  | _, .split S _ _ _ _ _ left right => S.card + left.splitWeight + right.splitWeight

lemma charge_zero_of_not_mem (T : Peeling G d a U) {x : V} (hx : x ∉ U) : T.charge x = 0 := by
  induction T with
  | empty => rfl
  | core h => rfl
  | trim v hv low next ih => exact ih (fun h => hx (Finset.mem_of_mem_erase h))
  | split S hSU hS small ready low left right ihl ihr =>
    have hxS : x ∉ S := fun h => hx (hSU h)
    simp [charge, hxS, ihl hxS, ihr (fun h => hx (Finset.mem_sdiff.mp h).1)]

/-- Each successive charge halves the containing piece. Trims and charges to
the other shore cannot increase its order. -/
lemma pow_charge_le (T : Peeling G d a U) {x : V} (hx : x ∈ U) :
    2 ^ T.charge x ≤ U.card := by
  induction T with
  | empty => simp at hx
  | core h => simpa [charge] using Finset.card_pos.mpr h.nonempty
  | @trim W v hv low next ih =>
    by_cases hxv : x = v
    · subst x
      have hz := next.charge_zero_of_not_mem (Finset.notMem_erase v W)
      simpa [charge, hz] using Finset.card_pos.mpr ⟨v, hv⟩
    · exact (ih (Finset.mem_erase.mpr ⟨hxv, hx⟩)).trans
        (Finset.card_le_card (Finset.erase_subset _ _))
  | @split W S hSU hS small ready low left right ihl ihr =>
    by_cases hxS : x ∈ S
    · have hz := right.charge_zero_of_not_mem (fun h => (Finset.mem_sdiff.mp h).2 hxS)
      simp only [charge, hxS, if_true, hz, add_zero]
      rw [pow_add, pow_one]
      exact (Nat.mul_le_mul_left 2 (ihl hxS)).trans small
    · have hz := left.charge_zero_of_not_mem hxS
      simp only [charge, hxS, if_false, hz, zero_add]
      exact (ihr (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)).trans
        (Finset.card_le_card Finset.sdiff_subset)

lemma charge_le_log (T : Peeling G d a U) {x : V} (hx : x ∈ U) :
    T.charge x ≤ Nat.log 2 U.card := Nat.le_log_of_pow_le (by norm_num) (T.pow_charge_le hx)

lemma sum_charge (T : Peeling G d a U) : (∑ x, T.charge x) = T.splitWeight := by
  induction T with
  | empty => simp [charge, splitWeight]
  | core h => simp [charge, splitWeight]
  | trim v hv low next ih => exact ih
  | split S hSU hS small ready low left right ihl ihr =>
    simp [charge, splitWeight, Finset.sum_add_distrib, Finset.sum_boole, ihl, ihr]

/-- A slightly stronger bound than the required `F = 1 + ceil(log₂ N)` charge. -/
lemma splitWeight_le (T : Peeling G d a U) :
    T.splitWeight ≤ U.card * Nat.log 2 U.card := by
  rw [← T.sum_charge]
  have hs : (∑ x ∈ U, T.charge x) = ∑ x, T.charge x :=
    Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => T.charge_zero_of_not_mem hx)
  rw [← hs]
  calc
    (∑ x ∈ U, T.charge x) ≤ ∑ _ ∈ U, Nat.log 2 U.card :=
      Finset.sum_le_sum fun x hx => T.charge_le_log hx
    _ = _ := by simp

lemma cuts_card_le_weight (T : Peeling G d a U) :
    (T.cuts.card : ℝ) ≤ a * (T.splitWeight : ℝ) := by
  induction T with
  | empty => simp [cuts, splitWeight]
  | core h => simp [cuts, splitWeight]
  | trim v hv low next ih => exact ih
  | @split W S hSU hS small ready low left right ihl ihr =>
    have h1 := Finset.card_union_le (cutEdges G W S) (left.cuts ∪ right.cuts)
    have h2 := Finset.card_union_le left.cuts right.cuts
    have h1r : ((cutEdges G W S ∪ (left.cuts ∪ right.cuts)).card : ℝ) ≤
        (cutEdges G W S).card + (left.cuts ∪ right.cuts).card := by exact_mod_cast h1
    have h2r : ((left.cuts ∪ right.cuts).card : ℝ) ≤ left.cuts.card + right.cuts.card := by
      exact_mod_cast h2
    simp only [cuts, splitWeight, Nat.cast_add]
    linarith

lemma cuts_card_le (T : Peeling G d a U) (ha : 0 ≤ a) {F : ℝ}
    (hF : (Nat.log 2 U.card : ℝ) ≤ F) :
    (T.cuts.card : ℝ) ≤ a * F * (U.card : ℝ) := by
  have hw : (T.splitWeight : ℝ) ≤ (U.card : ℝ) * (Nat.log 2 U.card : ℝ) := by
    exact_mod_cast T.splitWeight_le
  have h := (T.cuts_card_le_weight).trans (mul_le_mul_of_nonneg_left hw ha)
  have hf := mul_le_mul_of_nonneg_left hF (mul_nonneg ha (Nat.cast_nonneg U.card))
  nlinarith

lemma record_empty_of_not_trimmed (T : Peeling G d a U) {x : V} (hx : x ∉ T.trimmed) :
    T.record x = ∅ := by
  induction T with
  | empty => rfl
  | core h => rfl
  | trim v hv low next ih =>
    have hxv : x ≠ v := fun h => hx (by simp [trimmed, h])
    rw [record, if_neg hxv]
    exact ih (fun h => hx (Finset.mem_insert_of_mem h))
  | split S hSU hS small ready low left right ihl ihr =>
    rw [record, ihl (fun h => hx (Finset.mem_union_left _ h)),
      ihr (fun h => hx (Finset.mem_union_right _ h))]
    simp

/-- Each first-trim record is strictly below the CURRENT degree threshold. -/
lemma record_card_lt (T : Peeling G d a U) {x : V} (hx : x ∈ T.trimmed) :
    ((T.record x).card : ℝ) < d := by
  induction T with
  | empty => simp [trimmed] at hx
  | core h => simp [trimmed] at hx
  | trim v hv low next ih =>
    by_cases hxv : x = v
    · subst x
      simpa [record, card_trimEdges G _ v hv] using low
    · rw [record, if_neg hxv]
      exact ih ((Finset.mem_insert.mp hx).resolve_left hxv)
  | @split W S hSU hS small ready low left right ihl ihr =>
    rcases Finset.mem_union.mp hx with hl | hr
    · have hn : x ∉ W \ S := fun h => (Finset.mem_sdiff.mp h).2 (left.trimmed_subset hl)
      rw [record, right.record_empty_of_not_mem hn, Finset.union_empty]
      exact ihl hl
    · have hn : x ∉ S := (Finset.mem_sdiff.mp (right.trimmed_subset hr)).2
      rw [record, left.record_empty_of_not_mem hn, Finset.empty_union]
      exact ihr hr

lemma sum_record_card_le (T : Peeling G d a U) :
    (∑ x, ((T.record x).card : ℝ)) ≤ d * (T.trimmed.card : ℝ) := by
  have hs : (∑ x ∈ T.trimmed, ((T.record x).card : ℝ)) = ∑ x, ((T.record x).card : ℝ) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp [T.record_empty_of_not_trimmed hx]
  rw [← hs]
  calc
    (∑ x ∈ T.trimmed, ((T.record x).card : ℝ)) ≤ ∑ _ ∈ T.trimmed, d :=
      Finset.sum_le_sum fun x hx => (T.record_card_lt hx).le
    _ = _ := by simp [mul_comm]

lemma kept_trim {W : Finset V} (v : V) (hv : v ∈ W)
    (low : (degreeWithin G W v : ℝ) < d) (next : Peeling G d a (W.erase v)) :
    (Peeling.trim v hv low next).kept = next.kept := rfl

lemma kept_split {W : Finset V} (S : Finset V) (hSU : S ⊆ W) (hS : S.Nonempty)
    (small : 2 * S.card ≤ W.card) (ready : ∀ v ∈ W, d ≤ (degreeWithin G W v : ℝ))
    (low : ((cutEdges G W S).card : ℝ) < a * (S.card : ℝ))
    (left : Peeling G d a S) (right : Peeling G d a (W \ S)) :
    (Peeling.split S hSU hS small ready low left right).kept = left.kept ∪ right.kept := by
  simp only [kept, cores, Finset.union_biUnion]

/-- Exhaustive original-edge ownership: cut, first trim, or an unchanged final
induced core. The reverse implication is also proved from actual edge inclusion. -/
lemma edge_ownership (T : Peeling G d a U) (e : Sym2 V) :
    e ∈ internalEdges G U ↔ e ∈ T.cuts ∨ (∃ x, e ∈ T.record x) ∨ e ∈ T.kept := by
  constructor
  · intro he
    induction T with
    | empty => simp at he
    | core h => exact Or.inr (Or.inr (by simpa [kept, cores] using he))
    | @trim W v hv low next ih =>
      rw [internalEdges_trim G W v, Finset.mem_union] at he
      rcases he with hs | hr
      · exact Or.inr (Or.inl ⟨v, by simpa [record] using hs⟩)
      · rcases ih hr with hc | ⟨x, hx⟩ | hk
        · exact Or.inl hc
        · have hxv : x ≠ v := by
            intro heq
            subst x
            rw [next.record_empty_of_not_mem (Finset.notMem_erase v W)] at hx
            simp at hx
          exact Or.inr (Or.inl ⟨x, by simpa [record, hxv] using hx⟩)
        · exact Or.inr (Or.inr hk)
    | @split W S hSU hS small ready low left right ihl ihr =>
      rw [internalEdges_split G W S hSU, Finset.mem_union, Finset.mem_union] at he
      rcases he with hc | hl | hr
      · exact Or.inl (Finset.mem_union_left _ hc)
      · rcases ihl hl with hc | ⟨x, hx⟩ | hk
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_left _ hc))
        · exact Or.inr (Or.inl ⟨x, Finset.mem_union_left _ hx⟩)
        · exact Or.inr (Or.inr (by rw [kept_split]; exact Finset.mem_union_left _ hk))
      · rcases ihr hr with hc | ⟨x, hx⟩ | hk
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_right _ hc))
        · exact Or.inr (Or.inl ⟨x, Finset.mem_union_right _ hx⟩)
        · exact Or.inr (Or.inr (by rw [kept_split]; exact Finset.mem_union_right _ hk))
  · rintro (hc | ⟨x, hx⟩ | hk)
    · exact T.cuts_subset hc
    · exact T.record_subset x hx
    · exact T.kept_subset hk

/-- The old loss is paid only by actual cut records and current first-trim records. -/
lemma loss_card_le (T : Peeling G d a U) :
    (T.loss.card : ℝ) ≤ (T.cuts.card : ℝ) + d * (T.trimmed.card : ℝ) := by
  have hsub : T.loss ⊆ T.cuts ∪ Finset.univ.biUnion T.record := by
    intro e he
    have he' := Finset.mem_sdiff.mp he
    rcases (T.edge_ownership e).mp he'.1 with hc | ⟨x, hx⟩ | hk
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hx⟩)
    · exact (he'.2 hk).elim
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hr : (T.loss.card : ℝ) ≤ (T.cuts.card : ℝ) + ∑ x, ((T.record x).card : ℝ) := by
    exact_mod_cast hcard
  exact hr.trans (add_le_add le_rfl T.sum_record_card_le)

/-- Numerical-gate form of the required strict original loss bound. In particular
`a*F*N = N*d*h^(-u)/64 < N*d` is sufficient, for any positive retuning `u`. -/
theorem loss_card_lt_two (T : Peeling G d a U) (hd : 0 ≤ d) (ha : 0 ≤ a)
    {F : ℝ} (hF : (Nat.log 2 U.card : ℝ) ≤ F)
    (hcut : a * F * (U.card : ℝ) < (U.card : ℝ) * d) :
    (T.loss.card : ℝ) < 2 * (U.card : ℝ) * d := by
  have hc := T.cuts_card_le ha hF
  have ht : (T.trimmed.card : ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card T.trimmed_subset
  have htl := mul_le_mul_of_nonneg_left ht hd
  have hl := T.loss_card_le
  nlinarith

end StarWindow.Peeling
