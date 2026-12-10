import Submission.ParityForest

/-!
# Even-away-from-protected forest support

All graphs retain their original isolates.  The only hypotheses are finiteness,
acyclicity and even degrees away from the protected set.  The counting argument
is applied on the *positive support*, not on the ambient vertex set.  No
quantitative cycle-decomposition or analytic interface is used.
-/

set_option linter.style.openClassical false
open SimpleGraph PhysicalGraph
open scoped Classical BigOperators

namespace SelectiveScaffold

variable {V : Type*} [Fintype V] (F : SimpleGraph V) (A : Finset V)

/-- Retain protected vertices, including protected isolates and degree-two
vertices, together with every branch of the surviving forest. -/
noncomputable def retained : Finset V := A ∪ Finset.univ.filter (fun v => 3 ≤ F.degree v)

@[simp] theorem mem_retained (v : V) : v ∈ retained F A ↔ v ∈ A ∨ 3 ≤ F.degree v := by
  simp [retained]

theorem protected_subset_retained : A ⊆ retained F A := Finset.subset_union_left

@[simp] theorem retained_bot : retained (⊥ : SimpleGraph V) A = A := by
  ext v
  simp [retained]

variable {F A}

/-- An unprotected branch has at least four incident physical forest edges. -/
theorem nonprotected_branch_degree (he : ∀ v ∉ A, Even (F.degree v))
    {v : V} (ha : v ∉ A) (hb : 3 ≤ F.degree v) : 4 ≤ F.degree v := by
  obtain ⟨k, hk⟩ := he v ha
  omega

/-- Every leaf is protected. -/
theorem leaf_mem_protected (he : ∀ v ∉ A, Even (F.degree v))
    {v : V} (hv : F.degree v = 1) : v ∈ A := by
  by_contra ha
  obtain ⟨k, hk⟩ := he v ha
  omega

/-- A vertex not retained is either isolated or has degree exactly two. -/
theorem degree_zero_or_two_of_not_retained (he : ∀ v ∉ A, Even (F.degree v))
    {v : V} (hv : v ∉ retained F A) : F.degree v = 0 ∨ F.degree v = 2 := by
  have ha : v ∉ A := fun h => hv (protected_subset_retained F A h)
  have hb : ¬3 ≤ F.degree v := fun h => hv ((mem_retained F A v).mpr (Or.inr h))
  obtain ⟨k, hk⟩ := he v ha
  omega

/-- The strict forest edge bound on positive vertices; ambient isolates do not
weaken it. -/
theorem forest_edges_support_bound (hf : F.IsAcyclic) :
    F.edgeFinset.card ≤ F.support.toFinset.card - 1 := by
  have h : (F.induce F.support).edgeFinset.card ≤ Fintype.card F.support - 1 := by
    convert card_edges_le_of_isAcyclic (hf.induce F.support) using 1
    congr!
  have hc : (F.induce F.support).edgeFinset.card = F.edgeFinset.card := by
    convert F.card_edgeFinset_induce_support using 1
  rw [hc] at h
  simpa only [Set.toFinset_card] using h

/-- If the forest has an edge, twice the number of unprotected branches plus
two is at most the number of protected labels.  The proof counts only positive
vertices, so it also permits arbitrarily many unprotected isolates. -/
theorem branch_count_of_nonempty (hf : F.IsAcyclic)
    (he : ∀ v ∉ A, Even (F.degree v)) (hne : F.support.Nonempty) :
    2 * (retained F A \ A).card + 2 ≤ A.card := by
  let P := F.support.toFinset
  let B := retained F A \ A
  have hBP : B ⊆ P := by
    intro v hv
    obtain ⟨hs, ha⟩ := Finset.mem_sdiff.mp hv
    have hb := (mem_retained F A v).mp hs
    have hd : 0 < F.degree v := by rcases hb with hb | hb; contradiction; omega
    exact Set.mem_toFinset.mpr ((F.degree_pos_iff_mem_support v).mp hd)
  have hsum : ∑ v ∈ P, (2 + if v ∈ B then 2 else 0) ≤
      ∑ v ∈ P, (F.degree v + if v ∈ A then 1 else 0) := by
    apply Finset.sum_le_sum
    intro v hv
    have hp : 0 < F.degree v := (F.degree_pos_iff_mem_support v).mpr
      (Set.mem_toFinset.mp hv)
    by_cases ha : v ∈ A
    · have hn : v ∉ B := fun h => (Finset.mem_sdiff.mp h).2 ha
      simp only [ha, hn, if_true, if_false]
      omega
    · by_cases hb : v ∈ B
      · have hbr : 3 ≤ F.degree v := by
          rcases (mem_retained F A v).mp (Finset.mem_sdiff.mp hb).1 with h | h
          · exact (ha h).elim
          · exact h
        have hd := nonprotected_branch_degree he ha hbr
        simp only [ha, hb, if_true, if_false]
        omega
      · obtain ⟨k, hk⟩ := he v ha
        simp only [ha, hb, if_false]
        omega
  have hBsum : (∑ v ∈ P, if v ∈ B then 2 else 0) = 2 * B.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBP]
    simp [Nat.mul_comm]
  have hAsum : (∑ v ∈ P, if v ∈ A then 1 else 0) ≤ A.card := by
    rw [Finset.sum_ite_mem]
    simpa using Finset.card_le_card (Finset.inter_subset_right : P ∩ A ⊆ A)
  have hdeg : (∑ v ∈ P, F.degree v) = 2 * F.edgeFinset.card :=
    F.sum_degrees_support_eq_twice_card_edges
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  rw [hBsum, hdeg] at hsum
  have hp : 0 < P.card := Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hne)
  have hc := forest_edges_support_bound hf
  change F.edgeFinset.card ≤ P.card - 1 at hc
  change 2 * B.card + 2 ≤ A.card
  omega

/-- The requested integer branch bound, with natural subtraction expressing
`max(0, floor((|A|-2)/2))`. -/
theorem branch_count (hf : F.IsAcyclic) (he : ∀ v ∉ A, Even (F.degree v)) :
    (retained F A \ A).card ≤ (A.card - 2) / 2 := by
  by_cases hn : F.support.Nonempty
  · have h := branch_count_of_nonempty hf he hn
    omega
  · have hz : retained F A \ A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hs, ha⟩ := Finset.mem_sdiff.mp hv
      have hd : 3 ≤ F.degree v := ((mem_retained F A v).mp hs).resolve_left ha
      exact hn ⟨v, (F.degree_pos_iff_mem_support v).mp (by omega)⟩
    simp [hz]

/-- The support budget, valid also for zero or one protected label. -/
theorem retained_card_bound (hf : F.IsAcyclic) (he : ∀ v ∉ A, Even (F.degree v)) :
    2 * (retained F A).card ≤ 3 * A.card := by
  have h := branch_count hf he
  have hc := Finset.card_sdiff_add_card_eq_card (protected_subset_retained F A)
  omega

/-- An even finite forest has no physical edges. -/
theorem even_forest_eq_bot (hf : F.IsAcyclic) (he : EvenGraph F) : F = ⊥ := by
  have hn : ¬ F.support.Nonempty := by
    intro hn
    have h := branch_count_of_nonempty (A := ∅) hf (fun v _ => he v) hn
    simp at h
  ext v w
  simp only [bot_adj, iff_false]
  exact fun h => hn ⟨v, w, h⟩

/-- One protected label cannot support any positive forest component. -/
theorem forest_eq_bot_of_protected_card_le_one (hf : F.IsAcyclic)
    (he : ∀ v ∉ A, Even (F.degree v)) (ha : A.card ≤ 1) : F = ⊥ := by
  have hn : ¬ F.support.Nonempty := by
    intro hn
    have h := branch_count_of_nonempty hf he hn
    omega
  ext v w
  simp only [bot_adj, iff_false]
  exact fun h => hn ⟨v, w, h⟩

end SelectiveScaffold
