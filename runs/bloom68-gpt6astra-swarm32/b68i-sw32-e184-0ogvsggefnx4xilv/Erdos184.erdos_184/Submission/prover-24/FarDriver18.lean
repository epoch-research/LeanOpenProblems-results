import Submission.FarSchedule18
import Submission.FarFresh18
import Submission.FarPathData18
import Submission.TokenGraphStep

/-!
# Actual rank-ordered far-token insertion

The source/bank certificate `Bounds` gives genuine fresh lists at every step.
The occupied-key search is the proved `TokenGraphStep.exists_step`, whose
outputs are actual simple original cycles.  The rank schedule and immutable
history then give a finite run with exact source coverage and the original
far credit `1 / (4096 * D_j^2)`, at charge `1/128` per emitted cycle.

No clearing oracle, final decomposition premise, or global terminal/internal
role separation is assumed.  Source pairing and the final grouped cleanup are
separate interfaces; this module supplies the actual insertion driver between
them.
-/

namespace FarInsertion18

open SimpleGraph
open scoped BigOperators

/-- Original far-stage credit, kept separate from the generic schedule's example. -/
noncomputable def insertionCredit (j : ℕ) : ℝ :=
  1 / (4096 * (OwnedBankScales.D j : ℝ) ^ 2)

lemma insertionCredit_pos (j : ℕ) : 0 < insertionCredit j := by
  unfold insertionCredit
  exact one_div_pos.mpr (mul_pos (by norm_num)
    (sq_pos_of_pos (by exact_mod_cast OwnedBankScales.D_pos j)))

lemma insertionCredit_nonneg (j : ℕ) : 0 ≤ insertionCredit j :=
  (insertionCredit_pos j).le

lemma insertionCredit_antitone : Antitone insertionCredit := by
  intro i j hij
  apply one_div_le_one_div_of_le
  · exact mul_pos (by norm_num)
      (sq_pos_of_pos (by exact_mod_cast OwnedBankScales.D_pos i))
  · exact mul_le_mul_of_nonneg_left (FarSchedule18.degreeScale_sq_mono hij) (by norm_num)

/-- The inflated search threshold exactly pays the original online charge. -/
lemma extraction_credit_eq (j : ℕ) :
    ((32 * OwnedBankScales.D j ^ 2 : ℕ) : ℝ) * insertionCredit j = 1 / 128 := by
  have hd : (OwnedBankScales.D j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (OwnedBankScales.D_pos j))
  simp only [insertionCredit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

lemma extraction_threshold_ge_three (j : ℕ) :
    3 ≤ 32 * OwnedBankScales.D j ^ 2 := by
  have h := pow_pos (OwnedBankScales.D_pos j) 2
  omega

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace SourceData

/-- Creation rank is the original rank of the source center. -/
def creationRank (D : SourceData G I) (rank : V → ℕ) (i : I) : ℕ := rank (D.center i)

/-- Per-source credits are immutable throughout the run. -/
noncomputable def sourceCredit (D : SourceData G I) (rank : V → ℕ) (i : I) : ℝ :=
  insertionCredit (D.creationRank rank i)

end SourceData

/-- One genuine insertion/emission step. The only rank premise concerns the
whole created history; emitted resources are never recycled. -/
theorem exists_insertion_step [DecidableEq I] {D : SourceData G I} {rank : V → ℕ}
    (hD : Bounds D rank) (s : TokenStore.State (Config D))
    (hstate : TokenStore.Valid Config.source Config.key Config.resources D.actualGoodBatch
      (fun q => D.sourceCredit rank q.source) (1 / 128) s)
    {i : I} (hi : i ∈ D.sourceIds)
    (hrank : ∀ q ∈ s.created, D.creationRank rank q.source ≤ D.creationRank rank i)
    (hfresh : i ∉ s.created.image Config.source) :
    ∃ s', TokenStore.Step Config.source Config.key Config.resources D.actualGoodBatch
      (fun q => D.sourceCredit rank q.source) (1 / 128) s i s' := by
  classical
  obtain ⟨L⟩ := exists_candidates hD s.created hstate.source_injective hi
  let j := D.creationRank rank i
  let M := 32 * OwnedBankScales.D j ^ 2
  have hM : 3 ≤ M := extraction_threshold_ge_three j
  have hA : 64 * M ≤ L.A.card := by
    rw [L.A_card]
    dsimp [M, j, SourceData.creationRank]
    omega
  have hB : 64 * M ≤ L.B.card := by
    rw [L.B_card]
    dsimp [M, j, SourceData.creationRank]
    omega
  have hfreq : ∀ v, (s.stored.filter (fun q => v ∈ D.pathData.labels q)).card ≤ M := by
    intro v
    have hsub : s.stored.filter (fun q => v ∈ q.labels) ⊆
        s.created.filter (fun q => v ∈ q.labels) := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨hstate.stored_subset_created (Finset.mem_filter.mp hq).1,
        (Finset.mem_filter.mp hq).2⟩
    have hb := hD.created_label_count_le s.created hstate.source_injective hrank v
    rw [D.pathData_labels]
    exact (Finset.card_le_card hsub).trans (hb.trans (by dsimp [M, j]; omega))
  have hweight : ∀ q ∈ s.stored, insertionCredit j ≤ D.sourceCredit rank q.source := by
    intro q hq
    exact insertionCredit_antitone (hrank q (hstate.stored_subset_created hq))
  have hcharge : (1 / 128 : ℝ) ≤ (M : ℝ) * insertionCredit j := by
    exact (extraction_credit_eq j).ge
  apply TokenGraphStep.exists_step D.pathData (by omega) (by omega)
    Config.source (fun q => D.sourceCredit rank q.source) (1 / 128) s hstate i hfresh
    L.A L.B M hM hA hB hfreq (insertionCredit j) (insertionCredit_nonneg j) hweight hcharge
  intro a ha b hb hab
  refine ⟨L.toConfig ha hb hab, rfl, rfl, ?_⟩
  intro old hold
  exact (L.toConfig_resources_disjoint_history hfresh ha hb hab).mono_right
    (Finset.subset_biUnion_of_mem Config.resources hold)

/-- The source-rank-local callback is discharged by the actual graph step. -/
theorem canInsertAtRank [DecidableEq I] {D : SourceData G I} {rank : V → ℕ}
    (hD : Bounds D rank) :
    FarSchedule18.CanInsertAtRank Config.source Config.key Config.resources D.actualGoodBatch
      (D.sourceCredit rank) (1 / 128) D.sourceIds (D.creationRank rank) := by
  intro i hi s hstate _hcoverage hrank hfresh
  exact exists_insertion_step hD s hstate hi hrank hfresh

/-- Main far insertion driver: a real finite run, with all sources processed
exactly once, intrinsic simple-cycle batches, and the original weighted bill. -/
theorem exists_insertion_run [DecidableEq I] {D : SourceData G I} {rank : V → ℕ}
    (hD : Bounds D rank) :
    ∃ s, TokenStore.Run Config.source Config.key Config.resources D.actualGoodBatch
        (fun q => D.sourceCredit rank q.source) (1 / 128) TokenStore.State.empty
        (FarSchedule18.schedule D.sourceIds (D.creationRank rank)) s ∧
      TokenStore.Valid Config.source Config.key Config.resources D.actualGoodBatch
        (fun q => D.sourceCredit rank q.source) (1 / 128) s ∧
      s.created.image Config.source = D.sourceIds ∧
      s.created.card = D.sourceIds.card ∧
      (s.emitted.card : ℝ) * (1 / 128) ≤ ∑ i ∈ D.sourceIds, D.sourceCredit rank i := by
  classical
  exact FarSchedule18.exists_rank_run_weighted Config.source Config.key Config.resources
    D.actualGoodBatch (D.sourceCredit rank) (1 / 128) D.sourceIds (D.creationRank rank)
    (fun i _ => insertionCredit_nonneg _) (canInsertAtRank hD)

end FarInsertion18
