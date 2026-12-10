import Submission.TokenStore
import Submission.OwnedBankScales

/-!
# Increasing-rank schedules for the far-token insertion driver

A finite source family can be processed in nondecreasing rank without assuming
an order on the source type.  A local step theorem may use only the facts that
all immutable source history belongs to the prescribed family and has rank at
most the current source.  The finite online engine then supplies an actual run,
exact source coverage, and its weighted output bound.

This is scheduling support.  It does not assume or assert a graph decomposition;
the graph-specific local insertion theorem must still be supplied by the caller.
-/

namespace FarSchedule18

open scoped BigOperators

variable {I T K E : Type*}

/-- A source schedule sorted by its natural rank; ties are harmless. -/
noncomputable def schedule (S : Finset I) (rank : I → ℕ) : List I :=
  S.toList.mergeSort (fun a b => decide (rank a ≤ rank b))

@[simp]
lemma mem_schedule (S : Finset I) (rank : I → ℕ) (i : I) :
    i ∈ schedule S rank ↔ i ∈ S := by
  simp [schedule]

lemma schedule_nodup (S : Finset I) (rank : I → ℕ) :
    (schedule S rank).Nodup := by
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList S)

@[simp]
lemma schedule_toFinset [DecidableEq I] (S : Finset I) (rank : I → ℕ) :
    (schedule S rank).toFinset = S := by
  ext i
  simp

@[simp]
lemma schedule_length (S : Finset I) (rank : I → ℕ) :
    (schedule S rank).length = S.card := by
  simp [schedule]

lemma schedule_pairwise (S : Finset I) (rank : I → ℕ) :
    (schedule S rank).Pairwise (fun a b => rank a ≤ rank b) := by
  unfold schedule
  simpa only [decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun a b => decide (rank a ≤ rank b))
      (fun a b c hab hbc => by simp_all only [decide_eq_true_eq]; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) S.toList

lemma prefix_rank_le {S : Finset I} {rank : I → ℕ}
    {pre suffix : List I} {i a : I}
    (heq : schedule S rank = pre ++ i :: suffix) (ha : a ∈ pre) :
    rank a ≤ rank i := by
  have hpair := schedule_pairwise S rank
  rw [heq] at hpair
  exact hpair.rel_of_mem_append ha (by simp)

lemma prefix_mem {S : Finset I} {rank : I → ℕ}
    {pre suffix : List I} {i a : I}
    (heq : schedule S rank = pre ++ i :: suffix) (ha : a ∈ pre) :
    a ∈ S := by
  apply (mem_schedule S rank a).mp
  rw [heq]
  exact List.mem_append_left _ ha

lemma current_mem {S : Finset I} {rank : I → ℕ}
    {pre suffix : List I} {i : I}
    (heq : schedule S rank = pre ++ i :: suffix) : i ∈ S := by
  apply (mem_schedule S rank i).mp
  rw [heq]
  simp

section Engine

variable [DecidableEq T] [DecidableEq I] [DecidableEq K]
  (source : T → I) (key : T → K) (resources : T → Finset E)
  (GoodBatch : Finset T → Prop) (credit : I → ℝ) (τ : ℝ)
  (S : Finset I) (rank : I → ℕ)

/-- The graph-facing driver proves this local statement.  Freshness and degree
charges concern all created tokens, including those already emitted. -/
def CanInsertAtRank : Prop :=
  ∀ (i : I), i ∈ S → ∀ (s : TokenStore.State T),
    TokenStore.Valid source key resources GoodBatch (fun t => credit (source t)) τ s →
    s.created.image source ⊆ S →
    (∀ t ∈ s.created, rank (source t) ≤ rank i) →
    i ∉ s.created.image source →
    ∃ s', TokenStore.Step source key resources GoodBatch
      (fun t => credit (source t)) τ s i s'

/-- Convert the rank-local graph insertion theorem to the exact prefix callback
of the immutable-history online engine. -/
theorem canProcess_schedule
    (hnext : CanInsertAtRank source key resources GoodBatch credit τ S rank) :
    TokenStore.CanProcess source key resources GoodBatch
      (fun t => credit (source t)) τ (schedule S rank) := by
  intro pre i suffix s heq hvalid hsource hfresh
  apply hnext i (current_mem heq) s hvalid
  · rw [hsource]
    intro a ha
    exact prefix_mem heq (List.mem_toFinset.mp ha)
  · intro t ht
    have hmem : source t ∈ pre := by
      apply List.mem_toFinset.mp
      rw [← hsource]
      exact Finset.mem_image_of_mem source ht
    exact prefix_rank_le heq hmem
  · exact hfresh

/-- An actual finite rank-ordered run, with exact source coverage and the online
weighted bound.  No final resource ledger is assumed. -/
theorem exists_rank_run_weighted
    (hcredit : ∀ i ∈ S, 0 ≤ credit i)
    (hnext : CanInsertAtRank source key resources GoodBatch credit τ S rank) :
    ∃ s, TokenStore.Run source key resources GoodBatch
        (fun t => credit (source t)) τ TokenStore.State.empty (schedule S rank) s ∧
      TokenStore.Valid source key resources GoodBatch (fun t => credit (source t)) τ s ∧
      s.created.image source = S ∧ s.created.card = S.card ∧
      (s.emitted.card : ℝ) * τ ≤ ∑ i ∈ S, credit i := by
  obtain ⟨s, hr, hv, hs, hc, hw⟩ := TokenStore.exists_run_weighted
    (source := source) (key := key) (resources := resources) (GoodBatch := GoodBatch)
    (τ := τ) (schedule S rank) (schedule_nodup S rank) credit
    (fun i hi => hcredit i ((mem_schedule S rank i).mp hi))
    (canProcess_schedule source key resources GoodBatch credit τ S rank hnext)
  refine ⟨s, hr, hv, ?_, ?_, ?_⟩
  · simpa using hs
  · simpa using hc
  · simpa using hw

end Engine

/-- Old tokens at smaller creation ranks pay the current-scale batch charge.
It is not necessary that the emitted batch contain a current-rank token. -/
theorem heavy_of_rank_bound (B : Finset T) (source : T → I) (rank : I → ℕ)
    (scale : ℕ → ℝ) (hmono : Monotone scale) (j : ℕ) (τ : ℝ)
    (hscale : 0 < scale j) (hpos : ∀ t ∈ B, 0 < scale (rank (source t)))
    (hold : ∀ t ∈ B, rank (source t) ≤ j)
    (hsize : τ * scale j ≤ (B.card : ℝ)) :
    τ ≤ ∑ t ∈ B, 1 / scale (rank (source t)) := by
  exact TokenStore.heavy_of_reciprocal_bound B (fun t => scale (rank (source t)))
    (scale j) τ hscale hpos (fun t ht => hmono (hold t ht)) hsize

/-- The far driver can use reciprocal squared degree-scale credits. -/
noncomputable def farCredit (j : ℕ) : ℝ := 1 / ((OwnedBankScales.D j : ℝ) ^ 2)

lemma farCredit_pos (j : ℕ) : 0 < farCredit j := by
  unfold farCredit
  have hd : (0 : ℝ) < OwnedBankScales.D j := by exact_mod_cast OwnedBankScales.D_pos j
  positivity

lemma farCredit_nonneg (j : ℕ) : 0 ≤ farCredit j := (farCredit_pos j).le

lemma degreeScale_sq_mono : Monotone (fun j => (OwnedBankScales.D j : ℝ) ^ 2) := by
  intro i j hij
  have hd : (OwnedBankScales.D i : ℝ) ≤ OwnedBankScales.D j := by
    exact_mod_cast OwnedBankScales.D_mono hij
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2

/-- A batch with at least `D j ^ 2` old tokens pays one output under the far
credits, irrespective of the mix of earlier creation ranks. -/
theorem far_batch_heavy (B : Finset T) (source : T → I) (rank : I → ℕ) (j : ℕ)
    (hold : ∀ t ∈ B, rank (source t) ≤ j)
    (hsize : OwnedBankScales.D j ^ 2 ≤ B.card) :
    1 ≤ ∑ t ∈ B, farCredit (rank (source t)) := by
  apply heavy_of_rank_bound B source rank _ degreeScale_sq_mono j 1
  · exact sq_pos_of_pos (by exact_mod_cast OwnedBankScales.D_pos j)
  · intro t ht
    exact sq_pos_of_pos (by exact_mod_cast OwnedBankScales.D_pos (rank (source t)))
  · exact hold
  · simp only [one_mul]
    exact_mod_cast hsize

end FarSchedule18
