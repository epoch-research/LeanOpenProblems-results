import Submission.RotationClosure

/-!
# Helper-rank weighted first-change closure

The deterministic counting step of BS §6.1 and the independent volume/profile
 audit §3.1. Each used helper has its own actual incidence rank. No uniform
maximum rank is used. The original attachments are allowed to change: the
reachable closure below is the one proved by `Dynamics.closure` using first
change, not an assumed endpoint-balance certificate.
-/

open scoped BigOperators

namespace RotationClosure

variable {T U : Type*} [DecidableEq T] [DecidableEq U]

namespace AttachmentSystem

/-- A genuine used connector has two distinct input neighbors. This is why
rank-zero and rank-one helpers need no weight restriction. -/
theorem helperDegree_ge_two {D : AttachmentSystem T U} (hpair : D.PairComplete)
    {v : U} (hv : v ∈ D.used) : 2 ≤ D.helperDegree v := by
  have h := Finset.card_le_card (D.original_subset_helperNeighbors hv)
  rwa [hpair v hv] at h

end AttachmentSystem

namespace Closure

variable {D : AttachmentSystem T U} {e : T} {R : Finset T}

/-- Apply the attachment count at this helper's own rank, not a global bound. -/
theorem helper_rank_bound (h : Closure D e R) (hpair : D.PairComplete)
    {v : U} (hv : v ∈ D.used) :
    (D.neighborsIn R v).card ≤ (D.helperDegree v - 1) * D.attachmentCount R v := by
  rw [h.neighborsIn_eq_inter]
  apply card_inter_le_mul (D.original_subset_helperNeighbors hv) (hpair v hv)
    (le_refl _) ?_ (AttachmentSystem.helperDegree_ge_two hpair hv)
  rintro ⟨t, ht⟩
  obtain ⟨htN, htR⟩ := Finset.mem_inter.mp ht
  exact h.original_hit v hv ⟨t, htR, (D.mem_helperNeighbors.mp htN).2⟩

/-- One used helper contributes at most its original attachment count to the
weighted load on the closure. The rank constraint is needed only at rank ≥ 2. -/
theorem weighted_helper_rank_bound (h : Closure D e R) (hpair : D.PairComplete)
    (w : U → ℝ) {v : U} (hv : v ∈ D.used) (hw : 0 ≤ w v)
    (hcap : 2 ≤ D.helperDegree v → ((D.helperDegree v : ℝ) - 1) * w v ≤ 1) :
    ((D.neighborsIn R v).card : ℝ) * w v ≤ D.attachmentCount R v := by
  have hr := AttachmentSystem.helperDegree_ge_two hpair hv
  have hc : ((D.neighborsIn R v).card : ℝ) ≤
      ((D.helperDegree v : ℝ) - 1) * (D.attachmentCount R v : ℝ) := by
    have hn := h.helper_rank_bound hpair hv
    have hcast : ((D.neighborsIn R v).card : ℝ) ≤
        ((D.helperDegree v - 1 : ℕ) : ℝ) * (D.attachmentCount R v : ℝ) := by
      exact_mod_cast hn
    simpa only [Nat.cast_sub (by omega : 1 ≤ D.helperDegree v), Nat.cast_one] using hcast
  calc
    ((D.neighborsIn R v).card : ℝ) * w v ≤
        (((D.helperDegree v : ℝ) - 1) * (D.attachmentCount R v : ℝ)) * w v :=
      mul_le_mul_of_nonneg_right hc hw
    _ = (((D.helperDegree v : ℝ) - 1) * w v) * (D.attachmentCount R v : ℝ) := by ring
    _ ≤ 1 * (D.attachmentCount R v : ℝ) :=
      mul_le_mul_of_nonneg_right (hcap hr) (Nat.cast_nonneg _)
    _ = _ := one_mul _

/-- Rank-free first-change count: total weighted used-neighbor load is at
most `|R| - 1`. This retains the one-unit defect responsible for strictness. -/
theorem rank_weighted_sum_le (h : Closure D e R) (hpair : D.PairComplete)
    (w : U → ℝ) (hw : ∀ v ∈ D.used, 0 ≤ w v)
    (hcap : ∀ v ∈ D.used, 2 ≤ D.helperDegree v →
      ((D.helperDegree v : ℝ) - 1) * w v ≤ 1) :
    ∑ t ∈ R, D.weightedUsedDegree w t ≤ (R.card : ℝ) - 1 := by
  rw [D.sum_weightedUsedDegree_eq]
  calc
    ∑ v ∈ D.used, ((D.neighborsIn R v).card : ℝ) * w v ≤
        ∑ v ∈ D.used, (D.attachmentCount R v : ℝ) :=
      Finset.sum_le_sum fun v hv => h.weighted_helper_rank_bound hpair w hv (hw v hv) (hcap v hv)
    _ = ((R.card - 1 : ℕ) : ℝ) := by exact_mod_cast h.sum_attachmentCount
    _ = (R.card : ℝ) - 1 := by
      rw [Nat.cast_sub (Finset.card_pos.mpr ⟨e, h.root_mem⟩), Nat.cast_one]

/-- A closure always has a terminal of weighted load strictly below one,
including the case where the used set is empty or every used weight is zero. -/
theorem exists_rank_weighted_lt_one (h : Closure D e R) (hpair : D.PairComplete)
    (w : U → ℝ) (hw : ∀ v ∈ D.used, 0 ≤ w v)
    (hcap : ∀ v ∈ D.used, 2 ≤ D.helperDegree v →
      ((D.helperDegree v : ℝ) - 1) * w v ≤ 1) :
    ∃ t ∈ R, D.weightedUsedDegree w t < 1 := by
  have hs := h.rank_weighted_sum_le hpair w hw hcap
  have hlt : ∑ t ∈ R, D.weightedUsedDegree w t < ∑ _t ∈ R, (1 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  exact Finset.exists_lt_of_sum_lt hlt

end Closure

namespace Dynamics

variable {D : AttachmentSystem T U} {S : Type*}

/-- The low-load terminal is the moving endpoint of a genuinely reachable
state. No freezing of attachments or one-step improvement is assumed. -/
theorem exists_reachable_rank_weighted_lt_one (Q : Dynamics D S)
    (hpair : D.PairComplete) (w : U → ℝ) (hw : ∀ v ∈ D.used, 0 ≤ w v)
    (hcap : ∀ v ∈ D.used, 2 ≤ D.helperDegree v →
      ((D.helperDegree v : ℝ) - 1) * w v ≤ 1) :
    ∃ s, Relation.ReflTransGen Q.step Q.initial s ∧
      D.weightedUsedDegree w (Q.moving s) < 1 := by
  obtain ⟨t, ht, hlow⟩ := Q.closure.exists_rank_weighted_lt_one hpair w hw hcap
  obtain ⟨s, hs, hst⟩ := Q.mem_reachableEndpoints.mp ht
  exact ⟨s, hs, by simpa only [hst] using hlow⟩

end Dynamics

end RotationClosure
