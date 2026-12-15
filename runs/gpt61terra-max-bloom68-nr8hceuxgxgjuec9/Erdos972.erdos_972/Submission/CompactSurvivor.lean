import Submission.ClosedSlopes

/-!
# Fixed-cutoff compact survivor criterion

This file proves an exact compactness reduction for a possible counterexample.
The compact set and the cutoff must be fixed before the horizon varies. The
finite-stage feasibility hypothesis is not established here.
-/

noncomputable section

namespace Erdos972.CompactSurvivor

open Erdos972.ClosedSlopes

/-- The union of prime windows whose input lies between `N` and `H`. -/
def stageWindows (N H : ℕ) : Set ℝ :=
  ⋃ p : ℕ, ⋃ _hp : p.Prime, ⋃ _hn : N < p, ⋃ _hh : p ≤ H,
    ⋃ q : ℕ, ⋃ _hq : q.Prime,
      Set.Ioo ((q : ℝ) / p) (((q : ℝ) + 1) / p)

/-- The closed set of slopes surviving one finite horizon. -/
def stageClosed (N H : ℕ) : Set ℝ := (stageWindows N H)ᶜ

theorem stageWindows_isOpen (N H : ℕ) : IsOpen (stageWindows N H) := by
  unfold stageWindows
  exact isOpen_iUnion fun p => isOpen_iUnion fun _hp => isOpen_iUnion fun _hn =>
    isOpen_iUnion fun _hh => isOpen_iUnion fun q => isOpen_iUnion fun _hq => isOpen_Ioo

theorem stageClosed_isClosed (N H : ℕ) : IsClosed (stageClosed N H) :=
  (stageWindows_isOpen N H).isClosed_compl

theorem mem_stageWindows_iff (N H : ℕ) (α : ℝ) :
    α ∈ stageWindows N H ↔ ∃ p q : ℕ, p.Prime ∧ N < p ∧ p ≤ H ∧ q.Prime ∧
      (q : ℝ) / p < α ∧ α < ((q : ℝ) + 1) / p := by
  simp only [stageWindows, Set.mem_iUnion, Set.mem_Ioo]
  constructor
  · rintro ⟨p, hp, hn, hh, q, hq, hlo, hhi⟩
    exact ⟨p, q, hp, hn, hh, hq, hlo, hhi⟩
  · rintro ⟨p, q, hp, hn, hh, hq, hlo, hhi⟩
    exact ⟨p, hp, hn, hh, q, hq, hlo, hhi⟩

theorem stageWindows_mono (N : ℕ) {H H' : ℕ} (h : H ≤ H') :
    stageWindows N H ⊆ stageWindows N H' := by
  intro α hα
  obtain ⟨p, q, hp, hn, hh, hq, hlo, hhi⟩ := (mem_stageWindows_iff N H α).1 hα
  exact (mem_stageWindows_iff N H' α).2 ⟨p, q, hp, hn, hh.trans h, hq, hlo, hhi⟩

theorem stageClosed_antitone (N : ℕ) {H H' : ℕ} (h : H ≤ H') :
    stageClosed N H' ⊆ stageClosed N H :=
  Set.compl_subset_compl.mpr (stageWindows_mono N h)

theorem mem_closedSlopes_iff_all_stages (N : ℕ) (α : ℝ) :
    α ∈ closedSlopes N ↔ ∀ H, α ∈ stageClosed N H := by
  constructor
  · intro hα H hstage
    obtain ⟨p, q, hp, hn, hh, hq, hlo, hhi⟩ := (mem_stageWindows_iff N H α).1 hstage
    exact hα ((mem_primeWindows_iff N α).2 ⟨p, q, hp, hn, hq, hlo, hhi⟩)
  · intro hall hwindow
    obtain ⟨p, q, hp, hn, hq, hlo, hhi⟩ := (mem_primeWindows_iff N α).1 hwindow
    exact (hall p) ((mem_stageWindows_iff N p α).2 ⟨p, q, hp, hn, le_rfl, hq, hlo, hhi⟩)

/-- Fixed-compact-set feasibility at every finite horizon is equivalent to
one slope surviving all horizons. -/
theorem compact_stage_criterion (K : Set ℝ) (hK : IsCompact K) (N : ℕ) :
    (K ∩ closedSlopes N).Nonempty ↔ ∀ H, (K ∩ stageClosed N H).Nonempty := by
  constructor
  · rintro ⟨α, hαK, hαclosed⟩ H
    exact ⟨α, hαK, (mem_closedSlopes_iff_all_stages N α).1 hαclosed H⟩
  · intro hall
    let t : ℕ → Set ℝ := fun H => K ∩ stageClosed N H
    have htd : ∀ H, t (H + 1) ⊆ t H := by
      intro H α hα
      exact ⟨hα.1, stageClosed_antitone N (Nat.le_succ H) hα.2⟩
    have ht0 : IsCompact (t 0) := hK.inter_right (stageClosed_isClosed N 0)
    have htcl : ∀ H, IsClosed (t H) :=
      fun H => hK.isClosed.inter (stageClosed_isClosed N H)
    obtain ⟨α, hα⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd hall ht0 htcl
    have ht : ∀ H, α ∈ t H := Set.mem_iInter.1 hα
    refine ⟨α, (ht 0).1, (mem_closedSlopes_iff_all_stages N α).2 ?_⟩
    exact fun H => (ht H).2

/-- A counterexample exists exactly when a fixed cutoff and a fixed compact
set of irrational admissible slopes survive every finite horizon. -/
theorem neg_iff_fixed_compact_survivors :
    (¬ ∀ α : ℝ, 1 < α → Irrational α → (primeSet α).Infinite) ↔
      ∃ (N : ℕ) (K : Set ℝ), IsCompact K ∧
        (∀ α ∈ K, 1 < α ∧ Irrational α) ∧
        ∀ H, (K ∩ stageClosed N H).Nonempty := by
  rw [neg_iff_irrational_closedSlopes]
  constructor
  · rintro ⟨N, α, ha, hi, hc⟩
    refine ⟨N, {α}, isCompact_singleton, ?_, ?_⟩
    · intro x hx
      have : x = α := Set.mem_singleton_iff.1 hx
      subst x
      exact ⟨ha, hi⟩
    · exact (compact_stage_criterion {α} isCompact_singleton N).1 ⟨α, by simp, hc⟩
  · rintro ⟨N, K, hK, hvalid, hall⟩
    obtain ⟨α, hαK, hαc⟩ := (compact_stage_criterion K hK N).2 hall
    obtain ⟨ha, hi⟩ := hvalid α hαK
    exact ⟨N, α, ha, hi, hαc⟩


/-- The original statement is also equivalent to a finite-horizon uniform
cover on each fixed compact set of irrational slopes. The horizon may depend
on the compact set and cutoff, but not on an individual slope in that set. -/
theorem target_iff_uniform_compact_horizon :
    (∀ α : ℝ, 1 < α → Irrational α → (primeSet α).Infinite) ↔
      ∀ (K : Set ℝ), IsCompact K → (∀ α ∈ K, 1 < α ∧ Irrational α) →
        ∀ N, ∃ H, K ⊆ stageWindows N H := by
  classical
  constructor
  · intro h K hK hvalid N
    by_contra hno
    have hall : ∀ H, (K ∩ stageClosed N H).Nonempty := by
      intro H
      have hnot : ¬ K ⊆ stageWindows N H := by
        intro hc
        exact hno ⟨H, hc⟩
      obtain ⟨α, hαK, hαnot⟩ := Set.not_subset.1 hnot
      exact ⟨α, hαK, hαnot⟩
    exact ((neg_iff_fixed_compact_survivors).2 ⟨N, K, hK, hvalid, hall⟩) h
  · intro h
    by_contra hno
    obtain ⟨N, K, hK, hvalid, hall⟩ := (neg_iff_fixed_compact_survivors).1 hno
    obtain ⟨H, hcover⟩ := h K hK hvalid N
    obtain ⟨α, hαK, hαc⟩ := hall H
    exact hαc (hcover hαK)


#print axioms compact_stage_criterion
#print axioms neg_iff_fixed_compact_survivors
#print axioms target_iff_uniform_compact_horizon
assert_no_sorry Erdos972.CompactSurvivor.compact_stage_criterion
assert_no_sorry Erdos972.CompactSurvivor.neg_iff_fixed_compact_survivors
assert_no_sorry Erdos972.CompactSurvivor.target_iff_uniform_compact_horizon

end Erdos972.CompactSurvivor
