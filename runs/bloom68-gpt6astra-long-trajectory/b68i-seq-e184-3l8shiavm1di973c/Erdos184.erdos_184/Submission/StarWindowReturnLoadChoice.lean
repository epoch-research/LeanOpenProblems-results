import Submission.StarWindowReturnLoadCounting

/-!
# A single bounded physical return run from passing original source tests

The actual normal and exceptional target-count tails are used BEFORE choosing
successful histories. A finite union over good anchor receivers has failure
probability at most `|A|*exp(-s)` in each system. Its explicit gate constructs
supported histories passing ALL return-load tests simultaneously. Thus the
frozen family with global physical edge ownership and both Bret load bounds
is produced from the original source tests, not an existence/load field.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReturn
open StarWindowAtom StarWindowSource StarWindowFiniteKernel StarWindowScalar
variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

/-- Ordinary finite union plus positive support, with no conditioning of the
law on a future success event. -/
lemma exists_bounded_history {n : ℕ} (μ : FiniteLaw.Distribution (History V n))
    (A : Finset V) (bound ε : ℝ)
    (htail : ∀ y ∈ A, μ.prob (fun h => bound < (targetCount h y : ℝ)) ≤ ε)
    (hgate : (A.card : ℝ) * ε < 1) :
    ∃ h, 0 < μ.weight h ∧ ∀ y ∈ A, (targetCount h y : ℝ) ≤ bound := by
  have hp : μ.prob (fun h => ∃ y ∈ A, bound < (targetCount h y : ℝ)) < 1 := by
    apply lt_of_le_of_lt (prob_union_le μ A (fun y h => bound < (targetCount h y : ℝ)))
    have hs : (∑ y ∈ A, μ.prob (fun h => bound < (targetCount h y : ℝ))) ≤ (A.card : ℝ) * ε := by
      calc _ ≤ ∑ _y ∈ A, ε := Finset.sum_le_sum htail
           _ = _ := by simp
    exact hs.trans_lt hgate
  obtain ⟨h, hh, hg⟩ := exists_positive_outside μ _ hp
  exact ⟨h, hh, fun y hy => le_of_not_gt (fun hbad => hg ⟨y, hy, hbad⟩)⟩

namespace Assembly
variable (G : SimpleGraph V) (A S X : Finset V) (home : V → Option H)
variable (B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home))
variable (hhost : ∀ v ∈ S, ∃ j, home v = some j) (fallback : V)

lemma normal_target_tail (hSA : S ⊆ A) {p t s : ℝ} (y : V)
    (hsource : normalSelectedLoad G A X S home y ≤ 2 * (p * t) + (t / 32) * s) :
    (historyLaw (normalKernel G A S X home B fallback) (Roster.size (normal G A S X home B))).prob
      (fun h => Bret p t s < (targetCount h y : ℝ)) ≤ Real.exp (-s) := by
  let D := normal G A S X home B
  have hkind : ∀ a ∈ D, kind G S X home a.val = .normal := fun _ ha => normal_kind G A S X home B ha
  have hports : ∀ i, Roster.origin D i ∉ X := by
    intro i
    exact (constructed_normal_ports G S X home B (Roster.enumeration D i).1.val.property
      (hkind _ (Roster.enumeration D i).1.property) (Roster.enumeration D i).2).1
  have hgood : ∀ i, ¬StarWindowBernoulli.bad (externalAnchors G A home (Roster.origin D i)).card
      (selectedCount S (externalAnchors G A home (Roster.origin D i))) := by
    intro i
    exact normal_good G A S X home B (Roster.enumeration D i).1.property (Roster.enumeration D i).2
  have hc := Roster.row_count D _ (normal_roster_rows G A S X home B D hSA hkind)
  have ht := normal_schedule_Bret_tail G A X S home (Roster.origin D) (Roster.otherPort D)
    (Roster.firstEndpoint D) fallback hports hgood hc y s hsource
  simp_rw [targetCount_eq_partialSum]
  convert ht using 1 <;> congr!

lemma exceptional_target_tail (hSA : S ⊆ A) {p t s : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (j : H) (y : V) (hy : home y = some j)
    (hsource : exceptionalSelectedLoad G A X S home j y ≤ 2 * (p * t) + (t / 32) * s) :
    (historyLaw (exceptionalKernel G A S X home B hhost fallback) (Roster.size (exceptional G A S X home B))).prob
      (fun h => Bret p t s < (targetCount h y : ℝ)) ≤ Real.exp (-s) := by
  let D := exceptional G A S X home B
  let src : D → H := fun a => sourceHost G S X home B hhost a.val
  let host : Fin (Roster.size D) → H := fun i => src (Roster.enumeration D i).1
  have hkind : ∀ a ∈ D, kind G S X home a.val = .exceptional := fun _ ha => exceptional_kind G A S X home B ha
  have hsrc : ∀ a : D, home (a.val.val.source false) = some (src a) := fun a => sourceHost_eq G S X home B hhost a.val
  have hports : ∀ i, Roster.origin D i ∈ X := by
    intro i
    exact ((exceptional_geometry G S X home (hkind _ (Roster.enumeration D i).1.property)).2 (Roster.enumeration D i).2).1
  have hcross : ∀ i, home (Roster.origin D i) ≠ some (host i) := by
    intro i
    let e := Roster.enumeration D i
    have hx := ((exceptional_geometry G S X home (hkind _ e.1.property)).2 e.2).2
    have he : home (e.1.val.val.source e.2) = some (src e.1) := by
      rw [exceptional_sources_same G S home X (hkind _ e.1.property) e.2]
      exact hsrc e.1
    exact he ▸ hx
  have hgood : ∀ i, ¬StarWindowBernoulli.bad (exceptionalRow G A home (host i) (Roster.origin D i)).card
      (selectedCount S (exceptionalRow G A home (host i) (Roster.origin D i))) := by
    intro i
    exact exceptional_good G A S X home B hhost (Roster.enumeration D i).1.property (Roster.enumeration D i).2
  have hc := exceptional_roster_count G A S home X B D src hSA hkind hsrc
  have htail := exceptional_schedule_Bret_tail G A X S home hp ht host (Roster.origin D)
    (Roster.firstEndpoint D) fallback hports hcross hgood hc j y hy s hs hsource
  simp_rw [targetCount_eq_partialSum]
  convert htail using 1 <;> congr!

/-- The two simultaneous Bret load witnesses are CONSTRUCTED from the actual
laws. The union uses receivers, not histories, lists, requests, or colors. -/
theorem exists_bounded_run (hSA : S ⊆ A) (hAhost : ∀ y ∈ A, ∃ j, home y = some j)
    {p t s : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hN : ∀ y ∈ A, normalSelectedLoad G A X S home y ≤ 2 * (p * t) + (t / 32) * s)
    (hX : ∀ j y, y ∈ A → home y = some j → exceptionalSelectedLoad G A X S home j y ≤ 2 * (p * t) + (t / 32) * s)
    (hgate : (A.card : ℝ) * Real.exp (-s) < 1) :
    ∃ R : Run G A S X home B hhost fallback,
      (∀ y ∈ A, (targetCount R.normalHistory y : ℝ) ≤ Bret p t s) ∧
      (∀ y ∈ A, (targetCount R.exceptionalHistory y : ℝ) ≤ Bret p t s) := by
  obtain ⟨hNrun, hNpos, hNload⟩ := exists_bounded_history
    (historyLaw (normalKernel G A S X home B fallback) (Roster.size (normal G A S X home B))) A
    (Bret p t s) (Real.exp (-s)) (fun y hy => normal_target_tail G A S X home B fallback hSA y (hN y hy)) hgate
  obtain ⟨hXrun, hXpos, hXload⟩ := exists_bounded_history
    (historyLaw (exceptionalKernel G A S X home B hhost fallback) (Roster.size (exceptional G A S X home B))) A
    (Bret p t s) (Real.exp (-s)) (by
      intro y hy
      obtain ⟨j, hj⟩ := hAhost y hy
      exact exceptional_target_tail G A S X home B hhost fallback hSA hp ht hs j y hj (hX j y hy hj)) hgate
  exact ⟨⟨hNrun, hNpos, hXrun, hXpos⟩, hNload, hXload⟩

/-- Actual globally edge-owned frozen family, with its two complete returned
endpoint count bounds. This does not assemble reservoir/host connectors. -/
theorem exists_bounded_physical_run (hXA : Disjoint X A) (hSA : S ⊆ A)
    (hAhost : ∀ y ∈ A, ∃ j, home y = some j)
    {p t s : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hN : ∀ y ∈ A, normalSelectedLoad G A X S home y ≤ 2 * (p * t) + (t / 32) * s)
    (hX : ∀ j y, y ∈ A → home y = some j → exceptionalSelectedLoad G A X S home j y ≤ 2 * (p * t) + (t / 32) * s)
    (hgate : (A.card : ℝ) * Real.exp (-s) < 1) :
    ∃ R : Run G A S X home B hhost fallback,
      Geometry G A S X home B (R.frozen hXA hSA) ∧ (R.frozen hXA hSA).Fresh ∧
      (∀ y ∈ A, ((R.frozen hXA hSA).returnedCount (R.frozen hXA hSA).sharedList y : ℝ) ≤ Bret p t s) ∧
      (∀ y ∈ A, ((R.frozen hXA hSA).returnedCount (R.frozen hXA hSA).exceptionalList y : ℝ) ≤ Bret p t s) := by
  obtain ⟨R, hNload, hXload⟩ := exists_bounded_run G A S X home B hhost fallback hSA hAhost hp ht hs hN hX hgate
  refine ⟨R, R.frozen_geometry hXA hSA, R.frozen_fresh hXA hSA, ?_, ?_⟩
  · intro y hy
    exact (show ((R.frozen hXA hSA).returnedCount (R.frozen hXA hSA).sharedList y : ℝ) ≤ targetCount R.normalHistory y by
      exact_mod_cast R.normal_returned_count hXA hSA y).trans (hNload y hy)
  · intro y hy
    exact (show ((R.frozen hXA hSA).returnedCount (R.frozen hXA hSA).exceptionalList y : ℝ) ≤ targetCount R.exceptionalHistory y by
      exact_mod_cast R.exceptional_returned_count hXA hSA y).trans (hXload y hy)
end Assembly
end StarWindowReturn
