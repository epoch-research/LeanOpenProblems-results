import Submission.Greedy

/-!
# Complement slack form of `E571Greedy.BalancedDensity`

This generic lemma translates the exact incident-edge API into the
induced-complement slack used in the proposed subdivision argument. It does
not construct the subdivision graph or prove preservation of balance.
-/

open Finset
open scoped Classical

namespace E571UniversalOrbitSlack

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges whose two endpoints belong to `A`. -/
noncomputable def internalEdges (T : SimpleGraph V) (A : Finset V) : Finset (Sym2 V) :=
  T.edgeFinset.filter (fun e => e ∈ A.sym2)

/-- Integral version of `b |X| - a e(R ∪ X)`, where `R = Uᶜ`. -/
noncomputable def slack (T : SimpleGraph V) (U X : Finset V) : ℤ :=
  (T.edgeFinset.card : ℤ) * X.card - (U.card : ℤ) * (internalEdges T (Uᶜ ∪ X)).card

/-- Incident edges of `U \ X` and edges wholly in its complement partition
all graph edges, with no independence or connectedness hypothesis. -/
theorem incident_plus_internal (T : SimpleGraph V) (U X : Finset V) :
    (E571Greedy.incidentEdges T (U \ X)).card +
      (internalEdges T (Uᶜ ∪ X)).card = T.edgeFinset.card := by
  classical
  have hc : (U \ X)ᶜ = Uᶜ ∪ X := by
    ext v
    simp only [mem_compl, mem_sdiff, mem_union]
    tauto
  simp only [E571Greedy.incidentEdges, hc, internalEdges]
  simpa only [not_not] using
    (Finset.card_filter_add_card_filter_not (s := T.edgeFinset)
      (fun e => e ∉ (Uᶜ ∪ X).sym2))

/-- For complementary nonroot choices, slack is precisely the difference
between the two sides of the incident-edge balance inequality. -/
theorem slack_eq_incident_difference (T : SimpleGraph V) (U X : Finset V) (hX : X ⊆ U) :
    slack T U X =
      (U.card : ℤ) * (E571Greedy.incidentEdges T (U \ X)).card -
        (T.edgeFinset.card : ℤ) * (U \ X).card := by
  have hcard : (U \ X).card + X.card = U.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hX]
    have hle := Finset.card_le_card hX
    omega
  have hE : ((E571Greedy.incidentEdges T (U \ X)).card : ℤ) +
      (internalEdges T (Uᶜ ∪ X)).card = T.edgeFinset.card := by
    exact_mod_cast incident_plus_internal T U X
  have hV : ((U \ X).card : ℤ) + X.card = U.card := by exact_mod_cast hcard
  have hEmul := congrArg (fun t : ℤ => t * (U.card : ℤ)) hE
  have hVmul := congrArg (fun t : ℤ => t * (T.edgeFinset.card : ℤ)) hV
  dsimp [slack]
  nlinarith

/-- Exact equivalence to the project's rooted-balance predicate. -/
theorem balanced_iff_slack_nonneg (T : SimpleGraph V) (U : Finset V) :
    E571Greedy.BalancedDensity T U ↔ ∀ X ⊆ U, 0 ≤ slack T U X := by
  classical
  constructor
  · intro hbal X hX
    have h := hbal (U \ X) Finset.sdiff_subset
    rw [slack_eq_incident_difference T U X hX]
    have hZ : (T.edgeFinset.card : ℤ) * (U \ X).card ≤
        (U.card : ℤ) * (E571Greedy.incidentEdges T (U \ X)).card := by
      exact_mod_cast h
    linarith
  · intro hsl S hS
    let X := U \ S
    have hX : X ⊆ U := Finset.sdiff_subset
    have hrev : U \ X = S := by
      ext v
      simp only [X, Finset.mem_sdiff]
      constructor
      · rintro ⟨hv, hnot⟩
        by_contra hnv
        exact hnot ⟨hv, hnv⟩
      · intro hv
        exact ⟨hS hv, fun hh => hh.2 hv⟩
    have h := hsl X hX
    rw [slack_eq_incident_difference T U X hX, hrev] at h
    have hZ : (T.edgeFinset.card : ℤ) * S.card ≤
        (U.card : ℤ) * (E571Greedy.incidentEdges T S).card := by linarith
    exact_mod_cast hZ

omit [Fintype V] in
/-- An elementary complementary-set fact used for strict balance. -/
theorem diff_diff_eq (U X : Finset V) (hX : X ⊆ U) : U \ (U \ X) = X := by
  ext v
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hv, hnot⟩
    by_contra hnv
    exact hnot ⟨hv, hnv⟩
  · intro hv
    exact ⟨hX hv, fun hh => hh.2 hv⟩

omit [Fintype V] in
/-- Complementation inside `U` exchanges nonempty proper subsets. -/
theorem diff_nonempty_ne (U X : Finset V) (hX : X ⊆ U)
    (hne : X.Nonempty) (hproper : X ≠ U) : (U \ X).Nonempty ∧ U \ X ≠ U := by
  constructor
  · apply Finset.sdiff_nonempty.mpr
    intro hUX
    exact hproper (Finset.Subset.antisymm hX hUX)
  · intro heq
    obtain ⟨x, hx⟩ := hne
    have hxU : x ∈ U := hX hx
    have hxDiff : x ∈ U \ X := by rw [heq]; exact hxU
    exact (Finset.mem_sdiff.mp hxDiff).2 hx

/-- Strict balance, in the standard nonempty proper nonroot-subset sense. -/
noncomputable def StrictBalanced (T : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ S ⊆ U, S.Nonempty → S ≠ U →
    T.edgeFinset.card * S.card < U.card * (E571Greedy.incidentEdges T S).card

/-- Strict balance is positivity of slack on precisely the nonempty proper
old-nonroot selections. The endpoint slacks are intentionally excluded. -/
theorem strict_balanced_iff_slack_pos (T : SimpleGraph V) (U : Finset V) :
    StrictBalanced T U ↔ ∀ X ⊆ U, X.Nonempty → X ≠ U → 0 < slack T U X := by
  classical
  constructor
  · intro hbal X hX hn hp
    obtain ⟨hsn, hsp⟩ := diff_nonempty_ne U X hX hn hp
    have h := hbal (U \ X) Finset.sdiff_subset hsn hsp
    rw [slack_eq_incident_difference T U X hX]
    have hZ : (T.edgeFinset.card : ℤ) * (U \ X).card <
        (U.card : ℤ) * (E571Greedy.incidentEdges T (U \ X)).card := by
      exact_mod_cast h
    linarith
  · intro hsl S hS hn hp
    let X := U \ S
    have hX : X ⊆ U := Finset.sdiff_subset
    obtain ⟨hxn, hxp⟩ := diff_nonempty_ne U S hS hn hp
    have h := hsl X hX hxn hxp
    rw [slack_eq_incident_difference T U X hX, diff_diff_eq U S hS] at h
    have hZ : (T.edgeFinset.card : ℤ) * S.card <
        (U.card : ℤ) * (E571Greedy.incidentEdges T S).card := by linarith
    exact_mod_cast hZ

end E571UniversalOrbitSlack

#print axioms E571UniversalOrbitSlack.incident_plus_internal
#print axioms E571UniversalOrbitSlack.slack_eq_incident_difference
#print axioms E571UniversalOrbitSlack.balanced_iff_slack_nonneg
#print axioms E571UniversalOrbitSlack.strict_balanced_iff_slack_pos
