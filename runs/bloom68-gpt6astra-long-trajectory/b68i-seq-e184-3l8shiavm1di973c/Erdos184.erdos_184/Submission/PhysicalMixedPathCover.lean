import Submission.MixedEndpointRotation
import Submission.PhysicalStateLift

/-!
# Mixed high/low physical covers with certified unused rows

The original uniform spoke matrix is `rowProbability B t u = 1/a_t` on
incidence, zero otherwise. Filtering is by twice each terminal's ORIGINAL
uniform row mean, not by a common helper-weight vector. The physical
rotation minimum is taken in the filtered graph using the original matrix.

`Certificate s high κ R` is an OUTPUT predicate on a physical state and an
explicit row function. The witness is constructed with `R` equal to the
FILTERED unused neighborhoods at high exposed endpoints, empty elsewhere.
Only the physical state is lifted to original incidence: the rows are not
enlarged and original-incidence balance is not asserted.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace PhysicalPathCover.Mixed

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- Original uniform current-row probability, with zero off incidence. -/
noncomputable def rowProbability (B : T → U → Prop) (t : T) (u : U) : ℝ :=
  if B t u then 1 / (terminalDegree B t : ℝ) else 0

lemma rowProbability_nonneg (B : T → U → Prop) (t : T) (u : U) :
    0 ≤ rowProbability B t u := by
  unfold rowProbability
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

@[simp] lemma rowProbability_of_incident {B : T → U → Prop} {t : T} {u : U}
    (h : B t u) : rowProbability B t u = 1 / (terminalDegree B t : ℝ) := if_pos h

@[simp] lemma rowProbability_of_not_incident {B : T → U → Prop} {t : T} {u : U}
    (h : ¬B t u) : rowProbability B t u = 0 := if_neg h

lemma degree_pos_of_incident {B : T → U → Prop} {t : T} {u : U} (h : B t u) :
    0 < terminalDegree B t := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

lemma sum_rowProbability_on {B : T → U → Prop} (t : T) (S : Finset U)
    (hS : ∀ u ∈ S, B t u) :
    (∑ u ∈ S, rowProbability B t u) = (S.card : ℝ) / (terminalDegree B t : ℝ) := by
  calc
    (∑ u ∈ S, rowProbability B t u) = ∑ _u ∈ S, 1 / (terminalDegree B t : ℝ) :=
      Finset.sum_congr rfl fun u hu => rowProbability_of_incident (hS u hu)
    _ = _ := by simp [div_eq_mul_inv]

lemma sum_rowProbability {B : T → U → Prop} {t : T} (ht : 0 < terminalDegree B t) :
    (∑ u, rowProbability B t u) = 1 := by
  have ha : (terminalDegree B t : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr ht)
  simp only [rowProbability, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]
  change (terminalDegree B t : ℝ) / (terminalDegree B t : ℝ) = 1
  exact div_self ha

/-- With a positive high row, a nonnegative column cap is actually positive.
This includes the proof that empty helpers force an empty high set. -/
theorem kappa_pos_of_high_nonempty (B : T → U → Prop) (high : Finset T)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) {κ : ℝ}
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ) (hne : high.Nonempty) : 0 < κ := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (hrow t ht)
  have hB : B t u := (Finset.mem_filter.mp hu).2
  have hp : 0 < rowProbability B t u := by
    rw [rowProbability_of_incident hB]
    exact div_pos zero_lt_one (Nat.cast_pos.mpr (hrow t ht))
  have hle : rowProbability B t u ≤ ∑ t, rowProbability B t u :=
    Finset.single_le_sum (fun t _ => rowProbability_nonneg B t u) (Finset.mem_univ t)
  exact hp.trans_le (hle.trans (hcol u))

lemma high_empty_of_no_helpers [IsEmpty U] (B : T → U → Prop) (high : Finset T)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) : high = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h := hrow t ht
  simp [terminalDegree] at h

lemma degree_zero_of_low (B : T → U → Prop) (high : Finset T)
    (hhigh : ∀ t u, B t u → t ∈ high) {t : T} (ht : t ∉ high) :
    terminalDegree B t = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
    ht (hhigh t u (Finset.mem_filter.mp hu).2)

/-- Original uniform mean, with the harmless convention `0/0 = 0` on low rows. -/
noncomputable def originalMean (B : T → U → Prop) (c : T → U → ℝ) (t : T) : ℝ :=
  (∑ u ∈ Finset.univ.filter (B t), c t u) / (terminalDegree B t : ℝ)

lemma originalMean_nonneg (B : T → U → Prop) (c : T → U → ℝ)
    (hc : ∀ t u, B t u → 0 ≤ c t u) (t : T) : 0 ≤ originalMean B c t :=
  div_nonneg (Finset.sum_nonneg fun u hu => hc t u (Finset.mem_filter.mp hu).2)
    (Nat.cast_nonneg _)

lemma originalMean_eq_sum (B : T → U → Prop) (c : T → U → ℝ) (t : T) :
    originalMean B c t = ∑ u, c t u * rowProbability B t u := by
  simp only [originalMean, Finset.sum_div, Finset.sum_filter, rowProbability, mul_ite,
    mul_zero, mul_one_div, ite_div, zero_div]

/-- Retain only original spokes priced at most twice the ORIGINAL row mean. -/
def priceFilter (B : T → U → Prop) (c : T → U → ℝ) : T → U → Prop :=
  fun t u => B t u ∧ c t u ≤ 2 * originalMean B c t

lemma priceFilter_subset (B : T → U → Prop) (c : T → U → ℝ) :
    ∀ t u, priceFilter B c t u → B t u := fun _ _ h => h.1

/-- Markov filtering with unit weights proves a row COUNT inequality. This
uses only the finite row calculation, not the helper-weighted HP law. -/
theorem priceFilter_half_card (B : T → U → Prop) (c : T → U → ℝ)
    (hc : ∀ t u, B t u → 0 ≤ c t u) (t : T) :
    (1 / 2 : ℝ) * terminalDegree B t ≤ terminalDegree (priceFilter B c) t := by
  have h := weighted_row_filter_mass (Finset.univ.filter (B t)) (fun _ => (1 : ℝ)) (c t)
    (fun _ _ => zero_le_one) (fun u hu => hc t u (Finset.mem_filter.mp hu).2)
    (A := 2) (by norm_num)
  have heq : (Finset.univ.filter (B t)).filter
      (fun u => c t u ≤ 2 * originalMean B c t) =
      Finset.univ.filter (priceFilter B c t) := by
    ext u
    simp [priceFilter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  change (1 - 1 / 2 : ℝ) * terminalDegree B t ≤
    (((Finset.univ.filter (B t)).filter
      (fun u => c t u ≤ 2 * originalMean B c t)).card : ℝ) at h
  rw [heq] at h
  norm_num only at h
  exact h

/-- At least half of each high row's ORIGINAL uniform mass survives. -/
theorem priceFilter_half_mass (B : T → U → Prop) (c : T → U → ℝ)
    (hc : ∀ t u, B t u → 0 ≤ c t u) {t : T} (ht : 0 < terminalDegree B t) :
    (1 / 2 : ℝ) ≤ ∑ u ∈ Finset.univ.filter (priceFilter B c t), rowProbability B t u := by
  rw [sum_rowProbability_on t _ (fun u hu => (Finset.mem_filter.mp hu).2.1)]
  exact (le_div_iff₀ (Nat.cast_pos.mpr ht)).mpr (priceFilter_half_card B c hc t)

/-- OUTPUT support predicate. It contains no prices, filtered graph, or
endpoint-balance assertion. State validity already supplies all physical
matching, attachment, and acyclicity properties. -/
structure Certificate {M : Matching T} {B : T → U → Prop}
    (s : State M B) (high : Finset T) (κ : ℝ) (R : T → Finset U) : Prop where
  inactive : ∀ t, ¬(t ∈ high ∧ t ∈ s.endpoints) → R t = ∅
  subset_unused : ∀ t, R t ⊆ s.unusedNeighbors t
  large : ∀ t ∈ high, t ∈ s.endpoints →
    (1 / 2 - κ) * (terminalDegree B t : ℝ) ≤ (R t).card
  separated : ∀ e ∈ s.endpoints, ∀ f ∈ s.endpoints,
    ¬s.graph.Reachable (.inl e) (.inl f) → Disjoint (R e) (R f)

/-- The specific rows built from a filtered state. They are never enlarged
when the physical state is lifted to the original incidence relation. -/
noncomputable def rows {M : Matching T} {B : T → U → Prop}
    (s : State M B) (high : Finset T) (t : T) : Finset U :=
  if t ∈ high ∧ t ∈ s.endpoints then s.unusedNeighbors t else ∅

lemma rows_of_active {M : Matching T} {B : T → U → Prop} (s : State M B)
    (high : Finset T) {t : T} (ht : t ∈ high) (he : t ∈ s.endpoints) :
    rows s high t = s.unusedNeighbors t := if_pos ⟨ht, he⟩

/-- For arbitrary incidence deletion retaining half each high original row,
the physical lexicographic minimum gives a genuine original-incidence
state/certificate pair. The displayed strict balance is FILTERED only. -/
theorem exists_filtered_cover (M : Matching T) (B B' : T → U → Prop)
    (hsub : ∀ t u, B' t u → B t u) (high : Finset T)
    (hhigh : ∀ t u, B t u → t ∈ high)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) {κ : ℝ} (hκ : 0 < κ)
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ)
    (hretain : ∀ t ∈ high, (1 / 2 : ℝ) * terminalDegree B t ≤ terminalDegree B' t) :
    ∃ s : State M B',
      (∀ s' : State M B', s.pathCount ≤ s'.pathCount) ∧
      (∀ e ∈ high, e ∈ s.endpoints → s.mixedUsedMass (rowProbability B) e < κ) ∧
      Certificate (s.liftIncidence hsub) high κ (rows s high) := by
  obtain ⟨s, hmin, hb, hsep⟩ := exists_mixed_balanced_pathCover M B' high
    (fun t u h => hhigh t u (hsub t u h)) (rowProbability B) hκ
    (rowProbability_nonneg B) hcol
  refine ⟨s, hmin, hb, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    exact if_neg ht
  · intro t
    by_cases ht : t ∈ high ∧ t ∈ s.endpoints
    · rw [rows, if_pos ht]
      intro u hu
      have h := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨h.1, hsub t u h.2⟩
    · rw [rows, if_neg ht]
      exact Finset.empty_subset _
  · intro t hth hte
    rw [rows_of_active s high hth hte]
    have hmass : s.mixedUsedMass (rowProbability B) t =
        ((s.used.filter (B' t)).card : ℝ) / (terminalDegree B t : ℝ) :=
      sum_rowProbability_on t _ (fun u hu => hsub t u (Finset.mem_filter.mp hu).2)
    have hlow := hb t hth hte
    rw [hmass] at hlow
    have hused := (div_lt_iff₀ (Nat.cast_pos.mpr (hrow t hth))).mp hlow
    have hsplit := (coverSystem M B').degree_split s t
    change (s.used.filter (B' t)).card + (s.unusedNeighbors t).card = terminalDegree B' t at hsplit
    have hsplit' : ((s.used.filter (B' t)).card : ℝ) + (s.unusedNeighbors t).card =
        (terminalDegree B' t : ℝ) := by exact_mod_cast hsplit
    have hr := hretain t hth
    change (1 / 2 - κ) * (terminalDegree B t : ℝ) ≤ (s.unusedNeighbors t).card
    linarith
  · intro e he f hf hdist
    by_cases heh : e ∈ high
    · by_cases hfh : f ∈ high
      · simpa only [rows_of_active s high heh he, rows_of_active s high hfh hf] using
          hsep e he f hf hdist
      · simp [rows, hfh]
    · simp [rows, heh]

/-- The arbitrary-price deterministic witness. All selected physical spokes
are cheap at their own ORIGINAL terminal-row means. -/
theorem exists_price_filtered_cover (M : Matching T) (B : T → U → Prop)
    (high : Finset T) (hhigh : ∀ t u, B t u → t ∈ high)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) {κ : ℝ} (hκ : 0 < κ)
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ)
    (c : T → U → ℝ) (hc : ∀ t u, B t u → 0 ≤ c t u) :
    ∃ s : State M (priceFilter B c),
      (∀ s' : State M (priceFilter B c), s.pathCount ≤ s'.pathCount) ∧
      (∀ e ∈ high, e ∈ s.endpoints → s.mixedUsedMass (rowProbability B) e < κ) ∧
      Certificate (s.liftIncidence (priceFilter_subset B c)) high κ (rows s high) ∧
      ∀ u t, t ∈ s.val u → c t u ≤ 2 * originalMean B c t := by
  obtain ⟨s, hm, hb, hR⟩ := exists_filtered_cover M B (priceFilter B c)
    (priceFilter_subset B c) high hhigh hrow hκ hcol (fun t _ => priceFilter_half_card B c hc t)
  exact ⟨s, hm, hb, hR, fun u t ht => (s.property.incidence u t ht).2⟩

/-- Empty high sets need no rotation or positive cap. All mandatory pairs,
including low-only components, are retained by the original matching state. -/
theorem initial_certificate (M : Matching T) (B : T → U → Prop) (κ : ℝ) :
    Certificate (State.initial M B) ∅ κ (fun _ => ∅) where
  inactive := fun _ _ => rfl
  subset_unused := fun _ => Finset.empty_subset _
  large := by simp
  separated := by simp

end PhysicalPathCover.Mixed
