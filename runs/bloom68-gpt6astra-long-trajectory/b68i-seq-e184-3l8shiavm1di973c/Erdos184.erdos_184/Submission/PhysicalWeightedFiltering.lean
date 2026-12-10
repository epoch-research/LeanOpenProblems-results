import Submission.PhysicalWeightedPathCover

/-!
# Deterministic original-data profile after incidence filtering

Helper-rank feasibility is monotone under deleting incidences. If the retained
row mass dominates `β` times the original row mass, the physical cover has the
original-data profile `∑ [β max(L(left), L(right)) - 1]₊`.

For `A > 1`, we also prove the finite weighted row-mean filtering calculation
with `β = 1 - 1/A`. Zero-weight spokes are removed. This is a deterministic
witness theorem only: there is no separation argument or probability law.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace PhysicalPathCover

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

lemma rowMass_nonneg (B : T → U → Prop) (w : U → ℝ) (hw : ∀ v, 0 ≤ w v) (t : T) :
    0 ≤ rowMass B w t :=
  Finset.sum_nonneg fun v _ => hw v

/-- Filtering only decreases actual incidence ranks. -/
theorem helperDegree_mono {B B' : T → U → Prop} (hsub : ∀ t v, B' t v → B t v) (v : U) :
    helperDegree B' v ≤ helperDegree B v := by
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub t v (Finset.mem_filter.mp ht).2⟩

/-- Use the ORIGINAL weights in every filtered incidence graph. Rank-zero and
rank-one filtered helpers impose no new constraint. -/
theorem RankFeasible.mono {B B' : T → U → Prop} {w : U → ℝ}
    (hcap : RankFeasible B w) (hw : ∀ v, 0 ≤ w v)
    (hsub : ∀ t v, B' t v → B t v) : RankFeasible B' w := by
  intro v hv
  have hdeg := helperDegree_mono hsub v
  have hdeg' : (helperDegree B' v : ℝ) ≤ helperDegree B v := by exact_mod_cast hdeg
  calc
    ((helperDegree B' v : ℝ) - 1) * w v ≤ ((helperDegree B v : ℝ) - 1) * w v :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hdeg' 1) (hw v)
    _ ≤ 1 := hcap v (hv.trans hdeg)

namespace State

variable {M : Matching T} {B : T → U → Prop}

/-- Original-data scaled profile; the scalar is outside the endpoint maximum. -/
noncomputable def scaledEndpointProfile (s : State M B) (L : T → ℝ) (β : ℝ) : ℝ :=
  ∑ p ∈ s.representatives,
    max 0 (β * max (L (s.componentLeft p)) (L (s.componentRight p)) - 1)

lemma scaledEndpointProfile_eq (s : State M B) (L : T → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    s.scaledEndpointProfile L β = s.endpointProfile (fun t => β * L t) := by
  unfold scaledEndpointProfile endpointProfile
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_max_of_nonneg _ _ hβ]

end State

/-- Deterministic robustness under arbitrary incidence filtering, retaining
all low-profile paths. The lower row envelope is a property of input sums,
not a supplied path-cover profile or endpoint-balance assumption. -/
theorem exists_filtered_rank_weighted_profile (M : Matching T)
    (B B' : T → U → Prop) (hsub : ∀ t v, B' t v → B t v)
    (w : U → ℝ) (hw : ∀ v, 0 ≤ w v) (hcap : RankFeasible B w)
    {β : ℝ} (hβ : 0 ≤ β) (hrow : ∀ t, β * rowMass B w t ≤ rowMass B' w t) :
    ∃ s : State M B',
      (∀ s' : State M B', s.pathCount ≤ s'.pathCount) ∧
      (∀ e ∈ s.endpoints, s.usedMass w e < 1) ∧
      s.scaledEndpointProfile (rowMass B w) β + s.usedWeight w ≤ totalWeight w := by
  obtain ⟨s, hm, hb, _, hp⟩ := exists_rank_weighted_score_pathCover M B' w hw
    (hcap.mono hw hsub) (fun t => β * rowMass B w t) hrow
  exact ⟨s, hm, hb, by rwa [s.scaledEndpointProfile_eq _ hβ]⟩

/-- Finite weighted row-mean filtering, including zero row mass and zero mean.
The proof counts discarded positive mass; even when the mean is zero the
strict discarded-price inequality forces a strict weighted cost contradiction. -/
theorem weighted_row_filter_mass (S : Finset U) (w c : U → ℝ)
    (hw : ∀ v ∈ S, 0 ≤ w v) (hc : ∀ v ∈ S, 0 ≤ c v)
    {A : ℝ} (hA : 1 < A) :
    (1 - 1 / A) * (∑ v ∈ S, w v) ≤
      ∑ v ∈ S.filter (fun v => c v ≤ A * ((∑ u ∈ S, w u * c u) / (∑ u ∈ S, w u))), w v := by
  let m : ℝ := ∑ v ∈ S, w v
  let cost : ℝ := ∑ v ∈ S, w v * c v
  let mean := cost / m
  let good := S.filter fun v => c v ≤ A * mean
  let bad := S.filter fun v => ¬c v ≤ A * mean
  have hm : 0 ≤ m := Finset.sum_nonneg hw
  have hcost : 0 ≤ cost := Finset.sum_nonneg fun v hv => mul_nonneg (hw v hv) (hc v hv)
  change (1 - 1 / A) * m ≤ ∑ v ∈ good, w v
  by_cases hm0 : m = 0
  · rw [hm0, mul_zero]
    exact Finset.sum_nonneg fun v hv => hw v (Finset.mem_filter.mp hv).1
  have hmpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
  have hApos : 0 < A := by linarith
  have hmean : 0 ≤ mean := div_nonneg hcost hm
  have hmean_eq : mean * m = cost := div_mul_cancel₀ cost hm0
  have hsplit : (∑ v ∈ good, w v) + (∑ v ∈ bad, w v) = m :=
    Finset.sum_filter_add_sum_filter_not S (fun v => c v ≤ A * mean) w
  have hbad : (∑ v ∈ bad, w v) ≤ m / A := by
    by_contra h
    have hlarge : m / A < ∑ v ∈ bad, w v := lt_of_not_ge h
    have hpos : 0 < ∑ v ∈ bad, w v := (div_nonneg hm hApos.le).trans_lt hlarge
    have hpos' : (∑ _v ∈ bad, (0 : ℝ)) < ∑ v ∈ bad, w v := by simpa using hpos
    obtain ⟨v₀, hv₀, hw₀⟩ := Finset.exists_lt_of_sum_lt hpos'
    have hstrict : (∑ v ∈ bad, w v) * (A * mean) < cost := by
      calc
        (∑ v ∈ bad, w v) * (A * mean) = ∑ v ∈ bad, w v * (A * mean) :=
          Finset.sum_mul _ _ _
        _ < ∑ v ∈ bad, w v * c v := by
          apply Finset.sum_lt_sum
          · intro v hv
            have hmem := Finset.mem_filter.mp hv
            exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hmem.2)) (hw v hmem.1)
          · exact ⟨v₀, hv₀, mul_lt_mul_of_pos_left
              (lt_of_not_ge (Finset.mem_filter.mp hv₀).2) hw₀⟩
        _ ≤ cost := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro v hv _
          exact mul_nonneg (hw v hv) (hc v hv)
    have hlarge' : m < (∑ v ∈ bad, w v) * A := (div_lt_iff₀ hApos).mp hlarge
    have hreverse : cost ≤ (∑ v ∈ bad, w v) * (A * mean) := by
      calc
        cost = m * mean := by rw [mul_comm, hmean_eq]
        _ ≤ ((∑ v ∈ bad, w v) * A) * mean := mul_le_mul_of_nonneg_right hlarge'.le hmean
        _ = _ := mul_assoc _ _ _
    exact (not_lt_of_ge hreverse) hstrict
  have hid : (1 - 1 / A) * m = m - m / A := by ring
  rw [hid]
  linarith

/-- Original weighted row mean; division by a zero row mass is harmless. -/
noncomputable def spokeMean (B : T → U → Prop) (w : U → ℝ) (c : T → U → ℝ) (t : T) : ℝ :=
  (∑ v ∈ Finset.univ.filter (B t), w v * c t v) / rowMass B w t

/-- Keep only positive-weight spokes whose price is at most `A` times the
ORIGINAL row mean. The entire definition is independent of any chosen cover. -/
def priceFiltered (B : T → U → Prop) (w : U → ℝ) (c : T → U → ℝ) (A : ℝ) : T → U → Prop :=
  fun t v => B t v ∧ 0 < w v ∧ c t v ≤ A * spokeMean B w c t

lemma priceFiltered_subset (B : T → U → Prop) (w : U → ℝ) (c : T → U → ℝ) (A : ℝ) :
    ∀ t v, priceFiltered B w c A t v → B t v := fun _ _ h => h.1

/-- Deleting zero-weight spokes does not change the retained row mass. -/
lemma rowMass_priceFiltered (B : T → U → Prop) (w : U → ℝ) (hw : ∀ v, 0 ≤ w v)
    (c : T → U → ℝ) (A : ℝ) (t : T) :
    rowMass (priceFiltered B w c A) w t =
      ∑ v ∈ (Finset.univ.filter (B t)).filter (fun v => c t v ≤ A * spokeMean B w c t), w v := by
  simp only [rowMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hb : B t v
  · by_cases hp : 0 < w v
    · simp [priceFiltered, hb, hp]
    · have hz : w v = 0 := le_antisymm (le_of_not_gt hp) (hw v)
      simp [priceFiltered, hb, hz]
  · simp [priceFiltered, hb]

/-- At least `β = 1 - 1/A` of every original row survives, without any minimum
row mass or positivity assumption on all helpers. -/
theorem priceFiltered_rowMass (B : T → U → Prop) (w : U → ℝ) (hw : ∀ v, 0 ≤ w v)
    (c : T → U → ℝ) (hc : ∀ t v, B t v → 0 ≤ c t v) {A : ℝ} (hA : 1 < A) (t : T) :
    (1 - 1 / A) * rowMass B w t ≤ rowMass (priceFiltered B w c A) w t := by
  rw [rowMass_priceFiltered B w hw c A t]
  exact weighted_row_filter_mass (Finset.univ.filter (B t)) w (c t)
    (fun v _ => hw v) (fun v hv => hc t v (Finset.mem_filter.mp hv).2) hA

/-- The complete deterministic filtered witness at `β = 1 - 1/A`.
All used helpers have positive weight; every selected spoke passes its
original-mean price threshold. No marginal/distribution claim is made. -/
theorem exists_price_filtered_rank_weighted_profile (M : Matching T)
    (B : T → U → Prop) (w : U → ℝ) (hw : ∀ v, 0 ≤ w v) (hcap : RankFeasible B w)
    (c : T → U → ℝ) (hc : ∀ t v, B t v → 0 ≤ c t v) {A : ℝ} (hA : 1 < A) :
    ∃ s : State M (priceFiltered B w c A),
      (∀ s' : State M (priceFiltered B w c A), s.pathCount ≤ s'.pathCount) ∧
      (∀ e ∈ s.endpoints, s.usedMass w e < 1) ∧
      s.scaledEndpointProfile (rowMass B w) (1 - 1 / A) + s.usedWeight w ≤ totalWeight w ∧
      (∀ v ∈ s.used, 0 < w v) ∧
      (∀ v t, t ∈ s.val v → B t v ∧ c t v ≤ A * spokeMean B w c t) := by
  have hApos : 0 < A := by linarith
  have hβ : 0 ≤ 1 - 1 / A := by
    have hdiv : 1 / A ≤ (1 : ℝ) := (div_le_iff₀ hApos).mpr (by linarith)
    linarith
  obtain ⟨s, hm, hb, hp⟩ := exists_filtered_rank_weighted_profile M B
    (priceFiltered B w c A) (priceFiltered_subset B w c A) w hw hcap hβ
    (priceFiltered_rowMass B w hw c hc hA)
  refine ⟨s, hm, hb, hp, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, ht⟩ := mem_used.mp hv
    exact (s.property.incidence v t ht).2.1
  · intro v t ht
    have h := s.property.incidence v t ht
    exact ⟨h.1, h.2.2⟩

end PhysicalPathCover
