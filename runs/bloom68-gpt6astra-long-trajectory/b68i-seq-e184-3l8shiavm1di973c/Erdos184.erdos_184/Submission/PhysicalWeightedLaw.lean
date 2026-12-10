import Submission.FiniteMarginalLaw
import Submission.PhysicalStateLift

/-!
# BS Theorem 6.3: one finite law on original physical states

For nonnegative original helper weights satisfying the individual original
rank constraints, and `A > 1`, there is ONE real probability vector on
`State M B`. Every positive-support outcome satisfies the original-data
`β = 1 - 1/A` profile and excludes zero-weight helpers. All spoke marginals
are simultaneously bounded by `A * w u / rowMass B w t`. Zero-mass rows have
no attachment, in every positive-support outcome.

The price oracle is obtained by lifting a filtered physical state without
changing its table, components, or profile. Endpoint used-neighbor balance
is known only in the FILTERED incidence and is deliberately not transferred
or asserted for this law. This is an auxiliary open-forest theorem.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace PhysicalPathCover

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- The fixed marginal upper envelope on ALL terminal-helper pairs. It is
zero off the original incidence, and division makes it zero on zero rows. -/
noncomputable def spokeEnvelope (B : T → U → Prop) (w : U → ℝ) (A : ℝ)
    (t : T) (u : U) : ℝ :=
  if B t u then A * w u / rowMass B w t else 0

lemma weight_le_rowMass (B : T → U → Prop) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    {t : T} {u : U} (h : B t u) : w u ≤ rowMass B w t :=
  Finset.single_le_sum (fun v _ => hw v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

lemma spokeEnvelope_nonneg (B : T → U → Prop) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    {A : ℝ} (hA : 0 ≤ A) (t : T) (u : U) : 0 ≤ spokeEnvelope B w A t u := by
  unfold spokeEnvelope
  split_ifs
  · exact div_nonneg (mul_nonneg hA (hw u)) (rowMass_nonneg B w hw t)
  · exact le_rfl

lemma spokeEnvelope_le (B : T → U → Prop) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    {A : ℝ} (hA : 0 ≤ A) (t : T) (u : U) :
    spokeEnvelope B w A t u ≤ A * w u / rowMass B w t := by
  unfold spokeEnvelope
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg hA (hw u)) (rowMass_nonneg B w hw t)

@[simp] lemma spokeEnvelope_of_not_incident (B : T → U → Prop) (w : U → ℝ) (A : ℝ)
    {t : T} {u : U} (h : ¬B t u) : spokeEnvelope B w A t u = 0 := by
  simp [spokeEnvelope, h]

lemma spokeEnvelope_of_zero_row (B : T → U → Prop) (w : U → ℝ) (A : ℝ)
    {t : T} (h : rowMass B w t = 0) (u : U) : spokeEnvelope B w A t u = 0 := by
  simp [spokeEnvelope, h]

lemma spokeMean_nonneg (B : T → U → Prop) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    (c : T → U → ℝ) (hc : ∀ t u, B t u → 0 ≤ c t u) (t : T) :
    0 ≤ spokeMean B w c t := by
  apply div_nonneg _ (rowMass_nonneg B w hw t)
  exact Finset.sum_nonneg fun u hu =>
    mul_nonneg (hw u) (hc t u (Finset.mem_filter.mp hu).2)

/-- The same original-data price envelope is used for every oracle call.
This identity includes zero row masses, with no division positivity premise. -/
lemma sum_spokeEnvelope_cost (B : T → U → Prop) (w : U → ℝ) (c : T → U → ℝ) (A : ℝ) :
    (∑ t, ∑ u, c t u * spokeEnvelope B w A t u) = ∑ t, A * spokeMean B w c t := by
  apply Finset.sum_congr rfl
  intro t _
  simp only [spokeEnvelope, spokeMean, Finset.sum_filter, Finset.sum_div,
    Finset.mul_sum, mul_ite, ite_div, zero_div, mul_zero]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : B t u
  · simp only [if_pos h]
    ring
  · simp only [if_neg h]

namespace State

variable {M : Matching T} {B : T → U → Prop}

/-- Price of the ACTUAL selected connector spokes, not of all available ones. -/
noncomputable def spokeCost (s : State M B) (c : T → U → ℝ) : ℝ :=
  ∑ t, ∑ u, if t ∈ s.val u then c t u else 0

/-- Each terminal attaches to at most one helper, as proved by physical
validity. Therefore one row threshold pays for all selected spokes in it. -/
lemma spokeCost_le_row_bound (s : State M B) (c : T → U → ℝ) (k : T → ℝ)
    (hk : ∀ t, 0 ≤ k t) (hprice : ∀ u t, t ∈ s.val u → c t u ≤ k t) :
    s.spokeCost c ≤ ∑ t, k t := by
  apply Finset.sum_le_sum
  intro t _
  rw [← Finset.sum_filter]
  calc
    (∑ u ∈ Finset.univ.filter (fun u => t ∈ s.val u), c t u) ≤
        ∑ _u ∈ Finset.univ.filter (fun u => t ∈ s.val u), k t :=
      Finset.sum_le_sum fun u hu => hprice u t (Finset.mem_filter.mp hu).2
    _ = ((Finset.univ.filter (fun u => t ∈ s.val u)).card : ℝ) * k t := by simp
    _ ≤ k t := by
      have hcard : ((Finset.univ.filter (fun u => t ∈ s.val u)).card : ℝ) ≤ 1 := by
        exact_mod_cast s.terminal_helper_card_le_one t
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard (hk t)

/-- A zero-mass terminal cannot attach in any state using only positive-weight
helpers. This is an outcome-wise fact, not merely a zero marginal. -/
lemma no_attachment_of_zero_rowMass (s : State M B) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    (hused : ∀ u ∈ s.used, 0 < w u) {t : T} (ht : rowMass B w t = 0) (u : U) :
    t ∉ s.val u := by
  intro hu
  have hpos := hused u (s.used_of_attachment hu)
  have hle := weight_le_rowMass B w hw (s.property.incidence u t hu)
  rw [ht] at hle
  exact (not_le_of_gt hpos) hle

lemma zero_weight_unused (s : State M B) (w : U → ℝ)
    (hused : ∀ u ∈ s.used, 0 < w u) {u : U} (hu : w u = 0) : u ∉ s.used := by
  intro h
  have hp := hused u h
  rw [hu] at hp
  exact (lt_irrefl 0) hp

/-- The PRICE-INDEPENDENT family used in the separation theorem. It concerns
only the original-data profile and actual used-helper positivity. -/
def RankWeightedSupport (s : State M B) (w : U → ℝ) (A : ℝ) : Prop :=
  s.scaledEndpointProfile (rowMass B w) (1 - 1 / A) + s.usedWeight w ≤ totalWeight w ∧
    ∀ u ∈ s.used, 0 < w u

end State

/-- Filtered witnesses lifted to ORIGINAL incidence. Attachments and their
price thresholds are preserved. No original-incidence endpoint load bound
or original-incidence path minimality is claimed. -/
theorem exists_original_price_filtered_rank_weighted_profile (M : Matching T)
    (B : T → U → Prop) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hcap : RankFeasible B w)
    (c : T → U → ℝ) (hc : ∀ t u, B t u → 0 ≤ c t u) {A : ℝ} (hA : 1 < A) :
    ∃ s : State M B, s.RankWeightedSupport w A ∧
      ∀ u t, t ∈ s.val u → c t u ≤ A * spokeMean B w c t := by
  obtain ⟨s, _, _, hp, hu, hc'⟩ :=
    exists_price_filtered_rank_weighted_profile M B w hw hcap c hc hA
  refine ⟨s.liftIncidence (priceFiltered_subset B w c A), ⟨hp, hu⟩, ?_⟩
  exact fun u t ht => (hc' u t ht).2

/-- For EVERY nonnegative price vector, some original physical state in the
same fixed family is cheap. This is the deterministic input to separation. -/
theorem exists_rank_weighted_price_bound (M : Matching T)
    (B : T → U → Prop) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hcap : RankFeasible B w)
    (c : T → U → ℝ) (hc : ∀ t u, B t u → 0 ≤ c t u) {A : ℝ} (hA : 1 < A) :
    ∃ s : State M B, s.RankWeightedSupport w A ∧
      s.spokeCost c ≤ ∑ t, ∑ u, c t u * spokeEnvelope B w A t u := by
  obtain ⟨s, hs, hprice⟩ :=
    exists_original_price_filtered_rank_weighted_profile M B w hw hcap c hc hA
  refine ⟨s, hs, ?_⟩
  rw [sum_spokeEnvelope_cost]
  exact s.spokeCost_le_row_bound c (fun t => A * spokeMean B w c t)
    (fun t => mul_nonneg (by linarith : 0 ≤ A) (spokeMean_nonneg B w hw c hc t)) hprice

/-- **BS Theorem 6.3 (finite physical-state law).** One normalized nonnegative
real vector on actual ORIGINAL-incidence states simultaneously controls all
spokes. Every positive-support state has the original-data profile, positive
used weights, and no attachment at a zero-mass row. The envelope is also zero
off incidence. There is no row-mass floor or uniform-rank assumption. -/
theorem exists_rank_weighted_physical_law (M : Matching T)
    (B : T → U → Prop) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hcap : RankFeasible B w)
    {A : ℝ} (hA : 1 < A) :
    ∃ μ : FiniteLaw.Distribution (State M B),
      (∀ s, 0 < μ.weight s → s.RankWeightedSupport w A ∧
        ∀ t, rowMass B w t = 0 → ∀ u, t ∉ s.val u) ∧
      ∀ t u, μ.prob (fun s => t ∈ s.val u) ≤ spokeEnvelope B w A t u := by
  have horacle : ∀ c : T × U → ℝ, (∀ e, 0 ≤ c e) →
      ∃ s : State M B, s.RankWeightedSupport w A ∧
        (∑ e, if e.1 ∈ s.val e.2 then c e else 0) ≤
          ∑ e, c e * spokeEnvelope B w A e.1 e.2 := by
    intro c hc
    obtain ⟨s, hs, hcost⟩ := exists_rank_weighted_price_bound M B w hw hcap
      (fun t u => c (t, u)) (fun t u _ => hc (t, u)) hA
    exact ⟨s, hs, by simpa only [Fintype.sum_prod_type, State.spokeCost] using hcost⟩
  obtain ⟨μ, hsupp, hmarg⟩ :=
    (FiniteLaw.nonnegative_cost_oracle_iff_marginals
      (fun s : State M B => s.RankWeightedSupport w A)
      (fun s (e : T × U) => e.1 ∈ s.val e.2)
      (fun e => spokeEnvelope B w A e.1 e.2)).mp (by
        intro c hc
        obtain ⟨s, hs, hcost⟩ := horacle c hc
        refine ⟨s, hs, le_trans (le_of_eq ?_) hcost⟩
        apply Finset.sum_congr rfl
        intro e _
        simp only [ite_eq_ite])
  refine ⟨μ, ?_, fun t u => hmarg (t, u)⟩
  intro s hs
  exact ⟨hsupp s hs, fun t ht u =>
    s.no_attachment_of_zero_rowMass w hw (hsupp s hs).2 ht u⟩

/-- Literal finite-sum interface. The witness is a probability FUNCTION on
all original physical states, not a separate witness for each spoke. Its
positive support satisfies (6.12), excludes zero-weight helpers, and never
attaches zero-mass terminals. The last clause is (6.13). -/
theorem finite_rank_weighted_physical_law (M : Matching T)
    (B : T → U → Prop) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hcap : RankFeasible B w)
    {A : ℝ} (hA : 1 < A) :
    ∃ p : State M B → ℝ,
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧
      (∀ s, 0 < p s →
        (∑ q ∈ s.representatives,
          max 0 ((1 - 1 / A) * max (rowMass B w (s.componentLeft q))
            (rowMass B w (s.componentRight q)) - 1)) + (∑ u ∈ s.used, w u) ≤ ∑ u, w u) ∧
      (∀ s, 0 < p s → ∀ u, w u = 0 → u ∉ s.used) ∧
      (∀ s, 0 < p s → ∀ t, rowMass B w t = 0 → ∀ u, t ∉ s.val u) ∧
      ∀ t u, 0 < rowMass B w t →
        (∑ s, if t ∈ s.val u then p s else 0) ≤ A * w u / rowMass B w t := by
  obtain ⟨μ, hsupp, hmarg⟩ := exists_rank_weighted_physical_law M B w hw hcap hA
  refine ⟨μ.weight, μ.nonneg, μ.total, ?_, ?_, ?_, ?_⟩
  · exact fun s hs => (hsupp s hs).1.1
  · exact fun s hs u hu => s.zero_weight_unused w (hsupp s hs).1.2 hu
  · exact fun s hs => (hsupp s hs).2
  · intro t u _
    refine le_trans (le_of_eq ?_)
      ((hmarg t u).trans (spokeEnvelope_le B w hw (by linarith : 0 ≤ A) t u))
    unfold FiniteLaw.Distribution.prob
    apply Finset.sum_congr rfl
    intro s _
    simp only [ite_eq_ite]

end PhysicalPathCover
