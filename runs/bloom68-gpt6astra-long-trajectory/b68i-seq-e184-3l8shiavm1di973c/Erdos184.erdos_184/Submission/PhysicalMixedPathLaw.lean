import Submission.PhysicalMixedPathCover
import Submission.PhysicalWeightedLaw

/-!
# One finite mixed-endpoint physical HP law (RICH gateway Lemma 5.1)

Separation is over a FIXED finite family of pairs `(s, R)`: an actual physical
state in ORIGINAL incidence and a certificate function. The arbitrary-price
oracle constructs both entries using filtered physical rotation and merge.
The prices are absent from the support predicate. Thus one normalized law
controls all original spokes while keeping the unused-row certificates in
every positive-support outcome.

The cap may be zero (then the high set is empty). The existence theorem even
works for any nonnegative cap; `κ < 1/2` makes all active rows nonempty and
gives the positive-denominator endpoint count. No original-incidence balance
or disjointness of enlarged ORIGINAL unused neighborhoods is asserted.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace PhysicalPathCover.Mixed

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

/-- Both the physical state and the explicit certified rows are random. -/
abbrev Outcome (M : Matching T) (B : T → U → Prop) := State M B × (T → Finset U)

namespace Certificate

variable {M : Matching T} {B : T → U → Prop} {s : State M B}
variable {high : Finset T} {κ : ℝ} {R : T → Finset U}

lemma active_of_mem (h : Certificate s high κ R) {t : T} {u : U} (hu : u ∈ R t) :
    t ∈ high ∧ t ∈ s.endpoints := by
  by_contra hn
  rw [h.inactive t hn] at hu
  exact Finset.notMem_empty u hu

lemma unused_of_mem (h : Certificate s high κ R) {t : T} {u : U} (hu : u ∈ R t) :
    B t u ∧ u ∉ s.used := by
  obtain ⟨hs, hB⟩ := Finset.mem_filter.mp (h.subset_unused t hu)
  exact ⟨hB, (Finset.mem_sdiff.mp hs).2⟩

lemma row_nonempty (h : Certificate s high κ R) (hκ : κ < 1 / 2)
    {t : T} (ht : t ∈ high) (he : t ∈ s.endpoints) (ha : 0 < terminalDegree B t) :
    (R t).Nonempty := by
  have hp : 0 < (1 / 2 - κ) * (terminalDegree B t : ℝ) :=
    mul_pos (sub_pos.mpr hκ) (Nat.cast_pos.mpr ha)
  have hc : (0 : ℝ) < (R t).card := hp.trans_le (h.large t ht he)
  exact Finset.card_pos.mp (by exact_mod_cast hc)

/-- All certified rows containing a given helper belong to ONE actual path,
which has exactly two endpoints. This counts ALL rows, not chosen labels. -/
theorem helper_multiplicity_le_two (h : Certificate s high κ R) (u : U) :
    (Finset.univ.filter (fun t => u ∈ R t)).card ≤ 2 := by
  let S := Finset.univ.filter (fun t => u ∈ R t)
  by_cases hn : S.Nonempty
  · obtain ⟨e, he⟩ := hn
    have heu : u ∈ R e := (Finset.mem_filter.mp he).2
    have heend := (h.active_of_mem heu).2
    have hsub : S ⊆ s.endsOf e := by
      intro f hf
      have hfu : u ∈ R f := (Finset.mem_filter.mp hf).2
      have hfend := (h.active_of_mem hfu).2
      apply (s.mem_endsOf e f).mpr
      refine ⟨hfend, ?_⟩
      by_contra hsep
      exact Finset.disjoint_left.mp (h.separated e heend f hfend hsep) heu hfu
    exact (Finset.card_le_card hsub).trans_eq (s.endsOf_card e)
  · change S.card ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Double count actual certified incidences; each helper is counted at most
 twice. Rows at low or unexposed terminals are included (and are empty). -/
theorem sum_card_le (h : Certificate s high κ R) :
    (∑ t, (R t).card) ≤ 2 * Fintype.card U := by
  have hswap : (∑ t, (R t).card) =
      ∑ u, (Finset.univ.filter (fun t => u ∈ R t)).card := by
    calc
      (∑ t, (R t).card) = ∑ t, ∑ u, if u ∈ R t then (1 : ℕ) else 0 := by simp
      _ = ∑ u, ∑ t, if u ∈ R t then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by simp
  rw [hswap]
  calc
    (∑ u, (Finset.univ.filter (fun t => u ∈ R t)).card) ≤ ∑ _u : U, 2 :=
      Finset.sum_le_sum fun u _ => h.helper_multiplicity_le_two u
    _ = _ := by simp [Nat.mul_comm]

/-- Gateway (5.1), with any positive uniform lower bound instead of a
potentially undefined minimum. Empty high/terminal cases are included. -/
theorem high_endpoint_count_le (h : Certificate s high κ R) (hκ : κ < 1 / 2)
    {a_min : ℝ} (ha : 0 < a_min)
    (hlower : ∀ t ∈ high, a_min ≤ (terminalDegree B t : ℝ)) :
    ((s.endpoints.filter (· ∈ high)).card : ℝ) ≤
      2 * (Fintype.card U : ℝ) / ((1 / 2 - κ) * a_min) := by
  let E := s.endpoints.filter (· ∈ high)
  have hgap : 0 < (1 / 2 : ℝ) - κ := sub_pos.mpr hκ
  have hsum : (∑ t ∈ E, (R t).card) ≤ 2 * Fintype.card U :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun _ _ _ => Nat.zero_le _)).trans h.sum_card_le
  have hsum' : (∑ t ∈ E, ((R t).card : ℝ)) ≤ 2 * (Fintype.card U : ℝ) := by
    exact_mod_cast hsum
  apply (le_div_iff₀ (mul_pos hgap ha)).mpr
  calc
    (E.card : ℝ) * ((1 / 2 - κ) * a_min) = ∑ _t ∈ E, (1 / 2 - κ) * a_min := by simp
    _ ≤ ∑ t ∈ E, ((R t).card : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨he, hh⟩ := Finset.mem_filter.mp ht
      exact (mul_le_mul_of_nonneg_left (hlower t hh) hgap.le).trans (h.large t hh he)
    _ ≤ _ := hsum'

/-- In a composite realization a certified helper is absent from the FULL
physical support of every path, including mandatory interiors. -/
theorem helper_absent_from_composites {V : Type*} {H : SimpleGraph V}
    (h : Certificate s high κ R) (D : CompositeFamily M B H) {t : T} {u : U}
    (hu : u ∈ R t) (i : s.representatives) :
    D.vertex (.inr u) ∉ (D.path s i).support :=
  D.unused_helper_absent s (h.unused_of_mem hu).2 i

end Certificate

/-- The same original-data vector `2P` pays for every price oracle. -/
lemma sum_envelope_cost (B : T → U → Prop) (c : T → U → ℝ) :
    (∑ t, ∑ u, c t u * (2 * rowProbability B t u)) = ∑ t, 2 * originalMean B c t := by
  apply Finset.sum_congr rfl
  intro t _
  rw [originalMean_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Against ANY nonnegative spoke prices, construct a cheap member of the
same PRICE-INDEPENDENT family of original-incidence `(state, certificate)`
pairs. The high-empty case uses the mandatory matching alone. -/
theorem exists_price_bound (M : Matching T) (B : T → U → Prop)
    (high : Finset T) (hhigh : ∀ t u, B t u → t ∈ high)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) {κ : ℝ} (_hκ : 0 ≤ κ)
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ)
    (c : T → U → ℝ) (hc : ∀ t u, B t u → 0 ≤ c t u) :
    ∃ q : Outcome M B, Certificate q.1 high κ q.2 ∧
      q.1.spokeCost c ≤ ∑ t, ∑ u, c t u * (2 * rowProbability B t u) := by
  by_cases hn : high.Nonempty
  · have hp := kappa_pos_of_high_nonempty B high hrow hcol hn
    obtain ⟨s, _, _, hcert, hprice⟩ := exists_price_filtered_cover M B high hhigh hrow hp hcol c hc
    refine ⟨(s.liftIncidence (priceFilter_subset B c), rows s high), hcert, ?_⟩
    rw [sum_envelope_cost]
    exact (s.liftIncidence (priceFilter_subset B c)).spokeCost_le_row_bound c
      (fun t => 2 * originalMean B c t)
      (fun t => mul_nonneg (by norm_num) (originalMean_nonneg B c hc t)) hprice
  · have he : high = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst high
    refine ⟨(State.initial M B, fun _ => ∅), initial_certificate M B κ, ?_⟩
    rw [sum_envelope_cost]
    have hz : (State.initial M B).spokeCost c = 0 := by simp [State.spokeCost, State.initial]
    rw [hz]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (by norm_num) (originalMean_nonneg B c hc t)

/-- **Mixed physical HP law.** One finite distribution on original physical
states PAIRED WITH their unused-row certificates controls EVERY original
spoke. No favorable state, law, certificate, rotation, or merge is an input.
The upper cap `κ < 1/2` is only needed for positive row/count consequences. -/
theorem exists_physical_law (M : Matching T) (B : T → U → Prop)
    (high : Finset T) (hhigh : ∀ t u, B t u → t ∈ high)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) {κ : ℝ} (hκ : 0 ≤ κ)
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ) :
    ∃ μ : FiniteLaw.Distribution (Outcome M B),
      (∀ q, 0 < μ.weight q → Certificate q.1 high κ q.2) ∧
      ∀ t u, μ.prob (fun q => t ∈ q.1.val u) ≤ 2 * rowProbability B t u := by
  obtain ⟨μ, hsupp, hmarg⟩ :=
    (FiniteLaw.nonnegative_cost_oracle_iff_marginals
      (fun q : Outcome M B => Certificate q.1 high κ q.2)
      (fun q (e : T × U) => e.1 ∈ q.1.val e.2)
      (fun e => 2 * rowProbability B e.1 e.2)).mp (by
        intro c hc
        obtain ⟨q, hq, hcost⟩ := exists_price_bound M B high hhigh hrow hκ hcol
          (fun t u => c (t, u)) (fun t u _ => hc (t, u))
        have hcost' : (∑ e : T × U, if e.1 ∈ q.1.val e.2 then c e else 0) ≤
            ∑ e : T × U, c e * (2 * rowProbability B e.1 e.2) := by
          simpa only [Fintype.sum_prod_type, State.spokeCost] using hcost
        refine ⟨q, hq, le_trans (le_of_eq ?_) hcost'⟩
        apply Finset.sum_congr rfl
        intro e _
        simp only [ite_eq_ite])
  exact ⟨μ, hsupp, fun t u => hmarg (t, u)⟩

/-- The event probability is the literal sum, independently of which
(decidable or classical) instance is used to write the membership test. -/
lemma literal_spoke_probability {M : Matching T} {B : T → U → Prop}
    (μ : FiniteLaw.Distribution (Outcome M B)) (t : T) (u : U) :
    (∑ q, if t ∈ q.1.val u then μ.weight q else 0) = μ.prob (fun q => t ∈ q.1.val u) := by
  unfold FiniteLaw.Distribution.prob
  apply Finset.sum_congr rfl
  intro q _
  simp only [ite_eq_ite]

/-- Off-incidence marginals are exactly zero for EVERY distribution on these
physical outcomes, not merely for the separated law. -/
lemma off_incidence_probability (M : Matching T) (B : T → U → Prop)
    (μ : FiniteLaw.Distribution (Outcome M B)) {t : T} {u : U} (h : ¬B t u) :
    μ.prob (fun q => t ∈ q.1.val u) = 0 :=
  μ.prob_eq_zero_of_support _ (fun q _ ht => h (q.1.property.incidence u t ht))

/-- Exact small-cap gateway interface, including low endpoints, nonempty
active certificates, and the derived rank-two property on the SAME support. -/
theorem exists_rich_gateway_law (M : Matching T) (B : T → U → Prop)
    (high : Finset T) (hhigh : ∀ t u, B t u → t ∈ high)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) {κ : ℝ} (hκ : 0 ≤ κ) (hκhalf : κ < 1 / 2)
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ) :
    ∃ μ : FiniteLaw.Distribution (Outcome M B),
      (∀ q, 0 < μ.weight q →
        Certificate q.1 high κ q.2 ∧
        (∀ t, t ∉ high → t ∈ q.1.endpoints ∧ ∀ u, t ∉ q.1.val u) ∧
        (∀ t ∈ high, t ∈ q.1.endpoints → (q.2 t).Nonempty) ∧
        ∀ u, (Finset.univ.filter (fun t => u ∈ q.2 t)).card ≤ 2) ∧
      (∀ t u, μ.prob (fun q => t ∈ q.1.val u) ≤ 2 * rowProbability B t u) ∧
      ∀ t u, ¬B t u → μ.prob (fun q => t ∈ q.1.val u) = 0 := by
  obtain ⟨μ, hs, hm⟩ := exists_physical_law M B high hhigh hrow hκ hcol
  refine ⟨μ, ?_, hm, fun _ _ h => off_incidence_probability M B μ h⟩
  intro q hq
  have h := hs q hq
  exact ⟨h, fun t ht => ⟨q.1.low_endpoint high hhigh ht, q.1.low_unattached high hhigh ht⟩,
    fun t ht he => h.row_nonempty hκhalf ht he (hrow t ht), h.helper_multiplicity_le_two⟩

/-- Literal finite-sum API: a single real probability FUNCTION on PAIRS. All
support inequalities and simultaneous marginals are explicit. The state type
itself enforces mandatory pairs, distinct attachments and physical acyclicity. -/
theorem finite_physical_law (M : Matching T) (B : T → U → Prop)
    (high : Finset T) (hhigh : ∀ t u, B t u → t ∈ high)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) {κ : ℝ} (hκ : 0 ≤ κ)
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ) :
    ∃ p : State M B × (T → Finset U) → ℝ,
      (∀ q, 0 ≤ p q) ∧ (∑ q, p q = 1) ∧
      (∀ q, 0 < p q →
        (∀ t, t ∉ high → t ∈ q.1.endpoints) ∧
        (∀ t, ¬(t ∈ high ∧ t ∈ q.1.endpoints) → q.2 t = ∅) ∧
        (∀ t, q.2 t ⊆ (Finset.univ \ q.1.used).filter (B t)) ∧
        (∀ t ∈ high, t ∈ q.1.endpoints →
          (1 / 2 - κ) * (terminalDegree B t : ℝ) ≤ (q.2 t).card) ∧
        (∀ e ∈ q.1.endpoints, ∀ f ∈ q.1.endpoints,
          ¬q.1.graph.Reachable (.inl e) (.inl f) → Disjoint (q.2 e) (q.2 f)) ∧
        ∀ u, (Finset.univ.filter (fun t => u ∈ q.2 t)).card ≤ 2) ∧
      (∀ t u, (∑ q, if t ∈ q.1.val u then p q else 0) ≤
        if B t u then 2 / (terminalDegree B t : ℝ) else 0) ∧
      ∀ t u, ¬B t u → (∑ q, if t ∈ q.1.val u then p q else 0) = 0 := by
  obtain ⟨μ, hs, hm⟩ := exists_physical_law M B high hhigh hrow hκ hcol
  refine ⟨μ.weight, μ.nonneg, μ.total, ?_, ?_, ?_⟩
  · intro q hq
    have h := hs q hq
    exact ⟨fun t ht => q.1.low_endpoint high hhigh ht, h.inactive, h.subset_unused,
      h.large, h.separated, h.helper_multiplicity_le_two⟩
  · intro t u
    rw [literal_spoke_probability]
    simpa only [rowProbability, mul_ite, mul_one_div, mul_zero] using hm t u
  · intro t u h
    rw [literal_spoke_probability]
    exact off_incidence_probability M B μ h

/-- The same pair-valued law controls literal ambient spokes of an existing
interior-disjoint mandatory composite family. No new embedding is assumed
beyond `CompositeFamily`; its proved physical walks retain every composite. -/
theorem exists_composite_law {V : Type*} {H : SimpleGraph V}
    (M : Matching T) (B : T → U → Prop) (D : CompositeFamily M B H)
    (high : Finset T) (hhigh : ∀ t u, B t u → t ∈ high)
    (hrow : ∀ t ∈ high, 0 < terminalDegree B t) {κ : ℝ} (hκ : 0 ≤ κ)
    (hcol : ∀ u, (∑ t, rowProbability B t u) ≤ κ) :
    ∃ μ : FiniteLaw.Distribution (Outcome M B),
      (∀ q, 0 < μ.weight q → Certificate q.1 high κ q.2 ∧
        ∀ t, (D.composite t).support ⊆ (D.path q.1 (q.1.componentIndex t)).support) ∧
      ∀ t u, μ.prob (fun q => ∃ i : q.1.representatives,
        s(D.vertex (.inl t), D.vertex (.inr u)) ∈ (D.path q.1 i).edges) ≤
          2 * rowProbability B t u := by
  obtain ⟨μ, hs, hm⟩ := exists_physical_law M B high hhigh hrow hκ hcol
  refine ⟨μ, fun q hq => ⟨hs q hq, D.mandatory_support_used q.1⟩, ?_⟩
  intro t u
  simpa only [D.spoke_used_iff] using hm t u

end PhysicalPathCover.Mixed
