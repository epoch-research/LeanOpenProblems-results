import FormalConjecturesUtil

/-!
# Saturating a set for a symmetric unit-step law

`hit σ A x` is the mass of steps from `x` into `A`. An almost-everywhere
independent Borel set can be enlarged to one whose members are, up to a null
set, exactly the points with zero hit mass. The enlargement scans a countable
cover by small balls, adding the still-unblocked points in each ball.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HNReg

/-- The mass of steps starting at `x` and ending in `A`. -/
noncomputable def hit (σ : Measure ℂ) (A : Set ℂ) (x : ℂ) : ℝ≥0∞ :=
  σ ((fun s ↦ x + s) ⁻¹' A)

/-- For a Borel target, the hit mass is a Borel function of the starting point. -/
theorem measurable_hit (σ : Measure ℂ) [SFinite σ] {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable (hit σ A) :=
  measurable_measure_prodMk_left (ν := σ) (measurable_add hA)

private lemma hit_eq_zero_iff {σ : Measure ℂ} {A : Set ℂ} {x : ℂ} :
    hit σ A x = 0 ↔ ∀ᵐ s ∂σ, x + s ∉ A :=
  measure_eq_zero_iff_ae_notMem

/-- Fubini identifies a.e. vanishing of the hit mass on `A` with absence of
`A`-to-`D` incidences for a.e. pair of starting point and step. -/
private lemma ae_hit_zero_iff {σ : Measure ℂ} [SFinite σ] {A D : Set ℂ}
    (hA : MeasurableSet A) (hD : MeasurableSet D) :
    (∀ᵐ x ∂volume, x ∈ A → hit σ D x = 0) ↔
      ∀ᵐ p : ℂ × ℂ ∂volume.prod σ, ¬ (p.1 ∈ A ∧ p.1 + p.2 ∈ D) := by
  have hm : MeasurableSet {p : ℂ × ℂ | ¬ (p.1 ∈ A ∧ p.1 + p.2 ∈ D)} :=
    ((measurable_fst hA).inter (measurable_add hD)).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  constructor
  · intro h
    filter_upwards [h] with x hx
    by_cases hxA : x ∈ A
    · exact (hit_eq_zero_iff.mp (hx hxA)).mono fun _ hs hp ↦ hs hp.2
    · exact .of_forall fun _ hp ↦ hxA hp.1
  · intro h
    filter_upwards [h] with x hx hxA
    exact hit_eq_zero_iff.mpr (hx.mono fun _ hs hxs ↦ hs ⟨hxA, hxs⟩)

/-- Reverse the step while moving its base point to the other endpoint. -/
private lemma ae_hit_zero_symm {σ : Measure ℂ} [SFinite σ]
    (hsymm : Measure.map (fun z : ℂ ↦ -z) σ = σ) {A D : Set ℂ}
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (h : ∀ᵐ x ∂volume, x ∈ A → hit σ D x = 0) :
    ∀ᵐ x ∂volume, x ∈ D → hit σ A x = 0 := by
  have hneg : MeasurePreserving (fun s : ℂ ↦ -s) σ σ := ⟨measurable_neg, hsymm⟩
  have hflip : MeasurePreserving (fun p : ℂ × ℂ ↦ (p.1 + p.2, -p.2))
      (volume.prod σ) (volume.prod σ) :=
    ((MeasurePreserving.id volume).prod hneg).comp (measurePreserving_add_prod volume σ)
  apply (ae_hit_zero_iff hD hA).mpr
  have hp := (ae_hit_zero_iff hA hD).mp h
  filter_upwards [hflip.quasiMeasurePreserving.ae hp] with p hrev hbad
  exact hrev ⟨hbad.2, by simpa only [add_neg_cancel_right] using hbad.1⟩

/-- The points in a small ball which are not blocked by `A`. -/
private noncomputable def eligible (σ : Measure ℂ) (A : Set ℂ) (c : ℂ) : Set ℂ :=
  Metric.ball c (1 / 3) ∩ {x | hit σ A x = 0}

private lemma measurableSet_eligible (σ : Measure ℂ) [SFinite σ] {A : Set ℂ}
    (hA : MeasurableSet A) (c : ℂ) : MeasurableSet (eligible σ A c) :=
  Metric.isOpen_ball.measurableSet.inter (measurableSet_eq_fun (measurable_hit σ hA) measurable_const)

/-- No unit step can join two points in the same radius-`1/3` ball. -/
private lemma hit_eligible_eq_zero {σ : Measure ℂ} (hunit : ∀ᵐ s ∂σ, ‖s‖ = 1)
    {A : Set ℂ} {c x : ℂ} (hx : x ∈ eligible σ A c) : hit σ (eligible σ A c) x = 0 := by
  apply hit_eq_zero_iff.mpr
  filter_upwards [hunit] with s hs hxs
  have hlt := (dist_triangle_right (x + s) x c).trans_lt
    (add_lt_add (Metric.mem_ball.mp hxs.1) (Metric.mem_ball.mp hx.1))
  norm_num [dist_eq_norm, hs] at hlt

private lemma ae_hit_zero_enlarge {σ : Measure ℂ} [SFinite σ]
    (hsymm : Measure.map (fun z : ℂ ↦ -z) σ = σ) (hunit : ∀ᵐ s ∂σ, ‖s‖ = 1)
    {A : Set ℂ} (hA : MeasurableSet A) (hind : ∀ᵐ x ∂volume, x ∈ A → hit σ A x = 0)
    (c : ℂ) : ∀ᵐ x ∂volume, x ∈ A ∪ eligible σ A c → hit σ (A ∪ eligible σ A c) x = 0 := by
  have hout : ∀ᵐ x ∂volume, x ∈ eligible σ A c → hit σ A x = 0 :=
    .of_forall fun _ hx ↦ hx.2
  have hin := ae_hit_zero_symm hsymm (measurableSet_eligible σ hA c) hA hout
  filter_upwards [hind, hin] with x hxA hxE hx
  rcases hx with hx | hx
  · exact measure_union_null (hxA hx) (hxE hx)
  · exact measure_union_null hx.2 (hit_eligible_eq_zero hunit hx)

private lemma hit_zero_of_subset {σ : Measure ℂ} {A D : Set ℂ} {x : ℂ}
    (hAD : A ⊆ D) (h : hit σ D x = 0) : hit σ A x = 0 :=
  measure_mono_null (preimage_mono hAD) h

/-- Independence passes to an increasing countable union: for `x ∈ C n`, the
hit mass of each `C m` is bounded by that of `C (max n m)` at `x`. -/
private lemma ae_hit_zero_iUnion {σ : Measure ℂ} {C : ℕ → Set ℂ} (hC : Monotone C)
    (hind : ∀ n, ∀ᵐ x ∂volume, x ∈ C n → hit σ (C n) x = 0) :
    ∀ᵐ x ∂volume, x ∈ ⋃ n, C n → hit σ (⋃ n, C n) x = 0 := by
  filter_upwards [ae_all_iff.mpr hind] with x hx hxU
  obtain ⟨n, hxn⟩ := mem_iUnion.mp hxU
  rw [hit, preimage_iUnion]
  apply measure_iUnion_null
  intro m
  exact hit_zero_of_subset (hC (le_max_right n m)) (hx (max n m) (hC (le_max_left n m) hxn))

/-- Every a.e. independent Borel set for a symmetric unit-step law is contained
in a saturated Borel set: almost everywhere, membership is equivalent to zero
hit mass. -/
theorem exists_saturated (σ : Measure ℂ) [IsProbabilityMeasure σ]
    (hsymm : Measure.map (fun z : ℂ ↦ -z) σ = σ) (hunit : ∀ᵐ s ∂σ, ‖s‖ = 1)
    (A : Set ℂ) (hA : MeasurableSet A) (hind : ∀ᵐ x ∂volume, x ∈ A → hit σ A x = 0) :
    ∃ B : Set ℂ, MeasurableSet B ∧ A ⊆ B ∧ (∀ᵐ x ∂volume, x ∈ B ↔ hit σ B x = 0) := by
  let C : ℕ → Set ℂ := Nat.rec A fun n D ↦ D ∪ eligible σ D (TopologicalSpace.denseSeq ℂ n)
  have hC (n : ℕ) : MeasurableSet (C n) ∧ (∀ᵐ x ∂volume, x ∈ C n → hit σ (C n) x = 0) := by
    induction n with
    | zero => exact ⟨hA, hind⟩
    | succ n ih =>
      exact ⟨ih.1.union (measurableSet_eligible σ ih.1 _), ae_hit_zero_enlarge hsymm hunit ih.1 ih.2 _⟩
  have hmono : Monotone C := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  refine ⟨⋃ n, C n, MeasurableSet.iUnion (fun n ↦ (hC n).1), subset_iUnion C 0, ?_⟩
  filter_upwards [ae_hit_zero_iUnion hmono (fun n ↦ (hC n).2)] with x hx
  refine ⟨hx, fun hz ↦ ?_⟩
  -- `x` was already unblocked at the stage whose ball contains it.
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq ℂ)
    x (1 / 3) (by norm_num)
  refine mem_iUnion.mpr ⟨n + 1, Or.inr ?_⟩
  exact ⟨Metric.mem_ball.mpr hn, hit_zero_of_subset (subset_iUnion C n) hz⟩

end HNReg
