import Submission.E101.Stationary.StableCompact
import Submission.E101.Stationary.StableInvariant
import Submission.E101.Stationary.StableAverage

/-!
# Invariant limits of actual Følner averages of marked laws

The seed law is allowed to depend on the averaging window, but the seed's
base marginal must always be `μ`. All translates in *one* window use that
window's seed. The boundary estimate yields exact invariance of one common
stable limit under every rerooting, without any compactness or continuity of
the base action. The group need not be countable if the stated Følner
sequence is provided.
-/

namespace E101.Stationary

open MeasureTheory Topology TopologicalSpace Filter Function
open scoped Pointwise symmDiff ENNReal

variable {G ι : Type*} [Group G] [DecidableEq G]

/-- Bridge from mathlib's counting-measure Følner predicate to real boundary ratios. -/
theorem tendsto_card_symmDiff_of_isFoelner [MeasurableSpace G] [MeasurableSingletonClass G]
    {S : ι → Finset G} {l : Filter ι} (h : IsFoelner G Measure.count l (fun i ↦ (S i : Set G)))
    (g : G) : Tendsto (fun i ↦ (((g • S i) ∆ S i).card : ℝ) / (S i).card) l (𝓝 0) := by
  have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.tendsto_meas_smul_symmDiff g)
  simpa only [Function.comp_def, ← Finset.coe_smul_finset, ← Finset.coe_symmDiff,
    Measure.count_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_zero] using H

variable {X K : Type*} [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace K]
  [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Nonempty K]

/-- Equal-weight average of all rerootings of one marked law over a finite window. -/
noncomputable def rerootAverage (b : G → X → X) (T : G → X → C(K, K)) (S : Finset G)
    (p : Measure (X × K)) : Measure (X × K) :=
  finsetLawAverage S (fun g ↦ p.map (skewMap (b g) (T g)))

/-- A stable subsequential limit of the actual normalized orbit averages is invariant
under **all** group elements. The action law is in composition order (left action).
The proof estimates finite sums before passing to the limit. -/
theorem exists_invariant_stableLimit_averages (μ : Measure X) [IsProbabilityMeasure μ]
    (b : G → X → X) (T : G → X → C(K, K))
    (hb : ∀ g, MeasurePreserving (b g) μ μ) (hT : ∀ g c, Measurable fun x ↦ T g x c)
    (hact : ∀ g k, skewMap (b g) (T g) ∘ skewMap (b k) (T k) = skewMap (b (g * k)) (T (g * k)))
    (S : ℕ → Finset G) (hS : ∀ n, (S n).Nonempty)
    (hFol : ∀ g : G, Tendsto (fun n ↦ (((g • S n) ∆ S n).card : ℝ) / (S n).card) atTop (𝓝 0))
    (p : ℕ → ProbabilityMeasure (X × K)) (hp : ∀ n, (p n : Measure (X × K)).fst = μ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (X × K),
      StableLimit μ (fun n ↦ rerootAverage b T (S (s n)) (p (s n))) atTop (q : Measure (X × K)) ∧
      ∀ g, MeasurePreserving (skewMap (b g) (T g)) (q : Measure (X × K)) q := by
  let R g := skewMap (b g) (T g)
  have hm (g : G) : Measurable (R g) := measurable_skewMap (hb g).measurable (hT g)
  let r (n : ℕ) (k : G) := (p n : Measure (X × K)).map (R k)
  have hr (n : ℕ) (k : G) : (r n k).fst = μ := by
    dsimp only [r, R]
    rw [fst_map_skewMap _ (hb k).measurable (hT k), hp, (hb k).map_eq]
  let A n := finsetLawAverage (S n) (r n)
  have hA (n : ℕ) : (A n).fst = μ := by
    dsimp only [A]
    rw [Measure.fst, map_finsetLawAverage _ _ measurable_fst]
    change finsetLawAverage (S n) (fun k ↦ (r n k).fst) = μ
    simp only [hr, finsetLawAverage_const _ (hS n)]
  have hprob (n : ℕ) : IsProbabilityMeasure (A n) :=
    ⟨by rw [← Measure.fst_univ, hA, measure_univ]⟩
  let P (n : ℕ) : ProbabilityMeasure (X × K) := ⟨A n, hprob n⟩
  obtain ⟨s, hs, q, hlim⟩ := exists_stableLimit_subseq μ P hA
  change StableLimit μ (fun n ↦ A (s n)) atTop (q : Measure (X × K)) at hlim
  refine ⟨s, hs, q, hlim, fun g ↦ hlim.measurePreserving_of_tendsto_defect (hb g) (hT g) ?_⟩
  rintro F hmeas ⟨M, hM⟩
  have hF := (integrable_const (μ := μ) M).mono' hmeas.aestronglyMeasurable (ae_of_all _ hM)
  have htransport (n : ℕ) : (A n).map (R g) = finsetLawAverage (S n) (fun k ↦ r n (g * k)) := by
    dsimp only [A]
    rw [map_finsetLawAverage _ _ (hm g)]
    congr 1
    funext k
    exact (Measure.map_map (hm g) (hm k)).trans (congrArg (fun f ↦ (p n : Measure (X × K)).map f)
      (hact g k))
  refine squeeze_zero_norm' (a := fun n ↦ ((((g • S (s n)) ∆ S (s n)).card : ℝ) / (S (s n)).card) *
    ∫ x, ‖F x‖ ∂μ) (Eventually.of_forall fun n ↦ ?_) ?_
  · change ‖stableIntegral ((A (s n)).map (R g)) F - stableIntegral (A (s n)) F‖ ≤ _
    rw [htransport]
    exact norm_translateAverage_sub_le (S (s n)) g (r (s n)) (hr (s n)) hF
  · simpa only [Function.comp_apply, zero_mul] using ((hFol g).comp hs.tendsto_atTop).mul_const (∫ x, ‖F x‖ ∂μ)

end E101.Stationary
