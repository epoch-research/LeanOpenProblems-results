import Submission.Maynard.GreedyDifferenceCover
import Submission.Maynard.LimitGeometry

/-!
# Sharp finite-interval measure from ordered greedy covering

A local `k`-position difference property on `[0,η]`, closedness, and the
inclusion of zero force measure at least `η/(k-1)` in that *same* interval.
A finite net and an ordered greedy selection use only right translates,
avoiding the factor two lost by an absolute-difference cover.  This is a
purely geometric theorem; it asserts no new prime-distribution input.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.OrderedLocalDensity

open Maynard.LimitGeometry Maynard.GreedyDifferenceCover

/-- Ordered finite nets yield a covering by at most `k-1` right translates
of any open neighborhood of the good differences in the local interval. -/
theorem local_ordered_open_cover {S : Set ℝ} {η : ℝ} {k : ℕ}
    (hclosed : IsClosed S)
    (hzero : (0 : ℝ) ∈ S) (hlocal : LocalDifferenceProperty S η k)
    (U : Set ℝ) (hopen : IsOpen U) (hsub : S ∩ Set.Icc 0 η ⊆ U) :
    ∃ T : Finset ℝ, T.card < k ∧
      (∀ t ∈ T, 0 ≤ t ∧ t ≤ η) ∧
      (∀ x ∈ Set.Icc 0 η, ∃ t ∈ T, x - t ∈ U) := by
  classical
  let K : Set ℝ := S ∩ Set.Icc 0 η
  have hKclosed : IsClosed K := hclosed.inter isClosed_Icc
  have hKcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed Set.inter_subset_right
  obtain ⟨δ, hδ, hthick⟩ := hKcompact.exists_thickening_subset_open hopen hsub
  obtain ⟨A, hAI, hAfinite, hAnet⟩ := finite_cover_balls_of_compact (s := Set.Icc (0 : ℝ) η)
    isCompact_Icc hδ
  let F : Finset ℝ := hAfinite.toFinset
  have hF (a : ℝ) : a ∈ F ↔ a ∈ A := by simp [F]
  obtain ⟨T, hTF, havoid, hcover⟩ := exists_greedy_cover (fun a b : ℝ => b - a ∈ S) F
  have hbound : ∀ t ∈ T, 0 ≤ t ∧ t ≤ η := by
    intro t ht
    exact hAI ((hF t).1 (hTF ht))
  have hcard : T.card < k := by
    by_contra hn
    obtain ⟨V, hVT, hVcard⟩ := Finset.exists_subset_card_eq (show k ≤ T.card by omega)
    have hVbound : ∀ v ∈ V, 0 ≤ v ∧ v ≤ η := fun v hv => hbound v (hVT hv)
    obtain ⟨a, ha, b, hb, hab, hdiff⟩ := hlocal V hVcard hVbound
    exact havoid a (hVT ha) b (hVT hb) hab hdiff
  refine ⟨T, hcard, hbound, ?_⟩
  intro x hx
  obtain ⟨a, ha, hdist⟩ := Set.mem_iUnion₂.mp (hAnet hx)
  have haF : a ∈ F := (hF a).2 ha
  have haI : a ∈ Set.Icc 0 η := hAI ha
  have hdist' : dist x a < δ := hdist
  have hex : ∃ t ∈ T, t ≤ a ∧ a - t ∈ S := by
    rcases hcover a haF with haT | ⟨t, ht, hta, hrel⟩
    · refine ⟨a, haT, le_rfl, ?_⟩
      simpa using hzero
    · exact ⟨t, ht, hta.le, hrel⟩
  obtain ⟨t, ht, hta, hdS⟩ := hex
  have htI := hbound t ht
  have hdK : a - t ∈ K := by
    refine ⟨hdS, ?_⟩
    exact ⟨sub_nonneg.mpr hta, by linarith [haI.2, htI.1]⟩
  have hthick' : x - t ∈ Metric.thickening δ K := by
    apply Metric.mem_thickening_iff.mpr
    refine ⟨a - t, hdK, ?_⟩
    simpa only [dist_sub_right] using hdist'
  exact ⟨t, ht, hthick hthick'⟩

/-- The optimal finite-interval measure bound from an ordered greedy cover. -/
theorem local_difference_measure_sharp {S : Set ℝ} {η : ℝ} {k : ℕ}
    (hclosed : IsClosed S) (hη : 0 ≤ η) (hk : 2 ≤ k)
    (hzero : (0 : ℝ) ∈ S) (hlocal : LocalDifferenceProperty S η k) :
    η ≤ ((k - 1 : ℕ) : ℝ) *
      (volume : Measure ℝ).real (S ∩ Set.Icc 0 η) := by
  classical
  let K : Set ℝ := S ∩ Set.Icc 0 η
  have hKclosed : IsClosed K := hclosed.inter isClosed_Icc
  have hKcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed Set.inter_subset_right
  have hKfinite : (volume : Measure ℝ) K ≠ ∞ := hKcompact.measure_lt_top.ne
  let a : ℝ := ((k - 1 : ℕ) : ℝ)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast (show 0 < k - 1 by omega)
  apply le_of_forall_pos_le_add
  intro ε hε
  let e : ℝ := ε / (a + 1)
  have he : 0 < e := by dsimp [e]; positivity
  have he_ne : ENNReal.ofReal e ≠ 0 := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨U, hKU, hUopen, hUvol⟩ := hKcompact.exists_isOpen_lt_add
    (μ := (volume : Measure ℝ)) he_ne
  have hsumfinite : (volume : Measure ℝ) K + ENNReal.ofReal e ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hKfinite, ENNReal.ofReal_ne_top⟩
  have hUfinite : (volume : Measure ℝ) U ≠ ∞ := ne_top_of_le_ne_top hsumfinite hUvol.le
  have hUreal : (volume : Measure ℝ).real U < (volume : Measure ℝ).real K + e := by
    have h := (ENNReal.toReal_lt_toReal hUfinite hsumfinite).2 hUvol
    simpa only [measureReal_def, ENNReal.toReal_add hKfinite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal he.le] using h
  obtain ⟨T, hcard, hbound, hcover⟩ :=
    local_ordered_open_cover hclosed hzero hlocal U hUopen hKU
  let D : ℝ → Set ℝ := fun t => Set.Icc 0 η ∩ ((fun y : ℝ => t + y) '' U)
  let V : Set ℝ := ⋃ t ∈ T, D t
  have hVsub : V ⊆ Set.Icc 0 η := by
    intro x hx
    obtain ⟨t, ht, hD⟩ := Set.mem_iUnion₂.mp hx
    exact hD.1
  have hVfinite : (volume : Measure ℝ) V ≠ ∞ := by
    exact (lt_of_le_of_lt (measure_mono hVsub)
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne
  have hsubset : Set.Icc 0 η ⊆ V := by
    intro x hx
    obtain ⟨t, ht, hxU⟩ := hcover x hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨t, ht, hx, x - t, hxU, ?_⟩
    ring
  have htrans (t : ℝ) : (volume : Measure ℝ) ((fun y : ℝ => t + y) '' U) =
      (volume : Measure ℝ) U := by
    rw [Set.image_add_left, measure_preimage_add]
  have hD (t : ℝ) : (volume : Measure ℝ).real (D t) ≤ (volume : Measure ℝ).real U := by
    have hf : (volume : Measure ℝ) ((fun y : ℝ => t + y) '' U) ≠ ∞ := by
      rw [htrans]
      exact hUfinite
    have h := measureReal_mono (μ := (volume : Measure ℝ))
      (s₁ := D t) (s₂ := (fun y : ℝ => t + y) '' U) Set.inter_subset_right hf
    simpa only [measureReal_def, htrans] using h
  have hlen : (volume : Measure ℝ).real (Set.Icc 0 η) = η := by
    simp only [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hη]
  have hcardR : (T.card : ℝ) ≤ a := by
    dsimp [a]
    exact_mod_cast (show T.card ≤ k - 1 by omega)
  have hcov : η ≤ a * (volume : Measure ℝ).real U := by
    calc
      η = (volume : Measure ℝ).real (Set.Icc 0 η) := hlen.symm
      _ ≤ (volume : Measure ℝ).real V := measureReal_mono hsubset hVfinite
      _ ≤ ∑ t ∈ T, (volume : Measure ℝ).real (D t) :=
        measureReal_biUnion_finset_le T D
      _ ≤ ∑ _t ∈ T, (volume : Measure ℝ).real U :=
        Finset.sum_le_sum (fun t ht => hD t)
      _ = (T.card : ℝ) * (volume : Measure ℝ).real U := by simp
      _ ≤ a * (volume : Measure ℝ).real U :=
        mul_le_mul_of_nonneg_right hcardR measureReal_nonneg
  have he' : a * e ≤ ε := by
    dsimp [e]
    have hdiv : a / (a + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hdiv hε.le
    calc
      a * (ε / (a + 1)) = (a / (a + 1)) * ε := by ring
      _ ≤ 1 * ε := hmul
      _ = ε := one_mul ε
  change η ≤ a * (volume : Measure ℝ).real K + ε
  nlinarith [mul_le_mul_of_nonneg_left hUreal.le ha.le]

#print axioms local_ordered_open_cover
#print axioms local_difference_measure_sharp

end Maynard.OrderedLocalDensity
