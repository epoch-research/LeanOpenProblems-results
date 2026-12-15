import Submission.Maynard.DifferenceDensity
import Submission.Maynard.SharpConsecutive

/-!
# A quantitative local measure consequence for consecutive gaps

A finite-difference property on a fixed interval admits a finite maximal
independent set.  Its positive and negative translates cover the interval,
yielding a lower bound for the measure of the difference set in that very
interval.  Applied to the 1,730-position consecutive-gap theorem, this gives
a definite positive limit point in terms of the constructed sharp window.
No numerical lower bound for that window is claimed.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.LocalDensity

open Maynard.LimitGeometry Maynard.DifferenceDensity Maynard.SharpConsecutive

/-- A difference-free finite subset of the local window has fewer than `k`
points. -/
theorem card_lt_of_local_differenceFree {S : Set ℝ} {η : ℝ} {k : ℕ}
    (hlocal : LocalDifferenceProperty S η k) {T : Finset ℝ}
    (hbound : ∀ t ∈ T, 0 ≤ t ∧ t ≤ η) (hfree : DifferenceFree S T) :
    T.card < k := by
  by_contra hn
  have hk : k ≤ T.card := by omega
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hk
  have hUb : ∀ t ∈ U, 0 ≤ t ∧ t ≤ η := fun t ht => hbound t (hUT ht)
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := hlocal U hUcard hUb
  exact hfree x (hUT hx) y (hUT hy) hxy hdiff

/-- A maximal local difference-free set gives an absolute-difference cover
of the whole interval.  Zero is included so that points of the maximal set
itself are covered as well. -/
theorem exists_local_absolute_cover {S : Set ℝ} {η : ℝ} {k : ℕ}
    (hη : 0 ≤ η) (hk : 2 ≤ k) (hzero : (0 : ℝ) ∈ S)
    (hlocal : LocalDifferenceProperty S η k) :
    ∃ T : Finset ℝ, T.Nonempty ∧ T.card < k ∧
      (∀ t ∈ T, 0 ≤ t ∧ t ≤ η) ∧
      ∀ x ∈ Set.Icc 0 η, ∃ t ∈ T, |x - t| ∈ S := by
  classical
  let P : ℕ → Prop := fun m => ∃ T : Finset ℝ,
    T.card = m ∧ (∀ t ∈ T, 0 ≤ t ∧ t ≤ η) ∧ DifferenceFree S T
  have hP1 : P 1 := by
    refine ⟨{0}, by simp, ?_, ?_⟩
    · intro t ht
      have ht' : t = 0 := Finset.mem_singleton.mp ht
      subst t
      exact ⟨le_rfl, hη⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_singleton] at hx hy
      subst x
      subst y
      exact (lt_irrefl (0 : ℝ) hxy).elim
  let m := Nat.findGreatest P (k - 1)
  have hmpos : 1 ≤ m := Nat.le_findGreatest (by omega : 1 ≤ k - 1) hP1
  have hmle : m ≤ k - 1 := Nat.findGreatest_le _
  have hPm : P m := Nat.findGreatest_spec (by omega : 1 ≤ k - 1) hP1
  obtain ⟨T, hcard, hbound, hfree⟩ := hPm
  have hT : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hlt : T.card < k := by rw [hcard]; omega
  refine ⟨T, hT, hlt, hbound, ?_⟩
  intro x hx
  by_cases hxT : x ∈ T
  · exact ⟨x, hxT, by simpa using hzero⟩
  · by_contra hn
    push Not at hn
    have hfree' : DifferenceFree S (insert x T) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with haeq | haT
      · subst a
        rcases Finset.mem_insert.mp hb with hbeq | hbT
        · subst b
          exact (lt_irrefl x hab).elim
        · have heq : |x - b| = b - x := by
            rw [abs_of_nonpos (by linarith)]
            ring
          rw [← heq]
          exact hn b hbT
      · rcases Finset.mem_insert.mp hb with hbeq | hbT
        · subst b
          have heq : |x - a| = x - a := abs_of_nonneg (by linarith)
          rw [← heq]
          exact hn a haT
        · exact hfree a haT b hbT hab
    have hcard' : (insert x T).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hxT, hcard]
    have hbound' : ∀ t ∈ insert x T, 0 ≤ t ∧ t ≤ η := by
      intro t ht
      rcases Finset.mem_insert.mp ht with hteq | htT
      · subst t
        exact hx
      · exact hbound t htT
    have hnewlt : (insert x T).card < k :=
      card_lt_of_local_differenceFree hlocal hbound' hfree'
    have hmb : m + 1 ≤ k - 1 := by omega
    have hnotP : ¬ P (m + 1) := by
      apply Nat.findGreatest_is_greatest (P := P) (n := k - 1)
      · change m < m + 1
        omega
      · exact hmb
    exact hnotP ⟨insert x T, hcard', hbound', hfree'⟩

/-- Translation and reflection both preserve Lebesgue volume. -/
theorem volume_image_sub_left (t : ℝ) (A : Set ℝ) :
    (volume : Measure ℝ) ((fun y : ℝ => t - y) '' A) = (volume : Measure ℝ) A := by
  rw [Set.image_sub_left]
  have heq : (fun x : ℝ => -x + t) ⁻¹' A =
      (fun x : ℝ => (-1 : ℝ) * x) ⁻¹' ((fun y : ℝ => t + y) ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, neg_one_mul, add_comm]
  rw [heq, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add]
  norm_num

/-- A local `k`-position difference property and `0 ∈ S` force a definite
amount of Lebesgue measure in the same interval. -/
theorem local_difference_measure {S : Set ℝ} {η : ℝ} {k : ℕ}
    (hη : 0 ≤ η) (hk : 2 ≤ k) (hzero : (0 : ℝ) ∈ S)
    (hlocal : LocalDifferenceProperty S η k) :
    η ≤ 2 * ((k - 1 : ℕ) : ℝ) *
      (volume : Measure ℝ).real (S ∩ Set.Icc 0 η) := by
  classical
  obtain ⟨T, hT, hcard, hbound, hcover⟩ :=
    exists_local_absolute_cover hη hk hzero hlocal
  let A : Set ℝ := S ∩ Set.Icc 0 η
  let plus : ℝ → Set ℝ := fun t => (fun y : ℝ => t + y) '' A
  let minus : ℝ → Set ℝ := fun t => (fun y : ℝ => t - y) '' A
  let D : ℝ → Set ℝ := fun t => Set.Icc 0 η ∩ (plus t ∪ minus t)
  let U : Set ℝ := ⋃ t ∈ T, D t
  have hAfinite : (volume : Measure ℝ) A ≠ ∞ := by
    have hsub : A ⊆ Set.Icc (0 : ℝ) η := Set.inter_subset_right
    exact (lt_of_le_of_lt (measure_mono hsub)
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne
  have hUsub : U ⊆ Set.Icc 0 η := by
    intro x hx
    obtain ⟨t, ht, hD⟩ := Set.mem_iUnion₂.mp hx
    exact hD.1
  have hUfinite : (volume : Measure ℝ) U ≠ ∞ := by
    exact (lt_of_le_of_lt (measure_mono hUsub)
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne
  have hsubset : Set.Icc 0 η ⊆ U := by
    intro x hx
    obtain ⟨t, ht, hdiff⟩ := hcover x hx
    have htI := hbound t ht
    have habs : |x - t| ≤ η := abs_le.mpr ⟨by linarith [hx.1, htI.2],
      by linarith [hx.2, htI.1]⟩
    have hA : |x - t| ∈ A := ⟨hdiff, abs_nonneg _, habs⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨t, ht, hx, ?_⟩
    by_cases htx : t ≤ x
    · left
      refine ⟨|x - t|, hA, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr htx)]
      ring
    · right
      refine ⟨|x - t|, hA, ?_⟩
      rw [abs_of_nonpos (by linarith)]
      ring
  have hplus (t : ℝ) : (volume : Measure ℝ) (plus t) = (volume : Measure ℝ) A := by
    dsimp [plus]
    rw [Set.image_add_left, measure_preimage_add]
  have hminus (t : ℝ) : (volume : Measure ℝ) (minus t) = (volume : Measure ℝ) A :=
    volume_image_sub_left t A
  have hD (t : ℝ) : (volume : Measure ℝ).real (D t) ≤
      2 * (volume : Measure ℝ).real A := by
    have hpfinite : (volume : Measure ℝ) (plus t) < ∞ := by
      rw [hplus]
      exact lt_top_iff_ne_top.mpr hAfinite
    have hmfinite : (volume : Measure ℝ) (minus t) < ∞ := by
      rw [hminus]
      exact lt_top_iff_ne_top.mpr hAfinite
    have hUnion : (volume : Measure ℝ) (plus t ∪ minus t) ≠ ∞ :=
      (measure_union_lt_top hpfinite hmfinite).ne
    calc
      _ ≤ (volume : Measure ℝ).real (plus t ∪ minus t) :=
        measureReal_mono Set.inter_subset_right hUnion
      _ ≤ (volume : Measure ℝ).real (plus t) + (volume : Measure ℝ).real (minus t) :=
        measureReal_union_le _ _
      _ = 2 * (volume : Measure ℝ).real A := by
        simp only [measureReal_def, hplus, hminus]
        ring
  have hlen : (volume : Measure ℝ).real (Set.Icc 0 η) = η := by
    simp only [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hη]
  have hcardR : (T.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show T.card ≤ k - 1 by omega)
  calc
    η = (volume : Measure ℝ).real (Set.Icc 0 η) := hlen.symm
    _ ≤ (volume : Measure ℝ).real U := measureReal_mono hsubset hUfinite
    _ ≤ ∑ t ∈ T, (volume : Measure ℝ).real (D t) :=
      measureReal_biUnion_finset_le T D
    _ ≤ ∑ _t ∈ T, 2 * (volume : Measure ℝ).real A :=
      Finset.sum_le_sum (fun t ht => hD t)
    _ = (T.card : ℝ) * (2 * (volume : Measure ℝ).real A) := by simp
    _ ≤ ((k - 1 : ℕ) : ℝ) * (2 * (volume : Measure ℝ).real A) :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = 2 * ((k - 1 : ℕ) : ℝ) * (volume : Measure ℝ).real A := by ring

#print axioms card_lt_of_local_differenceFree
#print axioms exists_local_absolute_cover
#print axioms volume_image_sub_left
#print axioms local_difference_measure

end Maynard.LocalDensity
