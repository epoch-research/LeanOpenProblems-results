import Submission.Maynard.SharpPrimeDifference
import Submission.Maynard.PintzInterval

/-!
# Finite-difference property and positive density

We formalize the geometric covering argument behind a standard consequence
of Banks--Freiberg--Maynard: a global `k`-position difference property
forces lower asymptotic density at least `1/(k-1)`.  Applying the argument to
our verified global 1,730-position property gives this consequence for
normalized differences of arbitrary primes.  Applying it to consecutive
prime gaps would require a separate, currently unproved global arithmetic
input; that hypothesis remains explicit below.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.DifferenceDensity

open Maynard.FullGapObstruction Maynard.PrimeDifferenceLimits

/-- A finite set with no positive pair difference in `S`. -/
def DifferenceFree (S : Set ℝ) (T : Finset ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → y - x ∉ S

/-- A global `k`-position difference property bounds every difference-free
finite set by `k-1`. -/
theorem card_lt_of_differenceFree {S : Set ℝ} {k : ℕ}
    (hglobal : GlobalDifferenceProperty S k) {T : Finset ℝ}
    (hfree : DifferenceFree S T) : T.card < k := by
  by_contra hn
  have hk : k ≤ T.card := by omega
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hk
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := hglobal U hUcard
  exact hfree x (hUT hx) y (hUT hy) hxy hdiff

/-- A maximal difference-free finite set on the nonnegative half-line
provides a finite set of translates that covers every sufficiently large
real number. -/
theorem exists_finite_translate_cover {S : Set ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hglobal : GlobalDifferenceProperty S k) :
    ∃ T : Finset ℝ, T.Nonempty ∧ T.card < k ∧
      (∀ t ∈ T, 0 ≤ t) ∧
      ∀ x : ℝ, (∀ t ∈ T, t < x) → ∃ t ∈ T, x - t ∈ S := by
  classical
  let P : ℕ → Prop := fun m => ∃ T : Finset ℝ,
    T.card = m ∧ (∀ t ∈ T, 0 ≤ t) ∧ DifferenceFree S T
  have hP1 : P 1 := by
    refine ⟨{0}, by simp, ?_, ?_⟩
    · intro t ht
      have ht' : t = 0 := Finset.mem_singleton.mp ht
      rw [ht']
    · intro x hx y hy hxy
      simp only [Finset.mem_singleton] at hx hy
      subst x
      subst y
      exact (lt_irrefl (0 : ℝ) hxy).elim
  let m := Nat.findGreatest P (k - 1)
  have hmpos : 1 ≤ m := Nat.le_findGreatest (by omega : 1 ≤ k - 1) hP1
  have hmle : m ≤ k - 1 := Nat.findGreatest_le _
  have hPm : P m := Nat.findGreatest_spec (by omega : 1 ≤ k - 1) hP1
  obtain ⟨T, hcard, hnonneg, hfree⟩ := hPm
  have hT : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hlt : T.card < k := by rw [hcard]; omega
  refine ⟨T, hT, hlt, hnonneg, ?_⟩
  intro x hx
  by_contra hn
  push Not at hn
  have hxnot : x ∉ T := by
    intro hxT
    exact (lt_irrefl x) (hx x hxT)
  have hxnonneg : 0 ≤ x := by
    obtain ⟨t, ht⟩ := hT
    exact (hnonneg t ht).trans (hx t ht).le
  have hfree' : DifferenceFree S (insert x T) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with haeq | haT
    · subst a
      rcases Finset.mem_insert.mp hb with hbeq | hbT
      · subst b
        exact (lt_irrefl x hab).elim
      · exact (not_lt_of_ge (hx b hbT).le hab).elim
    · rcases Finset.mem_insert.mp hb with hbeq | hbT
      · subst b
        exact hn a haT
      · exact hfree a haT b hbT hab
  have hcard' : (insert x T).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hxnot, hcard]
  have hnonneg' : ∀ t ∈ insert x T, 0 ≤ t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hxnonneg
    · exact hnonneg t ht
  have hnewlt : (insert x T).card < k := card_lt_of_differenceFree hglobal hfree'
  have hmb : m + 1 ≤ k - 1 := by omega
  have hnotP : ¬ P (m + 1) := by
    apply Nat.findGreatest_is_greatest (P := P) (n := k - 1)
    · change m < m + 1
      omega
    · exact hmb
  exact hnotP ⟨insert x T, hcard', hnonneg', hfree'⟩

/-- A global `k`-position difference property forces asymptotic lower
Lebesgue density at least `1/(k-1)`.  The explicit finite-offset inequality
avoids any hidden limit or measurability assumption. -/
theorem global_difference_density {S : Set ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hglobal : GlobalDifferenceProperty S k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, B ≤ M →
      M - B ≤ ((k - 1 : ℕ) : ℝ) *
        (volume : Measure ℝ).real (S ∩ Set.Icc 0 M) := by
  classical
  obtain ⟨T, hT, hcard, hnonneg, hcover⟩ := exists_finite_translate_cover hk hglobal
  let B : ℝ := T.max' hT + 1
  have hmax0 : 0 ≤ T.max' hT := hnonneg _ (Finset.max'_mem T hT)
  have hB0 : 0 ≤ B := by dsimp [B]; linarith
  refine ⟨B, hB0, ?_⟩
  intro M hM
  let A : Set ℝ := S ∩ Set.Icc 0 M
  let D : ℝ → Set ℝ := fun t => Set.Ioc B M ∩ ((fun y : ℝ => t + y) '' A)
  let U : Set ℝ := ⋃ t ∈ T, D t
  have hAfinite : (volume : Measure ℝ) A ≠ ∞ := by
    have hsub : A ⊆ Set.Icc (0 : ℝ) M := Set.inter_subset_right
    exact (lt_of_le_of_lt (measure_mono hsub)
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne
  have hUsub : U ⊆ Set.Icc B M := by
    intro x hx
    obtain ⟨t, ht, hD⟩ := Set.mem_iUnion₂.mp hx
    have hxI : x ∈ Set.Ioc B M := hD.1
    exact ⟨hxI.1.le, hxI.2⟩
  have hUfinite : (volume : Measure ℝ) U ≠ ∞ := by
    exact (lt_of_le_of_lt (measure_mono hUsub)
      (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ)))).ne
  have hsubset : Set.Ioc B M ⊆ U := by
    intro x hx
    have hlt : ∀ t ∈ T, t < x := by
      intro t ht
      have hmax : t ≤ T.max' hT := Finset.le_max' T t ht
      dsimp [B] at hx
      linarith [hx.1]
    obtain ⟨t, ht, hdiff⟩ := hcover x hlt
    have hdist : x - t ∈ A := by
      refine ⟨hdiff, ?_⟩
      have ht0 : 0 ≤ t := hnonneg t ht
      have htx := hlt t ht
      exact ⟨by linarith, by linarith [hx.2]⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨t, ht, hx, x - t, hdist, ?_⟩
    ring
  have htrans (t : ℝ) : (volume : Measure ℝ) ((fun y : ℝ => t + y) '' A) =
      (volume : Measure ℝ) A := by
    rw [Set.image_add_left, measure_preimage_add]
  have hD (t : ℝ) : (volume : Measure ℝ).real (D t) ≤ (volume : Measure ℝ).real A := by
    have htransfinite : (volume : Measure ℝ) ((fun y : ℝ => t + y) '' A) ≠ ∞ := by
      rw [htrans]
      exact hAfinite
    have h := measureReal_mono (μ := (volume : Measure ℝ))
      (s₁ := D t) (s₂ := (fun y : ℝ => t + y) '' A) Set.inter_subset_right htransfinite
    simpa only [measureReal_def, htrans] using h
  have hlen : (volume : Measure ℝ).real (Set.Ioc B M) = M - B := by
    simp only [measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hM)]
  have hcardR : (T.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show T.card ≤ k - 1 by omega)
  calc
    M - B = (volume : Measure ℝ).real (Set.Ioc B M) := hlen.symm
    _ ≤ (volume : Measure ℝ).real U := measureReal_mono hsubset hUfinite
    _ ≤ ∑ t ∈ T, (volume : Measure ℝ).real (D t) :=
      measureReal_biUnion_finset_le T D
    _ ≤ ∑ _t ∈ T, (volume : Measure ℝ).real A :=
      Finset.sum_le_sum (fun t ht => hD t)
    _ = (T.card : ℝ) * (volume : Measure ℝ).real A := by simp
    _ ≤ ((k - 1 : ℕ) : ℝ) * (volume : Measure ℝ).real A :=
      mul_le_mul_of_nonneg_right hcardR measureReal_nonneg

/-- At least asymptotically `1/1729` of the positive real line consists of
finite limits of normalized differences of two primes, with no requirement
that the primes be consecutive. -/
theorem primeDifference_density :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, B ≤ M →
      M - B ≤ (1729 : ℝ) *
        (volume : Measure ℝ).real (primeDifferenceLimitSet ∩ Set.Icc 0 M) := by
  simpa using global_difference_density (S := primeDifferenceLimitSet) (k := 1730)
    (by norm_num) Maynard.SharpPrimeDifference.primeDifference_global_differences

/-- The same geometric implication for consecutive gaps.  The global
nine-position premise is *not* proved in this project. -/
theorem consecutive_gap_density_of_global_nine
    (hglobal : GlobalDifferenceProperty Erdos5.limitPointSet 9) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, B ≤ M →
      M - B ≤ (8 : ℝ) *
        (volume : Measure ℝ).real (Erdos5.limitPointSet ∩ Set.Icc 0 M) := by
  simpa using global_difference_density (S := Erdos5.limitPointSet) (k := 9)
    (by norm_num) hglobal

/-- The unconditional Pintz interval gives the actual consecutive-gap
limit set positive Lebesgue measure. -/
theorem consecutive_gap_limit_set_volume_pos :
    0 < (volume : Measure ℝ) Erdos5.limitPointSet := by
  obtain ⟨c, hc, hsub⟩ := Maynard.PintzInterval.initial_interval
  have hvol : 0 < (volume : Measure ℝ) (Set.Icc (0 : ℝ) c) := by
    rw [Real.volume_Icc]
    simpa using ENNReal.ofReal_pos.mpr hc
  exact hvol.trans_le (measure_mono hsub)

/-- In particular, there are uncountably many finite consecutive normalized
prime-gap limit points. -/
theorem consecutive_gap_limit_set_uncountable : ¬ Erdos5.limitPointSet.Countable := by
  intro hcount
  have hz := hcount.measure_zero (volume : Measure ℝ)
  have hp := consecutive_gap_limit_set_volume_pos
  rw [hz] at hp
  exact (lt_irrefl 0) hp

#print axioms card_lt_of_differenceFree
#print axioms exists_finite_translate_cover
#print axioms global_difference_density
#print axioms primeDifference_density
#print axioms consecutive_gap_density_of_global_nine
#print axioms consecutive_gap_limit_set_volume_pos
#print axioms consecutive_gap_limit_set_uncountable

end Maynard.DifferenceDensity
