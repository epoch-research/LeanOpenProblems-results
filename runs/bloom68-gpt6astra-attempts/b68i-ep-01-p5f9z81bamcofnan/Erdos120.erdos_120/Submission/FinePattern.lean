import Submission.Covering

/-!
# Deterministic finite layering for relatively fine patterns

This file proves a sufficient condition for affine avoidance, not the full
Erdős similarity conjecture. The construction follows the deterministic layering
in Chlebík, arXiv:1512.05607, Lemma 3, with a floor (rather than a ceiling) for
the final interval index and translations in `[-1, 1]`.

For endpoints `0 ≤ u < v`, adjacent gaps at most `M > 0`, and scales in `[1, 2]`,
the explicit finite union `periodicHoles u v M` hits every local affine image.
Its measure is at most `4 * M * (1 + v) / (v - u)`, and hence at most
`8 * M / (v - u)` if `v ≤ 1`. The normalized fineness criterion can be applied
after a fixed nonconstant affine change via `avoidable_of_affine_fine_patterns`.
Finally, `avoidable_range_of_slow_decay` proves the known partial result for
positive strictly decreasing null sequences whose successive ratio tends to one.
-/

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Erdos120Covering

/-- A discrete intermediate-value lemma. Monotonicity is not needed: an upper
bound on each forward jump and the two endpoint inequalities suffice. -/
theorem finite_gap_crossing {k : ℕ} (g : Fin (k + 1) → ℝ) {c D : ℝ}
    (hgap : ∀ i : Fin k, g i.succ - g i.castSucc ≤ D)
    (hfirst : g 0 ≤ c + D) (hlast : c ≤ g (Fin.last k)) :
    ∃ i, g i ∈ Icc c (c + D) := by
  classical
  let s : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => c ≤ g i)
  have hs : s.Nonempty := ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
  let i := s.min' hs
  have hi : c ≤ g i := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨i, hi, ?_⟩
  by_cases hi0 : i = 0
  · simpa only [hi0] using hfirst
  · have hprev : g (i.pred hi0).castSucc < c := by
      by_contra h
      have hmem : (i.pred hi0).castSucc ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt h⟩
      have hmin : i ≤ (i.pred hi0).castSucc := s.min'_le _ hmem
      exact (not_le_of_gt (Fin.castSucc_pred_lt hi0)) hmin
    have hjump := hgap (i.pred hi0)
    rw [Fin.succ_pred] at hjump
    linarith

/-- The explicit periodic finite union. Its period is the span plus twice the
maximum-gap bound. All intervals are closed; no endpoint convention is hidden. -/
noncomputable def periodicHoles (u v M : ℝ) : Set ℝ :=
  ⋃ j : Fin (⌊(2 + v) / (v - u + 2 * M)⌋₊ + 1),
    Icc (v - 1 + (j : ℝ) * (v - u + 2 * M))
      (v - 1 + (j : ℝ) * (v - u + 2 * M) + 2 * M)

theorem measurableSet_periodicHoles (u v M : ℝ) :
    MeasurableSet (periodicHoles u v M) :=
  MeasurableSet.iUnion (fun _ => measurableSet_Icc)

/-- Deterministic layering hits the local rectangle. Only the endpoints and the
upper bounds on forward gaps are needed; an increasing list is a special case. -/
theorem periodicHoles_hits {k : ℕ} (f : Fin (k + 1) → ℝ) {M : ℝ}
    (hu : 0 ≤ f 0) (huv : f 0 < f (Fin.last k)) (hM : 0 < M)
    (hgap : ∀ i : Fin k, f i.succ - f i.castSucc ≤ M) :
    Hits (range f) (periodicHoles (f 0) (f (Fin.last k)) M) localParameterBox := by
  let u := f 0
  let v := f (Fin.last k)
  let P := v - u + 2 * M
  have hS : 0 < v - u := sub_pos.mpr huv
  have hv : 0 ≤ v := hu.trans huv.le
  have hP : 0 < P := by dsimp [P]; linarith
  intro p hp
  rcases hp with ⟨⟨ha0, ha1⟩, ⟨hb1, hb2⟩⟩
  have hb0 : 0 ≤ p.2 := by linarith
  let t := (p.2 * v + p.1 - (v - 1)) / P
  have hnum0 : 0 ≤ p.2 * v + p.1 - (v - 1) := by nlinarith
  have hnum1 : p.2 * v + p.1 - (v - 1) ≤ 2 + v := by nlinarith
  have ht0 : 0 ≤ t := div_nonneg hnum0 hP.le
  have ht1 : t ≤ (2 + v) / P := div_le_div_of_nonneg_right hnum1 hP.le
  let j : Fin (⌊(2 + v) / P⌋₊ + 1) :=
    ⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_mono ht1)⟩
  let c := v - 1 + (j : ℝ) * P
  have hfloor : (⌊t⌋₊ : ℝ) * P ≤ p.2 * v + p.1 - (v - 1) :=
    (le_div_iff₀ hP).mp (Nat.floor_le ht0)
  have hceil : p.2 * v + p.1 - (v - 1) < ((⌊t⌋₊ : ℝ) + 1) * P :=
    (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one t)
  have hlast : c ≤ p.2 * f (Fin.last k) + p.1 := by
    change v - 1 + (⌊t⌋₊ : ℝ) * P ≤ p.2 * v + p.1
    linarith
  have hfirst : p.2 * f 0 + p.1 ≤ c + 2 * M := by
    change p.2 * u + p.1 ≤ v - 1 + (⌊t⌋₊ : ℝ) * P + 2 * M
    have hscale : v - u ≤ p.2 * (v - u) := by nlinarith
    dsimp only [P] at hceil ⊢
    nlinarith
  have hscaled (i : Fin k) :
      (p.2 * f i.succ + p.1) - (p.2 * f i.castSucc + p.1) ≤ 2 * M := by
    have h := mul_le_mul_of_nonneg_left (hgap i) hb0
    nlinarith
  obtain ⟨i, hi⟩ := finite_gap_crossing (fun i => p.2 * f i + p.1)
    hscaled hfirst hlast
  refine ⟨f i, mem_range_self i, ?_⟩
  exact mem_iUnion.mpr ⟨j, hi⟩

/-- Quantitative measure bound for the explicit finite union. This bound already
allows the full translation interval `[-1, 1]`. -/
theorem volume_periodicHoles_le {u v M : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hM : 0 < M) :
    volume (periodicHoles u v M) ≤ ENNReal.ofReal (4 * M * (1 + v) / (v - u)) := by
  let S := v - u
  let P := S + 2 * M
  let N := ⌊(2 + v) / P⌋₊
  have hS : 0 < S := sub_pos.mpr huv
  have hv : 0 ≤ v := hu.trans huv.le
  have hP : 0 < P := by dsimp [P]; linarith
  have hfloor : (N : ℝ) ≤ (2 + v) / P := Nat.floor_le (by positivity)
  have hratio : (2 + v) / P ≤ (2 + v) / S :=
    div_le_div_of_nonneg_left (by positivity) hS (by dsimp [P]; linarith)
  have hcount : ((N + 1 : ℕ) : ℝ) ≤ 2 * (1 + v) / S := by
    have hSv : S ≤ v := by dsimp [S]; linarith
    have hmul : (N : ℝ) * S ≤ 2 + v := (le_div_iff₀ hS).mp (hfloor.trans hratio)
    apply (le_div_iff₀ hS).mpr
    push_cast
    nlinarith
  have hbudget : ((N + 1 : ℕ) : ℝ) * (2 * M) ≤ 4 * M * (1 + v) / S := by
    calc
      _ ≤ (2 * (1 + v) / S) * (2 * M) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by ring
  calc
    volume (periodicHoles u v M) ≤
        ∑ j : Fin (N + 1), volume (Icc (v - 1 + (j : ℝ) * P)
          (v - 1 + (j : ℝ) * P + 2 * M)) := measure_iUnion_fintype_le _ _
    _ = ((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * M) := by
      simp only [Real.volume_Icc, add_sub_cancel_left, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * (2 * M)) := by
      symm
      simpa only [ENNReal.ofReal_natCast] using
        (ENNReal.ofReal_mul (q := 2 * M) (Nat.cast_nonneg (N + 1) :
          (0 : ℝ) ≤ (N + 1 : ℕ)))
    _ ≤ ENNReal.ofReal (4 * M * (1 + v) / S) := ENNReal.ofReal_le_ofReal hbudget

/-- Finite normalized form: for endpoints in `[0, 1]`, the cost is at most
`8 M / span`. The gap bound need not be the exact maximum. -/
theorem finite_pattern_small_hits {k : ℕ} (f : Fin (k + 1) → ℝ) {M : ℝ}
    (hu : 0 ≤ f 0) (hv : f (Fin.last k) ≤ 1)
    (huv : f 0 < f (Fin.last k)) (hM : 0 < M)
    (hgap : ∀ i : Fin k, f i.succ - f i.castSucc ≤ M) :
    ∃ G : Set ℝ, MeasurableSet G ∧
      volume G ≤ ENNReal.ofReal (8 * M / (f (Fin.last k) - f 0)) ∧
      Hits (range f) G localParameterBox := by
  refine ⟨periodicHoles (f 0) (f (Fin.last k)) M,
    measurableSet_periodicHoles _ _ _, ?_, periodicHoles_hits f hu huv hM hgap⟩
  apply (volume_periodicHoles_le hu huv hM).trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr huv.le)
  nlinarith

/-- A normalized sufficient fineness condition. The patterns themselves lie in
`A ∩ [0, 1]`; `A` need not be bounded. Fineness is relative to each pattern's
span, not to its number of points. This is not asserted for every infinite set. -/
def HasArbitrarilyFinePatterns (A : Set ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (k : ℕ) (f : Fin (k + 1) → ℝ),
    StrictMono f ∧ range f ⊆ A ∧ 0 ≤ f 0 ∧ f (Fin.last k) ≤ 1 ∧
      f 0 < f (Fin.last k) ∧
      ∀ i : Fin k, f i.succ - f i.castSucc ≤ δ * (f (Fin.last k) - f 0)

/-- Arbitrarily relatively fine normalized patterns provide arbitrarily small
measurable hitting sets on the fixed local parameter rectangle. -/
theorem small_hits_of_fine_patterns {A : Set ℝ} (hA : HasArbitrarilyFinePatterns A)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume G < ENNReal.ofReal ε ∧
      Hits A G localParameterBox := by
  obtain ⟨k, f, _, hfA, hu, hv, huv, hgap⟩ := hA (ε / 16) (by positivity)
  let S := f (Fin.last k) - f 0
  have hS : 0 < S := sub_pos.mpr huv
  obtain ⟨G, hG, hvol, hhit⟩ := finite_pattern_small_hits f hu hv huv
    (show 0 < ε / 16 * S by positivity) hgap
  have hcost : 8 * (ε / 16 * S) / S = ε / 2 := by
    field_simp [hS.ne']
    ring
  refine ⟨G, hG, ?_, hhit.mono_pattern hfA⟩
  apply hvol.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  change 8 * (ε / 16 * S) / S < ε
  rw [hcost]
  linarith

/-- The deterministic fineness criterion, combined with the proved
local-to-global covering theorem. -/
theorem avoidable_of_fine_patterns {A : Set ℝ} (hA : HasArbitrarilyFinePatterns A) :
    Erdos120Reduction.Avoidable A :=
  avoidable_of_small_hits_local (small_hits_of_fine_patterns hA)

/-- A fixed nonconstant affine normalization may be applied before checking the
normalized fineness criterion. -/
theorem avoidable_of_affine_fine_patterns {A : Set ℝ} (c d : ℝ) (hc : c ≠ 0)
    (hA : HasArbitrarilyFinePatterns ((fun x => c * x + d) '' A)) :
    Erdos120Reduction.Avoidable A :=
  (Erdos120Reduction.affine_image_iff c d hc).mp (avoidable_of_fine_patterns hA)

/-- A ratio-to-one positive decreasing null sequence has arbitrarily relatively
fine consecutive finite blocks. The final point is below half the first point,
so the span is at least half the first point. -/
theorem exists_relatively_fine_block {u : ℕ → ℝ} (hu : StrictAnti u)
    (hpos : ∀ n, 0 < u n) (hlim : Tendsto u atTop (𝓝 0))
    (hratio : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 1))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N k : ℕ, 0 < k ∧ u N ≤ 1 ∧ u (N + k) < u N / 2 ∧
      ∀ i < k, u (N + i) - u (N + i + 1) ≤ δ * (u N - u (N + k)) := by
  have hratio' : ∀ᶠ n in atTop, 1 - δ / 2 < u (n + 1) / u n :=
    hratio.eventually_const_lt (by linarith)
  obtain ⟨N, hN⟩ := (hratio'.and (hlim.eventually_lt_const zero_lt_one)).exists_forall_of_atTop
  obtain ⟨K, hK⟩ := (hlim.eventually_lt_const (half_pos (hpos N))).exists
  let k := K + 1
  have hhalf : u (N + k) < u N / 2 :=
    (hu.antitone (show K ≤ N + k by dsimp [k]; omega)).trans_lt hK
  refine ⟨N, k, by dsimp [k]; omega, (hN N le_rfl).2.le, hhalf, ?_⟩
  intro i _
  have hr := (lt_div_iff₀ (hpos (N + i))).mp (hN (N + i) (by omega)).1
  have hdec : u (N + i) ≤ u N := hu.antitone (by omega)
  have hmul := mul_le_mul_of_nonneg_left hdec (show 0 ≤ δ / 2 by positivity)
  have hspan := mul_le_mul_of_nonneg_left hhalf.le hδ.le
  nlinarith

/-- Reversing the consecutive blocks gives increasing `Fin`-indexed patterns
with the endpoints and gap bounds required by deterministic layering. -/
theorem fine_patterns_of_slow_decay {u : ℕ → ℝ} (hu : StrictAnti u)
    (hpos : ∀ n, 0 < u n) (hlim : Tendsto u atTop (𝓝 0))
    (hratio : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 1)) :
    HasArbitrarilyFinePatterns (range u) := by
  intro δ hδ
  obtain ⟨N, k, hk, hN, _, hgap⟩ := exists_relatively_fine_block hu hpos hlim hratio δ hδ
  let f : Fin (k + 1) → ℝ := fun i => u (N + (i.rev : ℕ))
  have hf0 : f 0 = u (N + k) := by simp [f]
  have hflast : f (Fin.last k) = u N := by simp [f]
  refine ⟨k, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hu (Nat.add_lt_add_left (Fin.rev_lt_rev.mpr hij) N)
  · rintro _ ⟨i, rfl⟩
    exact mem_range_self (N + (i.rev : ℕ))
  · rw [hf0]
    exact (hpos _).le
  · rw [hflast]
    exact hN
  · rw [hf0, hflast]
    exact hu (by omega)
  · intro i
    simpa only [f, Fin.rev_succ, Fin.rev_castSucc, Fin.val_castSucc, Fin.val_succ,
      Fin.rev_last, Fin.val_zero, Nat.add_zero, Fin.rev_zero, Fin.val_last,
      Nat.add_assoc] using hgap (i.rev : ℕ) i.rev.isLt

/-- The small-local-holes conclusion for slow decay, in the exact form needed
by `avoidable_of_small_hits_local`. -/
theorem small_hits_range_of_slow_decay {u : ℕ → ℝ} (hu : StrictAnti u)
    (hpos : ∀ n, 0 < u n) (hlim : Tendsto u atTop (𝓝 0))
    (hratio : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume G < ENNReal.ofReal ε ∧
      Hits (range u) G localParameterBox :=
  small_hits_of_fine_patterns (fine_patterns_of_slow_decay hu hpos hlim hratio) ε hε

/-- The known slow-decay partial result: positive strictly decreasing null
sequences with successive ratio tending to one are avoidable. No ratio
hypothesis is deduced for arbitrary null sequences. -/
theorem avoidable_range_of_slow_decay {u : ℕ → ℝ} (hu : StrictAnti u)
    (hpos : ∀ n, 0 < u n) (hlim : Tendsto u atTop (𝓝 0))
    (hratio : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 1)) :
    Erdos120Reduction.Avoidable (range u) :=
  avoidable_of_fine_patterns (fine_patterns_of_slow_decay hu hpos hlim hratio)

end Erdos120Covering
