import Submission.Erdos975UpperComplete

/-!
# Positive bounds and subsequential limits for the exact Erdős 975 sum

For every polynomial satisfying the original hypotheses, the normalized source
sum is eventually bounded above and bounded away from zero. Consequently its
natural-cutoff sequence has a strictly positive finite subsequential limit.

The lower bound uses only the proved positive small-divisor asymptotic, the
pointwise comparison with the absolute-value divisor sum, and an eventually
fixed truncation prefix. It works in every positive degree. The upper bound is
`Erdos975UpperComplete.exists_sourceSum_upper`.

The natural liminf and limsup belong to a positive finite interval and are
both attained by strictly increasing subsequences. The original positive full
real limit exists if and only if these endpoints agree. Equivalently, failure
of any finite full real limit occurs if and only if there are two distinct
positive subsequential limits. Neither equality nor inequality of the endpoints
is asserted in general.

These are partial results, not an assertion of full convergence in higher
degree. No source conjecture is imported or used.
-/

set_option autoImplicit false

noncomputable section
open Filter Finset Polynomial
open scoped Topology

namespace Erdos975LimitBounds
open Balanced975Reduction

/-- The natural restriction of the exact original normalized source sum. -/
def sourceSequence (f : ℤ[X]) (N : ℕ) : ℝ :=
  Erdos975Sum f (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ))

/-- The sequence includes the index zero and truncates negative polynomial
values, exactly as in the original source. -/
theorem sourceSequence_eq_truncated (f : ℤ[X]) (N : ℕ) :
    sourceSequence f N = truncatedSum f N / ((N : ℝ) * Real.log (N : ℝ)) := by
  simp only [sourceSequence, source_sum_exact, Nat.floor_natCast]

/-- No regularity hypothesis is needed to pass between real and natural
cutoffs: the floored denominator ratio tends to one. -/
theorem source_limit_iff_natural (f : ℤ[X]) (c : ℝ) :
    Tendsto (fun x : ℝ => Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) ↔
      Tendsto (sourceSequence f) atTop (𝓝 c) := by
  unfold sourceSequence
  simpa only [source_sum_exact, Nat.floor_natCast] using
    real_limit_iff_natural_limit (truncatedSum f) c

/-- Small divisors are a subset of all divisors, without any degree or sign
restriction and including zero polynomial values. -/
theorem smallSum_le_divisorSum (f : ℤ[X]) (N : ℕ) :
    smallSum f N ≤ divisorSum f N := by
  apply sum_le_sum
  intro n _
  exact_mod_cast card_filter_le (f.eval (n : ℤ)).natAbs.divisors (fun u => u ≤ n)

/-- The source truncation differs from absolute values by an eventually fixed
finite prefix. No degree restriction is needed. -/
theorem truncatedSum_sub_divisorSum_fixed_prefix (f : ℤ[X])
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, truncatedSum f N - divisorSum f N = K := by
  apply eventually_equal_partial_sums
  filter_upwards [truncation_eventually_same_summand f hpos] with n hn
  rw [hn]

/-- The exact real source sum is eventually bounded away from zero after
normalization, in every positive degree. Initial negative values are allowed. -/
theorem exists_source_normalized_lower (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ x : ℝ in atTop,
      a ≤ Erdos975Sum f x / (x * Real.log x) := by
  obtain ⟨A, hA, hs⟩ := Root975Complete.exists_positive_smallDivisorAsymptotic
    f hf (by omega)
  obtain ⟨K, hK⟩ := truncatedSum_sub_divisorSum_fixed_prefix f hpos
  have hsmall : Tendsto (fun x : ℝ => smallSum f ⌊x⌋₊ / (x * Real.log x))
      atTop (𝓝 A) := (real_limit_iff_natural_limit (smallSum f) A).mpr hs
  have hminor : Tendsto (fun x : ℝ =>
      (smallSum f ⌊x⌋₊ + K) / (x * Real.log x)) atTop (𝓝 A) := by
    simpa only [add_div, add_zero] using hsmall.add (fixed_prefix_vanishes K)
  refine ⟨A / 2, by positivity, ?_⟩
  filter_upwards [hminor.eventually (Ioi_mem_nhds (by linarith : A / 2 < A)),
    (tendsto_nat_floor_atTop (α := ℝ)).eventually hK, denominator_positive] with x hx hprefix hden
  calc
    A / 2 ≤ (smallSum f ⌊x⌋₊ + K) / (x * Real.log x) := hx.le
    _ ≤ Erdos975Sum f x / (x * Real.log x) := by
      apply div_le_div_of_nonneg_right _ hden.le
      rw [source_sum_exact]
      linarith [smallSum_le_divisorSum f ⌊x⌋₊]

/-- **Positive finite eventual bounds for every original-admissible polynomial.**
This is not a claim that the ratio has a full limit. -/
theorem exists_source_normalized_bounds (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᶠ x : ℝ in atTop,
      a ≤ Erdos975Sum f x / (x * Real.log x) ∧
        Erdos975Sum f x / (x * Real.log x) ≤ b := by
  obtain ⟨a, ha, hlower⟩ := exists_source_normalized_lower f hd hf hpos
  obtain ⟨K, _, hupper⟩ := Erdos975UpperComplete.exists_sourceSum_upper f hf (by omega)
  refine ⟨a, max a K, ha, le_max_left _ _, ?_⟩
  filter_upwards [hlower, hupper, denominator_positive] with x hx hu hden
  refine ⟨hx, le_trans ((div_le_iff₀ hden).mpr ?_) (le_max_right a K)⟩
  simpa only [mul_assoc] using hu

/-- Natural cutoffs inherit the same positive finite bounds. -/
theorem exists_sourceSequence_bounds (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᶠ N : ℕ in atTop,
      a ≤ sourceSequence f N ∧ sourceSequence f N ≤ b := by
  obtain ⟨a, b, ha, hab, hbound⟩ := exists_source_normalized_bounds f hd hf hpos
  exact ⟨a, b, ha, hab, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hbound⟩

/-- **A positive finite subsequential limit for every original-admissible
polynomial.** Compactness of a fixed real interval gives a genuinely strictly
increasing extraction of natural cutoffs, not convergence of the full sequence. -/
theorem exists_pos_source_subseq_limit (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c : ℝ, 0 < c ∧ ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun n : ℕ => Erdos975Sum f (u n : ℝ) /
        ((u n : ℝ) * Real.log (u n : ℝ))) atTop (𝓝 c) := by
  obtain ⟨a, b, ha, _, hbound⟩ := exists_sourceSequence_bounds f hd hf hpos
  have hmem : ∀ᶠ N : ℕ in atTop, sourceSequence f N ∈ Set.Icc a b := hbound
  obtain ⟨c, hc, u, hu, hlim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc a b)).tendsto_subseq' hmem.frequently
  exact ⟨c, ha.trans_le hc.1, u, hu, hlim⟩

/-- Both filter boundedness hypotheses are proved, rather than supplied to a
conditionally complete `liminf`/`limsup` theorem by default. -/
theorem sourceSequence_isBounded (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    IsBoundedUnder (· ≤ ·) atTop (sourceSequence f) ∧
      IsBoundedUnder (· ≥ ·) atTop (sourceSequence f) := by
  obtain ⟨a, b, _, _, hbound⟩ := exists_sourceSequence_bounds f hd hf hpos
  exact ⟨⟨b, hbound.mono fun _ h => h.2⟩, ⟨a, hbound.mono fun _ h => h.1⟩⟩

/-- The real-valued natural liminf and limsup lie in a positive finite interval.
In particular these are genuine bounded liminf/limsup values, not the default
values for an unbounded function in a conditionally complete order. -/
theorem exists_source_liminf_limsup_bounds (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ liminf (sourceSequence f) atTop ∧
      liminf (sourceSequence f) atTop ≤ limsup (sourceSequence f) atTop ∧
        limsup (sourceSequence f) atTop ≤ b := by
  obtain ⟨a, b, ha, _, hbound⟩ := exists_sourceSequence_bounds f hd hf hpos
  have hupper : IsBoundedUnder (· ≤ ·) atTop (sourceSequence f) :=
    ⟨b, hbound.mono fun _ h => h.2⟩
  have hlower : IsBoundedUnder (· ≥ ·) atTop (sourceSequence f) :=
    ⟨a, hbound.mono fun _ h => h.1⟩
  exact ⟨a, b, ha,
    le_liminf_of_le hupper.isCoboundedUnder_ge (hbound.mono fun _ h => h.1),
    liminf_le_limsup hupper hlower,
    limsup_le_of_le hlower.isCoboundedUnder_le (hbound.mono fun _ h => h.2)⟩

/-- Positivity of the natural liminf follows from the uniform lower bound. -/
theorem source_liminf_pos (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    0 < liminf (sourceSequence f) atTop := by
  obtain ⟨a, _, ha, hle, _, _⟩ := exists_source_liminf_limsup_bounds f hd hf hpos
  exact ha.trans_le hle

/-- The natural liminf is itself attained as a subsequential limit. -/
theorem exists_source_liminf_subseq (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun n => sourceSequence f (u n)) atTop (𝓝 (liminf (sourceSequence f) atTop)) := by
  obtain ⟨hupper, hlower⟩ := sourceSequence_isBounded f hd hf hpos
  exact (MapClusterPt.liminf hupper.isCoboundedUnder_ge hlower).tendsto_subseq

/-- The natural limsup is itself attained as a subsequential limit. -/
theorem exists_source_limsup_subseq (f : ℤ[X]) (hd : f.natDegree ≠ 0)
    (hf : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
      (fun n => sourceSequence f (u n)) atTop (𝓝 (limsup (sourceSequence f) atTop)) := by
  obtain ⟨hupper, hlower⟩ := sourceSequence_isBounded f hd hf hpos
  exact (MapClusterPt.limsup hlower.isCoboundedUnder_le hupper).tendsto_subseq

/-- **Exact remaining convergence criterion.** The original positive full
real-variable limit exists if and only if the natural liminf and limsup agree.
The equality on the right is NOT asserted here. -/
theorem exists_pos_source_limit_iff_liminf_eq_limsup (f : ℤ[X])
    (hd : f.natDegree ≠ 0) (hf : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (∃ c : ℝ, 0 < c ∧ Tendsto
      (fun x : ℝ => Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
      liminf (sourceSequence f) atTop = limsup (sourceSequence f) atTop := by
  constructor
  · rintro ⟨c, _, hc⟩
    have hn := (source_limit_iff_natural f c).mp hc
    exact hn.liminf_eq.trans hn.limsup_eq.symm
  · intro heq
    obtain ⟨hupper, hlower⟩ := sourceSequence_isBounded f hd hf hpos
    refine ⟨liminf (sourceSequence f) atTop, source_liminf_pos f hd hf hpos, ?_⟩
    exact (source_limit_iff_natural f _).mpr
      (tendsto_of_liminf_eq_limsup rfl heq.symm hupper hlower)

/-- Nonexistence of the original positive full limit is equivalent to a strict
liminf/limsup gap. Neither side of this equivalence is asserted. -/
theorem not_exists_pos_source_limit_iff_liminf_lt_limsup (f : ℤ[X])
    (hd : f.natDegree ≠ 0) (hf : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (¬ ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun x : ℝ => Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
      liminf (sourceSequence f) atTop < limsup (sourceSequence f) atTop := by
  rw [exists_pos_source_limit_iff_liminf_eq_limsup f hd hf hpos]
  obtain ⟨_, _, _, _, hle, _⟩ := exists_source_liminf_limsup_bounds f hd hf hpos
  exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩

/-- **Exact oscillation criterion.** Failure of any finite full real limit is
equivalent to two distinct positive limits along strictly increasing natural
subsequences. This is an equivalence, not a proof of nonconvergence. -/
theorem nonconvergence_iff_two_pos_subseq_limits (f : ℤ[X])
    (hd : f.natDegree ≠ 0) (hf : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (¬ ∃ c : ℝ, Tendsto
      (fun x : ℝ => Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ c₁ < c₂ ∧
      (∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto
        (fun n : ℕ => Erdos975Sum f (u n : ℝ) /
          ((u n : ℝ) * Real.log (u n : ℝ))) atTop (𝓝 c₁)) ∧
      (∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto
        (fun n : ℕ => Erdos975Sum f (v n : ℝ) /
          ((v n : ℝ) * Real.log (v n : ℝ))) atTop (𝓝 c₂)) := by
  constructor
  · intro hnot
    have hnotpos : ¬ ∃ c : ℝ, 0 < c ∧ Tendsto
        (fun x : ℝ => Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) := by
      rintro ⟨c, _, hc⟩
      exact hnot ⟨c, hc⟩
    have hlt := (not_exists_pos_source_limit_iff_liminf_lt_limsup f hd hf hpos).mp hnotpos
    have hposinf := source_liminf_pos f hd hf hpos
    exact ⟨liminf (sourceSequence f) atTop, limsup (sourceSequence f) atTop,
      hposinf, hposinf.trans hlt, hlt,
      exists_source_liminf_subseq f hd hf hpos, exists_source_limsup_subseq f hd hf hpos⟩
  · rintro ⟨c₁, c₂, _, _, hlt, ⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩ ⟨c, hc⟩
    have hn := (source_limit_iff_natural f c).mp hc
    have h₁ : c₁ = c := tendsto_nhds_unique hcu (hn.comp hu.tendsto_atTop)
    have h₂ : c₂ = c := tendsto_nhds_unique hcv (hn.comp hv.tendsto_atTop)
    exact hlt.ne (h₁.trans h₂.symm)

end Erdos975LimitBounds
