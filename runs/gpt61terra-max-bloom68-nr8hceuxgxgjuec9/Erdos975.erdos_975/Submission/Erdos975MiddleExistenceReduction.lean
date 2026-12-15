import Submission.Erdos975MiddlePairingReduction

/-!
# Existence-only reduction for the higher-degree cases of Erdős 975

The root mean is now known, with a positive constant `rootMeanConstant f`.
The diagonal small-divisor sum converges to this constant after normalization.
For an eventually positive polynomial of degree at least three, complementary
pairing leaves precisely the middle band; all exceptional inputs contribute
one eventually constant remainder.

We prove a fixed-constant equivalence and, in particular, the original
positive-limit existence statement if and only if the normalized middle
count has *some* finite nonnegative limit.  The middle convergence is not
proved or assumed by the final equivalence.  No value is prescribed for it.
-/

open Polynomial Filter Finset Topology Nat Asymptotics
namespace Erdos975MiddleExistenceReduction

open Erdos975SourceAudit Erdos975RootResidues
open Erdos975QuadraticTransferGrowth Erdos975QuadraticTransferLimit
open Erdos975DiagonalGrowthReduction Erdos975DiagonalRootReduction
open Erdos975MiddlePairingReduction

/-- The polynomial's positive root-mean constant when the hypotheses of the
all-degree theorem hold; zero outside that domain.  Uniqueness of limits
makes this choice independent of the existence proof. -/
noncomputable def rootMeanConstant (f : ℤ[X]) : ℝ := by
  classical
  exact if h : f.natDegree ≠ 0 ∧ Irreducible f then
    Classical.choose (congruence_positive_mean_and_harmonic_of_irreducible f h.1 h.2)
  else 0

/-- Positivity, the ordinary root mean, its real-cutoff form, and its
harmonic form all use the same chosen constant. -/
theorem rootMeanConstant_properties (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    0 < rootMeanConstant f ∧
      Tendsto (fun N : ℕ ↦
        (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ))
          atTop (𝓝 (rootMeanConstant f)) ∧
      Tendsto (fun x : ℝ ↦
        (∑ q ∈ Ioc 0 ⌊x⌋₊, (congruenceRootCount f q : ℝ)) / x)
          atTop (𝓝 (rootMeanConstant f)) ∧
      Tendsto (fun N : ℕ ↦
        (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ) / (q : ℝ)) /
          Real.log (N : ℝ)) atTop (𝓝 (rootMeanConstant f)) := by
  classical
  have hcond : f.natDegree ≠ 0 ∧ Irreducible f := ⟨hdeg, hirr⟩
  have hchoose : rootMeanConstant f = Classical.choose
      (congruence_positive_mean_and_harmonic_of_irreducible f hdeg hirr) := by
    simp only [rootMeanConstant, dif_pos hcond]
  rw [hchoose]
  exact Classical.choose_spec (congruence_positive_mean_and_harmonic_of_irreducible f hdeg hirr)

/-- The finite root mean determines `rootMeanConstant f` uniquely. -/
theorem rootMeanConstant_unique (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ)) atTop (𝓝 C)) :
    C = rootMeanConstant f :=
  tendsto_nhds_unique hmean (rootMeanConstant_properties f hdeg hirr).2.1

/-- Conditional `C_f` version of the moving-diagonal small-divisor mean,
using the ordinary representative root count. -/
theorem diagonalSmallSum_tendsto_of_congruence_mean (f : ℤ[X]) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ ↦ diagonalSmallSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 C) := by
  apply diagonalSmallSum_tendsto_of_root_mean f C
  simpa only [congruenceRootCount_eq_rootCoeff, Ioc_zero_eq_Icc_one] using hmean

/-- The all-degree positive root theorem supplies the small-divisor limit. -/
theorem diagonalSmallSum_tendsto_rootMeanConstant (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    Tendsto (fun N : ℕ ↦ diagonalSmallSum f N / ((N : ℝ) * Real.log (N : ℝ)))
      atTop (𝓝 (rootMeanConstant f)) :=
  diagonalSmallSum_tendsto_of_congruence_mean f (rootMeanConstant f)
    (rootMeanConstant_properties f hdeg hirr).2.1

/-- Normalized form of the exact eventual pairing, with a remainder tending
to zero.  This holds for any polynomial with a square-dominating tail. -/
theorem normalized_pairing_of_eventual_square (f : ℤ[X])
    (htail : ∀ᶠ n : ℕ in atTop, n * n < value f n) :
    ∃ D : ℝ,
      Tendsto (fun N : ℕ ↦ D / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 0) ∧
      (∀ᶠ N : ℕ in atTop,
        Erdos975.Erdos975Sum f (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) =
          2 * (diagonalSmallSum f N / ((N : ℝ) * Real.log (N : ℝ))) +
            diagonalMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)) +
            D / ((N : ℝ) * Real.log (N : ℝ))) := by
  obtain ⟨D, hD⟩ := spec_eq_diagonal_pairing_eventually f htail
  have hn : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  refine ⟨D, tendsto_const_nhds.div_atTop (hn.atTop_mul_atTop₀ hlog), ?_⟩
  filter_upwards [hD] with N hN
  rw [hN]
  simp only [div_eq_mul_inv]
  ring

/-- The normalized middle count is eventually nonnegative. -/
theorem normalized_middle_eventually_nonneg (f : ℤ[X]) :
    ∀ᶠ N : ℕ in atTop,
      0 ≤ diagonalMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hsum : 0 ≤ diagonalMiddleSum f N := by
    unfold diagonalMiddleSum
    positivity
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).le
  exact div_nonneg hsum (mul_nonneg hn hlog)

/-- **Conditional fixed-constant equivalence.** If the root mean is `C`,
then the specification's real-cutoff limit is `c` if and only if the
natural-cutoff middle limit is `c - 2*C`.  No positivity of `C` and no
middle-limit assumption are needed. -/
theorem spec_limit_iff_middle_of_root_mean (f : ℤ[X])
    (htail : ∀ᶠ n : ℕ in atTop, n * n < value f n) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ)) atTop (𝓝 C))
    (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ ↦ diagonalMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 (c - 2 * C)) := by
  have ha := diagonalSmallSum_tendsto_of_congruence_mean f C hmean
  obtain ⟨D, hr, hrel⟩ := normalized_pairing_of_eventual_square f htail
  constructor
  · intro hs
    have hsn := (Erdos975Diagnostic.real_tendsto_iff_nat f c).1 hs
    have ht : Tendsto (fun N : ℕ ↦
        Erdos975.Erdos975Sum f (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) -
          2 * (diagonalSmallSum f N / ((N : ℝ) * Real.log (N : ℝ))) -
          D / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 (c - 2 * C)) := by
      simpa using (hsn.sub (ha.const_mul 2)).sub hr
    apply ht.congr'
    filter_upwards [hrel] with N hN
    linarith
  · intro hm
    have haux := ((ha.const_mul 2).add hm).add hr
    have ht : Tendsto (fun N : ℕ ↦
        2 * (diagonalSmallSum f N / ((N : ℝ) * Real.log (N : ℝ))) +
          diagonalMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)) +
          D / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 c) := by
      have heq : 2 * C + (c - 2 * C) + 0 = c := by ring
      rw [← heq]
      exact haux
    apply (Erdos975Diagnostic.real_tendsto_iff_nat f c).2
    apply ht.congr'
    filter_upwards [hrel] with N hN
    exact hN.symm

/-- If the root mean is positive, the desired positive limit exists exactly
when the nonnegative middle term converges to some finite limit. -/
theorem spec_exists_iff_middle_of_positive_root_mean (f : ℤ[X])
    (htail : ∀ᶠ n : ℕ in atTop, n * n < value f n) (C : ℝ) (hC : 0 < C)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ)) atTop (𝓝 C)) :
    (∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
    (∃ v ≥ (0 : ℝ), Tendsto (fun N : ℕ ↦
      diagonalMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 v)) := by
  constructor
  · rintro ⟨c, _, hs⟩
    have hm := (spec_limit_iff_middle_of_root_mean f htail C hmean c).1 hs
    exact ⟨c - 2 * C, ge_of_tendsto hm (normalized_middle_eventually_nonneg f), hm⟩
  · rintro ⟨v, hv, hm⟩
    have hm' : Tendsto (fun N : ℕ ↦
        diagonalMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 ((2 * C + v) - 2 * C)) := by
      have heq : (2 * C + v) - 2 * C = v := by ring
      rw [heq]
      exact hm
    refine ⟨2 * C + v, by linarith, ?_⟩
    exact (spec_limit_iff_middle_of_root_mean f htail C hmean (2 * C + v)).2 hm'

/-- Every putative finite specification limit is at least twice the root
mean, independently of whether the middle limit is known to exist. -/
theorem spec_limit_ge_twice_root_mean (f : ℤ[X])
    (htail : ∀ᶠ n : ℕ in atTop, n * n < value f n) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ)) atTop (𝓝 C))
    (c : ℝ) (hs : Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) :
    2 * C ≤ c := by
  have hm := (spec_limit_iff_middle_of_root_mean f htail C hmean c).1 hs
  have hv := ge_of_tendsto hm (normalized_middle_eventually_nonneg f)
  linarith

/-- An unconditional lower-limit formulation: for every positive `ε`, the
natural-cutoff normalized divisor sum is eventually at least `2*C - ε`.
This does not assume convergence of either the total or the middle sum. -/
theorem spec_eventually_ge_twice_root_mean_sub (f : ℤ[X])
    (htail : ∀ᶠ n : ℕ in atTop, n * n < value f n) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ)) atTop (𝓝 C))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 2 * C - ε ≤
      Erdos975.Erdos975Sum f (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) := by
  have ha := diagonalSmallSum_tendsto_of_congruence_mean f C hmean
  obtain ⟨D, hr, hrel⟩ := normalized_pairing_of_eventual_square f htail
  have hasmall : ∀ᶠ N : ℕ in atTop,
      C - ε / 4 < diagonalSmallSum f N / ((N : ℝ) * Real.log (N : ℝ)) :=
    ha.eventually (Ioi_mem_nhds (by linarith))
  have hrsmall : ∀ᶠ N : ℕ in atTop,
      -ε / 2 < D / ((N : ℝ) * Real.log (N : ℝ)) :=
    hr.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hrel, hasmall, hrsmall, normalized_middle_eventually_nonneg f]
    with N hN hA hR hM
  linarith

/-- A lower-limit estimate at natural cutoffs transfers to real cutoffs.
The proof does not require the normalized sums to converge or be bounded
above: the two denominators are asymptotically equivalent and positive. -/
theorem real_cutoff_eventual_lower_of_nat (f : ℤ[X]) (L : ℝ)
    (hnat : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      L - ε ≤ Erdos975.Erdos975Sum f (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ))) :
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      L - ε ≤ Erdos975.Erdos975Sum f x / (x * Real.log x) := by
  intro ε hε
  have hfloor : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) ~[atTop] (fun x : ℝ ↦ x) :=
    Asymptotics.isEquivalent_nat_floor
  have hden : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) ~[atTop]
      (fun x : ℝ ↦ x * Real.log x) := by
    exact hfloor.mul (hfloor.log (tendsto_id : Tendsto (fun x : ℝ ↦ x) atTop atTop))
  have hne : ∀ᶠ x : ℝ in atTop, x * Real.log x ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    exact (mul_pos hxpos hlogpos).ne'
  have hratio : Tendsto (fun x : ℝ ↦
      ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) / (x * Real.log x)) atTop (𝓝 1) := by
    exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hden
  have hscaled : Tendsto (fun x : ℝ ↦ (L - ε / 2) *
      (((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) / (x * Real.log x)))
      atTop (𝓝 (L - ε / 2)) := by
    simpa using hratio.const_mul (L - ε / 2)
  have hreal := hscaled.eventually_const_le (show L - ε < L - ε / 2 by linarith)
  have hnatx : ∀ᶠ x : ℝ in atTop,
      L - ε / 2 ≤ Erdos975.Erdos975Sum f (⌊x⌋₊ : ℝ) /
        ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) := by
    simpa only [Function.comp_def] using
      (tendsto_nat_floor_atTop (α := ℝ)).eventually (hnat (ε / 2) (by linarith))
  filter_upwards [hreal, hnatx, eventually_ge_atTop (2 : ℝ)] with x hxratio hxnat hx
  have hxpos : 0 < x := by linarith
  have hxlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hxfloor : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hfR : (1 : ℝ) < (⌊x⌋₊ : ℝ) := by
    exact_mod_cast (show 1 < ⌊x⌋₊ by omega)
  have hfden : 0 < (⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) :=
    mul_pos (by linarith) (Real.log_pos hfR)
  have hratio0 : 0 ≤ ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) / (x * Real.log x) :=
    div_nonneg hfden.le (mul_pos hxpos hxlog).le
  have hmul := mul_le_mul_of_nonneg_right hxnat hratio0
  have hid : (Erdos975.Erdos975Sum f (⌊x⌋₊ : ℝ) /
        ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ))) *
        (((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ)) / (x * Real.log x)) =
      Erdos975.Erdos975Sum f (⌊x⌋₊ : ℝ) / (x * Real.log x) := by
    have hf0 : (⌊x⌋₊ : ℝ) ≠ 0 := by linarith
    have hlog0 : Real.log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hfR).ne'
    field_simp
  have hsum : Erdos975.Erdos975Sum f (⌊x⌋₊ : ℝ) = Erdos975.Erdos975Sum f x := by
    simp [Erdos975.Erdos975Sum]
  rw [hid, hsum] at hmul
  exact hxratio.trans hmul

/-- The conditional convergence-free lower estimate also holds at real
cutoffs, as in the original specification. -/
theorem spec_eventually_ge_twice_root_mean_sub_real (f : ℤ[X])
    (htail : ∀ᶠ n : ℕ in atTop, n * n < value f n) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦
      (∑ q ∈ Ioc 0 N, (congruenceRootCount f q : ℝ)) / (N : ℝ)) atTop (𝓝 C))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 2 * C - ε ≤
      Erdos975.Erdos975Sum f x / (x * Real.log x) := by
  apply real_cutoff_eventual_lower_of_nat f (2 * C) ?_ ε hε
  intro δ hδ
  exact spec_eventually_ge_twice_root_mean_sub f htail C hmean δ hδ

/-- **Unconditional higher-degree existence-only reduction.**  Irreducibility
and eventual positivity provide all needed inputs except the convergence of
the displayed middle term. -/
theorem higher_degree_existence_only_reduction (f : ℤ[X])
    (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    (∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
    (∃ v ≥ (0 : ℝ), Tendsto (fun N : ℕ ↦
      diagonalMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 v)) := by
  have hd : f.natDegree ≠ 0 := by omega
  have hp := rootMeanConstant_properties f hd hirr
  exact spec_exists_iff_middle_of_positive_root_mean f
    (eventually_square_lt_value f hdeg hpos) (rootMeanConstant f) hp.1 hp.2.1


/-- The same existence-only reduction with the middle term written literally
as the sum of strict real bands `n < q < f(n)/n`.  Membership in each band
is characterized by `mem_realMiddleBand_iff`. -/
theorem higher_degree_real_band_reduction (f : ℤ[X])
    (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    (∃ c > (0 : ℝ), Tendsto (fun x : ℝ ↦
      Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c)) ↔
    (∃ v ≥ (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Ioc 0 N, (realMiddleBand f n : ℝ)) /
        ((N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 v)) := by
  simpa only [diagonalMiddleSum_eq_realBands] using
    higher_degree_existence_only_reduction f hdeg hirr hpos

/-- For each prescribed `c`, the corresponding middle limit is exactly
`c - 2 * rootMeanConstant f`. -/
theorem higher_degree_fixed_limit_iff_middle (f : ℤ[X])
    (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * Real.log x)) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ ↦ diagonalMiddleSum f N / ((N : ℝ) * Real.log (N : ℝ)))
        atTop (𝓝 (c - 2 * rootMeanConstant f)) := by
  have hd : f.natDegree ≠ 0 := by omega
  exact spec_limit_iff_middle_of_root_mean f (eventually_square_lt_value f hdeg hpos)
    (rootMeanConstant f) (rootMeanConstant_properties f hd hirr).2.1 c

/-- Any hypothetical limit constant in the specification satisfies the
positive lower bound `2 * C_f`. -/
theorem higher_degree_hypothetical_limit_ge (f : ℤ[X])
    (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) (c : ℝ)
    (hs : Tendsto (fun x : ℝ ↦ Erdos975.Erdos975Sum f x / (x * Real.log x))
      atTop (𝓝 c)) :
    2 * rootMeanConstant f ≤ c := by
  have hd : f.natDegree ≠ 0 := by omega
  exact spec_limit_ge_twice_root_mean f (eventually_square_lt_value f hdeg hpos)
    (rootMeanConstant f) (rootMeanConstant_properties f hd hirr).2.1 c hs

/-- A convergence-free lower-limit statement at natural cutoffs. -/
theorem higher_degree_eventually_ge (f : ℤ[X])
    (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 2 * rootMeanConstant f - ε ≤
      Erdos975.Erdos975Sum f (N : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) := by
  have hd : f.natDegree ≠ 0 := by omega
  exact spec_eventually_ge_twice_root_mean_sub f (eventually_square_lt_value f hdeg hpos)
    (rootMeanConstant f) (rootMeanConstant_properties f hd hirr).2.1 ε hε

/-- The same lower-limit estimate for every sufficiently large real cutoff. -/
theorem higher_degree_eventually_ge_real (f : ℤ[X])
    (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 2 * rootMeanConstant f - ε ≤
      Erdos975.Erdos975Sum f x / (x * Real.log x) := by
  have hd : f.natDegree ≠ 0 := by omega
  exact spec_eventually_ge_twice_root_mean_sub_real f (eventually_square_lt_value f hdeg hpos)
    (rootMeanConstant f) (rootMeanConstant_properties f hd hirr).2.1 ε hε

/-- In the extended real numbers, the genuine real-cutoff liminf is at least
`2*C_f`.  The extended codomain allows the liminf to be `+∞` and does not
assume any upper bound or middle convergence. -/
theorem higher_degree_liminf_ge (f : ℤ[X])
    (hdeg : 3 ≤ f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ((2 * rootMeanConstant f : ℝ) : EReal) ≤
      Filter.liminf (fun x : ℝ ↦
        ((Erdos975.Erdos975Sum f x / (x * Real.log x) : ℝ) : EReal)) atTop := by
  apply EReal.ge_of_forall_gt_iff_ge.mp
  intro z hz
  have hz' : z < 2 * rootMeanConstant f := by exact_mod_cast hz
  have hevent := higher_degree_eventually_ge_real f hdeg hirr hpos
    (2 * rootMeanConstant f - z) (sub_pos.mpr hz')
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  filter_upwards [hevent] with x hx
  apply EReal.coe_le_coe_iff.mpr
  linarith

#print axioms rootMeanConstant_properties
#print axioms rootMeanConstant_unique
#print axioms diagonalSmallSum_tendsto_of_congruence_mean
#print axioms diagonalSmallSum_tendsto_rootMeanConstant
#print axioms normalized_pairing_of_eventual_square
#print axioms spec_limit_iff_middle_of_root_mean
#print axioms spec_exists_iff_middle_of_positive_root_mean
#print axioms spec_limit_ge_twice_root_mean
#print axioms spec_eventually_ge_twice_root_mean_sub
#print axioms real_cutoff_eventual_lower_of_nat
#print axioms spec_eventually_ge_twice_root_mean_sub_real
#print axioms higher_degree_existence_only_reduction
#print axioms higher_degree_real_band_reduction
#print axioms higher_degree_fixed_limit_iff_middle
#print axioms higher_degree_hypothetical_limit_ge
#print axioms higher_degree_eventually_ge
#print axioms higher_degree_eventually_ge_real
#print axioms higher_degree_liminf_ge

end Erdos975MiddleExistenceReduction
