import Submission.VerifiedBounds
import Submission.GPY.Detector
import Submission.GPY.Parameters

/-!
# A concrete conditional bridge from the averaged GPY moment to zero

The definition `AveragedMomentFormula` below records the *specific* analytic
estimate still missing from the Lean development.  It is a proposition, not an
axiom or a proved theorem.  The rest of the file is a kernel-checked
implication from that hypothesis to cofinally small normalized gaps and an
actual subsequential limit 0.  None of `Submission.Spec`'s admitted theorems
is used.

The formula is the subset version of (3.8) of Goldston–Pintz–Yıldırım,
*Primes in Tuples I* (`/corpus/src/math_0508185/math0508185.tex`).  Its usual
proof uses the two GPY divisor-sum moment propositions, Bombieri–Vinogradov,
and Gallagher's singular-series mean.  Their formal proofs are not supplied
in this file.
-/

open Filter Real Set
open scoped Topology BigOperators

namespace GPY.Bridge

/-- The logarithmic window `(n,n+floor(eta log X)]`. -/
noncomputable def window (eta : ℝ) (X : ℕ) : ℕ :=
  ⌊eta * Real.log (X : ℝ)⌋₊

/-- Sieve level strictly below `X^(1/4)`. -/
noncomputable def level (δ : ℝ) (X : ℕ) : ℕ :=
  ⌊(X : ℝ) ^ ((1 / 4 : ℝ) - δ)⌋₊

/-- The positive normalization in GPY (3.8), including `1/k!` because the
Lean detector sums over subsets rather than ordered distinct tuples. -/
noncomputable def mainScale (X H R k ell : ℕ) : ℝ :=
  (((Nat.choose (2 * ell) ell : ℝ) / ((k + 2 * ell).factorial : ℝ)) /
    (k.factorial : ℝ)) * (X : ℝ) * (H : ℝ) ^ k *
      Real.log (R : ℝ) ^ (k + 2 * ell) * Real.log (X : ℝ)

/-- **Unproved analytic hypothesis**: the averaged first-moment asymptotic
of GPY for fixed parameters.  The conclusion is a limit of a completely
specified finite sum; in particular the hypothesis is not the small-gap
statement or a statement of positivity. -/
def AveragedMomentFormula : Prop :=
  ∀ (eta : ℝ), 0 < eta → ∀ (k ell : ℕ), 0 < k →
    ∀ (δ : ℝ), 0 < δ → δ < 1 / 4 →
      Tendsto (fun X : ℕ =>
        Detector.gpyMoment X (window eta X) (level δ X) k ell /
          mainScale X (window eta X) (level δ X) k ell)
        atTop (𝓝 (eta + Parameters.coefficient k ell * (1 / 4 - δ) - 1))

/-- For fixed positive `eta`, the logarithmic window is eventually no longer
than `X`, which is the range in the finite detector. -/
theorem eventually_window_le (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ X : ℕ in atTop, window eta X ≤ X := by
  have hcoef : 0 < 1 / eta := by positivity
  have hs := Real.isLittleO_log_id_atTop.bound hcoef
  have hs' := (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually hs
  filter_upwards [hs'] with X hsX
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hX : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hX, id_eq] at hsX
  have hlogx : eta * Real.log (X : ℝ) ≤ (X : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hsX heta.le
    have he : eta * ((1 / eta) * (X : ℝ)) = (X : ℝ) := by field_simp
    linarith
  have hfloor : ((window eta X : ℕ) : ℝ) ≤ eta * Real.log (X : ℝ) :=
    Nat.floor_le (mul_nonneg heta.le hlog)
  exact_mod_cast hfloor.trans hlogx

/-- Positive inputs make the normalization positive. -/
theorem mainScale_pos {X H R k ell : ℕ}
    (hX : 2 ≤ X) (hH : 1 ≤ H) (hR : 2 ≤ R) :
    0 < mainScale X H R k ell := by
  have hchoose : 0 < (Nat.choose (2 * ell) ell : ℝ) := by
    exact_mod_cast (Nat.choose_pos (n := 2 * ell) (k := ell) (by omega))
  have hf₁ : 0 < ((k + 2 * ell).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf₂ : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hHp : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  dsimp [mainScale]
  positivity

/-- The concrete normalization is eventually positive, even for the floored
window and the floored sieve level. -/
theorem eventually_mainScale_pos (eta δ : ℝ) (heta : 0 < eta) (hδ : δ < 1 / 4)
    (k ell : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      0 < mainScale X (window eta X) (level δ X) k ell := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwindow : Tendsto (fun X : ℕ => eta * Real.log (X : ℝ)) atTop atTop :=
    hlog.const_mul_atTop heta
  have hexp : 0 < (1 / 4 : ℝ) - δ := by linarith
  have hlevel : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 / 4 : ℝ) - δ)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hwindow.eventually (eventually_ge_atTop 1),
    hlevel.eventually (eventually_ge_atTop 2)] with X hX hW hR
  apply mainScale_pos hX
  · apply Nat.le_floor
    simpa using hW
  · apply Nat.le_floor
    simpa using hR

/-- The exact averaged moment formula implies cofinal positivity, after the
parameter selection that exploits the additional `eta` term. -/
theorem cofinal_gpy_positivity (hformula : AveragedMomentFormula)
    (eta : ℝ) (heta : 0 < eta) :
    ∀ X₀ : ℕ, ∃ X k ell : ℕ, ∃ δ : ℝ,
      X₀ ≤ X ∧ window eta X ≤ X ∧
      0 < Detector.gpyMoment X (window eta X) (level δ X) k ell := by
  obtain ⟨k, ell, δ, hk, hell, hδ, hδq, hlead⟩ :=
    Parameters.choose_parameters eta heta
  have hlim := hformula eta heta k ell hk δ hδ hδq
  have hratio : ∀ᶠ X : ℕ in atTop,
      0 < Detector.gpyMoment X (window eta X) (level δ X) k ell /
        mainScale X (window eta X) (level δ X) k ell :=
    hlim.eventually (Ioi_mem_nhds hlead)
  have hevent : ∀ᶠ X : ℕ in atTop,
      window eta X ≤ X ∧
      0 < Detector.gpyMoment X (window eta X) (level δ X) k ell := by
    filter_upwards [eventually_window_le eta heta,
      eventually_mainScale_pos eta δ heta hδq k ell, hratio] with X hW hscale hr
    exact ⟨hW, (div_pos_iff_of_pos_right hscale).mp hr⟩
  intro X₀
  obtain ⟨X, ⟨hW, hpos⟩, hXX⟩ :=
    (hevent.and (eventually_ge_atTop X₀)).exists
  exact ⟨X, k, ell, δ, hXX, hW, hpos⟩

/-- A general cofinal positive-moment hypothesis is sufficient for the exact
`log n` formulation of the C=0 case.  This theorem is conditional, but is
otherwise independent of the analytic GPY formula. -/
theorem small_gap_of_cofinal_positive_moments
    (hpos : ∀ eta : ℝ, 0 < eta → ∀ X₀ : ℕ,
      ∃ X H : ℕ, ∃ w : ℕ → ℝ,
        X₀ ≤ X ∧ H ≤ X ∧ (H : ℝ) ≤ eta * Real.log (X : ℝ) ∧
        (∀ n ∈ Finset.Ioc X (2 * X), 0 ≤ w n) ∧
        0 < Detector.firstMoment X H w) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε := by
  intro ε hε N
  let eta : ℝ := ε / 4
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hratio : ∀ᶠ n : ℕ in atTop,
      Real.log (Nat.nth Nat.Prime n) / Real.log (n : ℝ) ≤ 2 :=
    Erdos5BoundsLogNorm.log_prime_over_log_index.eventually_le_const (by norm_num)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hratio
  let J : ℕ := max N (max M 2)
  let X₀ : ℕ := Nat.nth Nat.Prime J
  obtain ⟨X, H, w, hX₀, hHX, hH, hw, hmom⟩ := hpos eta heta X₀
  obtain ⟨m, hXm, hgap⟩ := Detector.positive_firstMoment_has_consecutive_gap hHX hw hmom
  have hJm : J ≤ m := by
    apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).1
    exact hX₀.trans hXm.le
  have hNm : N ≤ m := (le_max_left N (max M 2)).trans hJm
  have hMm : M ≤ m := (le_trans (le_max_left M 2) (le_max_right N _)).trans hJm
  have hm2 : 2 ≤ m := (le_trans (le_max_right M 2) (le_max_right N _)).trans hJm
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hX2 : 2 ≤ X := by
    have hprime := (Nat.prime_nth_prime J).two_le
    dsimp [X₀] at hX₀
    omega
  have hlogX : Real.log (X : ℝ) ≤ Real.log (Nat.nth Nat.Prime m) := by
    apply Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
    exact_mod_cast hXm.le
  have hlogp : Real.log (Nat.nth Nat.Prime m) ≤ 2 * Real.log (m : ℝ) :=
    (div_le_iff₀ hlogm).mp (hM m hMm)
  have hnum : (primeGap m : ℝ) ≤ eta * Real.log (Nat.nth Nat.Prime m) := by
    have hg : (primeGap m : ℝ) ≤ H := by exact_mod_cast hgap
    exact hg.trans (hH.trans (mul_le_mul_of_nonneg_left hlogX heta.le))
  have hnum' : (primeGap m : ℝ) ≤ eta * (2 * Real.log (m : ℝ)) :=
    hnum.trans (mul_le_mul_of_nonneg_left hlogp heta.le)
  refine ⟨m, hNm, ?_⟩
  change (primeGap m : ℝ) / Real.log (m : ℝ) < ε
  apply (div_lt_iff₀ hlogm).2
  dsimp [eta] at hnum'
  nlinarith

/-- The specified averaged moment estimate yields exactly the C=0 cofinal
inequality asked for in `Submission.Spec`. -/
theorem small_gap_of_averagedMomentFormula (hformula : AveragedMomentFormula) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, Erdos5.normalizedGap n < ε := by
  apply small_gap_of_cofinal_positive_moments
  intro eta heta X₀
  obtain ⟨X, k, ell, δ, hX, hW, hmoment⟩ := cofinal_gpy_positivity hformula eta heta X₀
  refine ⟨X, window eta X, Detector.aggregateWeight (level δ X) (window eta X) k ell,
    hX, hW, ?_, ?_, hmoment⟩
  · exact Nat.floor_le (mul_nonneg heta.le (Real.log_natCast_nonneg X))
  · intro n _
    exact Detector.aggregateWeight_nonneg _ _ _ _ _

/-- In addition to the cofinal inequalities, the conditional input yields the
C=0 subsequence in `Erdos5.erdos_5`, not merely an unknown finite limit. -/
theorem zero_subsequence_of_averagedMomentFormula (hformula : AveragedMomentFormula) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) := by
  have happrox := small_gap_of_averagedMomentFormula hformula
  have hcluster : MapClusterPt (0 : ℝ) atTop Erdos5.normalizedGap := by
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro ε hε
    apply Filter.frequently_atTop.2
    intro N
    obtain ⟨n, hn, hg⟩ := happrox ε hε N
    refine ⟨n, hn, ?_⟩
    have hnonneg : 0 ≤ Erdos5.normalizedGap n :=
      div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hnonneg] using hg
  obtain ⟨n, hn, hlim⟩ := hcluster.tendsto_subseq
  exact ⟨n, hn, hlim⟩

#print axioms eventually_window_le
#print axioms mainScale_pos
#print axioms eventually_mainScale_pos
#print axioms cofinal_gpy_positivity
#print axioms small_gap_of_cofinal_positive_moments
#print axioms small_gap_of_averagedMomentFormula
#print axioms zero_subsequence_of_averagedMomentFormula

end GPY.Bridge
