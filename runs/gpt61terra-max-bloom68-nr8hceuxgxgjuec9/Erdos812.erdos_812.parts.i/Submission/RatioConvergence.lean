import Submission.SqrtRatio
import Submission.Arithmetic

/-!
# Convergence and oscillation of successive Ramsey ratios

This is a conditional partial result about Erdős 812, not a proof that the
successive ratios converge, or that the arithmetic question holds.  The
unconditional frequent `√2` bound forces any finite real limit to be at least
`√2`, which is enough for an eventual uniform multiplicative gap.  Conversely,
if the arithmetic question fails, ratios arbitrarily far out are arbitrarily
close to 1 from above, while ratios arbitrarily far out exceed `√2`.
-/

open Combinatorics Filter
open scoped Topology

namespace Erdos812RatioConvergence

/-- The actual real quotient of consecutive two-colour diagonal Ramsey numbers.
Its value at the finitely many small indices is irrelevant to the tail results. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ)

/-- Any finite real limit is at least `√2`.  The frequent strict inequality
only implies the weak inequality at the limit; equality is not ruled out. -/
theorem sqrt_two_le_of_tendsto {L : ℝ} (hL : Tendsto ratio atTop (𝓝 L)) :
    Real.sqrt 2 ≤ L := by
  apply ge_of_tendsto_of_frequently hL
  simpa only [ratio] using SqrtRatioRamsey.ramsey_ratio_frequently_ge_sqrt_two

/-- If the ratios converge, every fixed threshold strictly below `√2` is
ultimately exceeded. -/
theorem eventually_gt_of_lt_sqrt_two {L t : ℝ} (hL : Tendsto ratio atTop (𝓝 L))
    (ht : t < Real.sqrt 2) : ∀ᶠ n : ℕ in atTop, t < ratio n := by
  exact (tendsto_order.mp hL).1 t (lt_of_lt_of_le ht (sqrt_two_le_of_tendsto hL))

/-- A convergent ratio sequence has an eventual gap bounded below by the fixed
positive constant `(√2 - 1)/2`, independently of its limit. -/
theorem eventually_ge_midpoint_of_tendsto {L : ℝ} (hL : Tendsto ratio atTop (𝓝 L)) :
    ∀ᶠ n : ℕ in atTop, 1 + (Real.sqrt 2 - 1) / 2 ≤ ratio n := by
  have hmid : 1 + (Real.sqrt 2 - 1) / 2 < Real.sqrt 2 := by
    linarith [Real.one_lt_sqrt_two]
  exact (eventually_gt_of_lt_sqrt_two hL hmid).mono (fun _ h => h.le)

/-- Convergence to any real limit implies the arithmetic form of Erdős 812.
The convergence hypothesis is not known to hold. -/
theorem question_of_tendsto {L : ℝ} (hL : Tendsto ratio atTop (𝓝 L)) :
    Erdos812Arithmetic.Question := by
  refine ⟨(Real.sqrt 2 - 1) / 2, ?_, ?_⟩
  · linarith [Real.one_lt_sqrt_two]
  · simpa only [ratio] using eventually_ge_midpoint_of_tendsto hL

/-- If the arithmetic question fails, the ratios cannot tend to any specified
finite real limit. -/
theorem not_tendsto_of_not_question (h : ¬ Erdos812Arithmetic.Question) (L : ℝ) :
    ¬ Tendsto ratio atTop (𝓝 L) :=
  fun hL => h (question_of_tendsto hL)

/-- In particular, under failure of the arithmetic question there exists no
finite real limit of the ratios. -/
theorem not_exists_limit_of_not_question (h : ¬ Erdos812Arithmetic.Question) :
    ¬ ∃ L : ℝ, Tendsto ratio atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_tendsto_of_not_question h L hL

/-- A Cauchy ratio sequence would converge in the complete space `ℝ`, hence
would imply the arithmetic question. -/
theorem question_of_cauchy (h : CauchySeq ratio) : Erdos812Arithmetic.Question := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h
  exact question_of_tendsto hL

/-- If the arithmetic question fails, the real ratio sequence is not Cauchy. -/
theorem not_cauchy_of_not_question (h : ¬ Erdos812Arithmetic.Question) :
    ¬ CauchySeq ratio :=
  fun hc => h (question_of_cauchy hc)

/-- If the arithmetic question fails, then for every positive `ε` there are
arbitrarily late ratios in the open interval `(1, 1 + ε)`.  The lower bound
uses the individual additive Ramsey gap, not a uniform multiplicative gap. -/
theorem frequently_near_one_of_not_question (h : ¬ Erdos812Arithmetic.Question)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, 1 < ratio n ∧ ratio n < 1 + ε := by
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, hlt⟩ :=
    Erdos812Arithmetic.explicit_real_negation.mp h ε hε (max N 2)
  have hnN : N ≤ n := le_trans (le_max_left N 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  refine ⟨n, hnN, ?_, ?_⟩
  · simpa only [ratio] using Erdos812Arithmetic.ratio_gt_one n hn2
  · simpa only [ratio] using hlt

/-- An exact frequent-ratio characterization of failure of the arithmetic
question; no claim is made as to which side of this equivalence holds. -/
theorem not_question_iff_frequently_near_one :
    ¬ Erdos812Arithmetic.Question ↔
      ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, 1 < ratio n ∧ ratio n < 1 + ε := by
  constructor
  · exact frequently_near_one_of_not_question
  · intro h
    apply Erdos812Arithmetic.explicit_real_negation.mpr
    intro ε hε N
    obtain ⟨n, hn, _, hlt⟩ := frequently_atTop.mp (h ε hε) N
    exact ⟨n, hn, by simpa only [ratio] using hlt⟩

/-- Under failure of the question, each tail contains a ratio in `(1,1+ε)`
followed by a later ratio exceeding `√2`.  The latter assertion is unconditional. -/
theorem oscillation_of_not_question (h : ¬ Erdos812Arithmetic.Question)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ n < m ∧ 1 < ratio n ∧ ratio n < 1 + ε ∧
      Real.sqrt 2 < ratio m := by
  obtain ⟨n, hnN, hnlow, hnup⟩ :=
    frequently_atTop.mp (frequently_near_one_of_not_question h ε hε) N
  obtain ⟨m, hm, hmbig⟩ :=
    frequently_atTop.mp SqrtRatioRamsey.ramsey_ratio_frequently_gt_sqrt_two (n + 1)
  exact ⟨n, m, hnN, by omega, hnlow, hnup, by simpa only [ratio] using hmbig⟩

/-- If the arithmetic question fails, there is a strictly increasing sequence
of indices on which the actual Ramsey ratios approach 1 from above. -/
theorem exists_subseq_tendsto_one_of_not_question (h : ¬ Erdos812Arithmetic.Question) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 1 < ratio (φ k)) ∧
      Tendsto (fun k => ratio (φ k)) atTop (𝓝 1) := by
  have hfreq (k : ℕ) : ∃ᶠ n : ℕ in atTop,
      1 < ratio n ∧ ratio n < 1 + 1 / ((k : ℝ) + 1) := by
    exact frequently_near_one_of_not_question h _ (by positivity)
  obtain ⟨φ, hφmono, hφ⟩ := Filter.extraction_forall_of_frequently hfreq
  refine ⟨φ, hφmono, (fun k => (hφ k).1), ?_⟩
  have hupper : Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun k => (hφ k).1.le) (fun k => (hφ k).2.le)

/-- A strictly indexed subsequence tending to 1 is incompatible with any
uniform eventual multiplicative gap. -/
theorem not_question_of_subseq_tendsto_one {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => ratio (φ k)) atTop (𝓝 1)) :
    ¬ Erdos812Arithmetic.Question := by
  rintro ⟨c, hc, hgap⟩
  have hgap' : ∀ᶠ n : ℕ in atTop, 1 + c ≤ ratio n := by
    simpa only [ratio] using hgap
  have hgapφ : ∀ᶠ k : ℕ in atTop, 1 + c ≤ ratio (φ k) :=
    hφ.tendsto_atTop.eventually hgap'
  have hbound : 1 + c ≤ (1 : ℝ) := ge_of_tendsto hlim hgapφ
  linarith

/-- Failure of the question is equivalent to the existence of a subsequence of
the real ratios converging to 1.  Both directions are conditional statements. -/
theorem not_question_iff_exists_subseq_tendsto_one :
    ¬ Erdos812Arithmetic.Question ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => ratio (φ k)) atTop (𝓝 1) := by
  constructor
  · intro h
    obtain ⟨φ, hφ, _, hlim⟩ := exists_subseq_tendsto_one_of_not_question h
    exact ⟨φ, hφ, hlim⟩
  · rintro ⟨φ, hφ, hlim⟩
    exact not_question_of_subseq_tendsto_one hφ hlim

/-- If the ratios are nondecreasing on a tail, the unconditional frequent
`√2` bound becomes an eventual strict bound. -/
theorem eventually_gt_sqrt_two_of_nondecreasing (N : ℕ)
    (hmono : MonotoneOn ratio (Set.Ici N)) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt 2 < ratio n := by
  obtain ⟨m, hmN, hmbig⟩ :=
    frequently_atTop.mp SqrtRatioRamsey.ramsey_ratio_frequently_gt_sqrt_two N
  have hm : Real.sqrt 2 < ratio m := by simpa only [ratio] using hmbig
  apply eventually_atTop.mpr
  refine ⟨m, ?_⟩
  intro n hmn
  exact lt_of_lt_of_le hm (hmono hmN (le_trans hmN hmn) hmn)

/-- If the ratios are nonincreasing on a tail, the same frequent bound shows
that every ratio on that tail is strictly greater than `√2`. -/
theorem eventually_gt_sqrt_two_of_nonincreasing (N : ℕ)
    (hanti : AntitoneOn ratio (Set.Ici N)) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt 2 < ratio n := by
  apply eventually_atTop.mpr
  refine ⟨N, ?_⟩
  intro n hnN
  obtain ⟨m, hnm, hmbig⟩ :=
    frequently_atTop.mp SqrtRatioRamsey.ramsey_ratio_frequently_gt_sqrt_two n
  have hm : Real.sqrt 2 < ratio m := by simpa only [ratio] using hmbig
  exact lt_of_lt_of_le hm (hanti hnN (le_trans hnN hnm) hnm)

/-- An eventually monotone ratio sequence, in either direction, would satisfy
the arithmetic question.  No convergence or boundedness is assumed. -/
theorem question_of_eventually_monotone
    (h : ∃ N : ℕ, MonotoneOn ratio (Set.Ici N) ∨ AntitoneOn ratio (Set.Ici N)) :
    Erdos812Arithmetic.Question := by
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.sqrt 2 < ratio n := by
    obtain ⟨N, hmono | hanti⟩ := h
    · exact eventually_gt_sqrt_two_of_nondecreasing N hmono
    · exact eventually_gt_sqrt_two_of_nonincreasing N hanti
  refine ⟨Real.sqrt 2 - 1, sub_pos.mpr Real.one_lt_sqrt_two, ?_⟩
  have hgap : ∀ᶠ n : ℕ in atTop, 1 + (Real.sqrt 2 - 1) ≤ ratio n := by
    filter_upwards [hlarge] with n hn
    linarith
  simpa only [ratio] using hgap

/-- It is enough to assume that adjacent ratios eventually compare in one
fixed direction; the direction is chosen once for the whole tail. -/
theorem question_of_eventually_adjacent_monotone
    (h : (∀ᶠ n : ℕ in atTop, ratio n ≤ ratio (n + 1)) ∨
      (∀ᶠ n : ℕ in atTop, ratio (n + 1) ≤ ratio n)) :
    Erdos812Arithmetic.Question := by
  rcases h with h | h
  · obtain ⟨N, hN⟩ := eventually_atTop.mp h
    exact question_of_eventually_monotone ⟨N, Or.inl (monotoneOn_nat_Ici_of_le_succ hN)⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp h
    exact question_of_eventually_monotone ⟨N, Or.inr (antitoneOn_nat_Ici_of_succ_le hN)⟩

/-- Under failure of the question neither direction of monotonicity can hold
on any tail of the ratio sequence. -/
theorem not_eventually_monotone_of_not_question (h : ¬ Erdos812Arithmetic.Question) :
    ¬ ∃ N : ℕ, MonotoneOn ratio (Set.Ici N) ∨ AntitoneOn ratio (Set.Ici N) :=
  fun hm => h (question_of_eventually_monotone hm)

/-- Under failure of the question the ratios have arbitrarily late strict
increases and arbitrarily late strict decreases. -/
theorem frequently_increase_and_decrease_of_not_question
    (h : ¬ Erdos812Arithmetic.Question) :
    (∃ᶠ n : ℕ in atTop, ratio n < ratio (n + 1)) ∧
      (∃ᶠ n : ℕ in atTop, ratio (n + 1) < ratio n) := by
  constructor
  · by_contra hnot
    have hanti : ∀ᶠ n : ℕ in atTop, ratio (n + 1) ≤ ratio n :=
      (Filter.not_frequently.mp hnot).mono (fun _ hn => le_of_not_gt hn)
    exact h (question_of_eventually_adjacent_monotone (Or.inr hanti))
  · by_contra hnot
    have hmono : ∀ᶠ n : ℕ in atTop, ratio n ≤ ratio (n + 1) :=
      (Filter.not_frequently.mp hnot).mono (fun _ hn => le_of_not_gt hn)
    exact h (question_of_eventually_adjacent_monotone (Or.inl hmono))

#print axioms ratio
#print axioms sqrt_two_le_of_tendsto
#print axioms eventually_gt_of_lt_sqrt_two
#print axioms eventually_ge_midpoint_of_tendsto
#print axioms question_of_tendsto
#print axioms not_tendsto_of_not_question
#print axioms not_exists_limit_of_not_question
#print axioms question_of_cauchy
#print axioms not_cauchy_of_not_question
#print axioms frequently_near_one_of_not_question
#print axioms not_question_iff_frequently_near_one
#print axioms oscillation_of_not_question
#print axioms exists_subseq_tendsto_one_of_not_question
#print axioms not_question_of_subseq_tendsto_one
#print axioms not_question_iff_exists_subseq_tendsto_one
#print axioms eventually_gt_sqrt_two_of_nondecreasing
#print axioms eventually_gt_sqrt_two_of_nonincreasing
#print axioms question_of_eventually_monotone
#print axioms question_of_eventually_adjacent_monotone
#print axioms not_eventually_monotone_of_not_question
#print axioms frequently_increase_and_decrease_of_not_question

end Erdos812RatioConvergence
