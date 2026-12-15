import Submission.Indep1057

/-!
# Finite checks for the Richert–Liouville and correction approach

These are elementary supporting statements.  They do not establish any
analytic asymptotic, the smooth-shifted prime supply, or Erdős 1057.  The
associated research note explains the analytic inputs and unproved gaps.
-/

open scoped BigOperators

namespace RichertLiouville1057

/-- The logarithmic endpoint inequality, proved using Mathlib's rigorous
    upper and lower bounds for the positive atanh series. -/
theorem endpoint_log_margin :
    (4 : ℝ) + 3 * Real.log (4 / 3) - 12 * Real.log (3 / 2)
      ≤ -94231 / 42875000 := by
  have hU := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 7)
    (by norm_num) (by norm_num) 2
  have hL := Real.sum_range_le_log_div (x := (1 : ℝ) / 5)
    (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hU hL
  linarith


/-- The cubic upper bound for the logarithm used in the endpoint estimate.
    This holds on the whole nonnegative half-line. -/
theorem log_one_add_cubic_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x^2 / 2 + x^3 / 3 := by
  let F : ℝ → ℝ := fun u => u - u^2/2 + u^3/3 - Real.log (1+u)
  have hdiff : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (u^3/(1+u)) u := by
    intro u hu
    have hpos : (0 : ℝ) < 1 + u := by simp only [Set.mem_Ici] at hu; linarith
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1+t)) ((1+u)⁻¹) u := by
      simpa only [zero_add, mul_one, Function.comp_def] using
        (Real.hasDerivAt_log (ne_of_gt hpos)).comp u
          ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u))
    have hpoly : HasDerivAt (fun t : ℝ => t - t^2/2 + t^3/3) (1-u+u^2) u := by
      have H := (((hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).div_const 2)).add
        (((hasDerivAt_id u).pow 3).div_const 3))
      convert H using 1 <;> try rfl
      all_goals simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      all_goals ring
    have h := hpoly.sub hlog
    convert h using 1 <;> try rfl
    all_goals field_simp
    all_goals ring
  have hmono : MonotoneOn F (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro u hu
      exact (hdiff u hu).continuousAt.continuousWithinAt
    · intro u hu
      have hu0 : u ∈ Set.Ici (0 : ℝ) := interior_subset hu
      exact (hdiff u hu0).hasDerivWithinAt
    · intro u hu
      have hu0 : u ∈ Set.Ici (0 : ℝ) := interior_subset hu
      have hv : 0 ≤ u := hu0
      exact div_nonneg (pow_nonneg hv _) (by linarith)
  have h := hmono (by simp) (by simpa using hx) hx
  simpa [F, add_comm] using h

/-- A quadratic upper bound on the range needed for the unweighted
    three-prime simplex estimate. -/
theorem log_one_add_quadratic_upper {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    Real.log (1+x) ≤ x - x^2 / 6 := by
  let F : ℝ → ℝ := fun u => u - u^2/6 - Real.log (1+u)
  have hdiff : ∀ u ∈ Set.Icc (0 : ℝ) 2,
      HasDerivAt F (u * (2-u)/(3*(1+u))) u := by
    intro u hu
    have hpos : (0 : ℝ) < 1 + u := by simp only [Set.mem_Icc] at hu; linarith
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1+t)) ((1+u)⁻¹) u := by
      simpa only [zero_add, mul_one, Function.comp_def] using
        (Real.hasDerivAt_log (ne_of_gt hpos)).comp u
          ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u))
    have hpoly : HasDerivAt (fun t : ℝ => t - t^2/6) (1-u/3) u := by
      have H := ((hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).div_const 6))
      convert H using 1 <;> try rfl
      all_goals simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one]
      all_goals ring
    have h := hpoly.sub hlog
    convert h using 1 <;> try rfl
    all_goals field_simp
    all_goals ring
  have hmono : MonotoneOn F (Set.Icc (0 : ℝ) 2) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 2)
    · intro u hu
      exact (hdiff u hu).continuousAt.continuousWithinAt
    · intro u hu
      have hu0 : u ∈ Set.Icc (0 : ℝ) 2 := interior_subset hu
      exact (hdiff u hu0).hasDerivWithinAt
    · intro u hu
      have hu0 : u ∈ Set.Icc (0 : ℝ) 2 := interior_subset hu
      rcases hu0 with ⟨hu0, hu2⟩
      exact div_nonneg (mul_nonneg hu0 (by linarith)) (by positivity)
  have h := hmono (by norm_num) ⟨h0, h2⟩ h0
  simpa [F, add_comm] using h

/-- A stronger endpoint estimate, after bounding `log (1 + u)` by its
    cubic alternating Taylor polynomial in the triple integral.  The
    integral reduction itself is not formalized in this file. -/
theorem cubic_endpoint_log_margin :
    (479 : ℝ) / 36 + 3 * Real.log (4 / 3) - 35 * Real.log (3 / 2)
      ≤ -1717369 / 77175000 := by
  have hU := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 7)
    (by norm_num) (by norm_num) 2
  have hL := Real.sum_range_le_log_div (x := (1 : ℝ) / 5)
    (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hU hL
  linarith

/-- The stronger endpoint margin still dominates the original coarse
    domain-change allowance at `e = 10^(-9)`. -/
theorem cubic_continuity_rational_margin :
    (-1717369 : ℚ) / 77175000 + 40000 / 1000000000 ≤ -1 / 50 := by
  norm_num

/-- Arithmetic sum of the refined simplex-volume and weight-variation bounds.
    The geometric/integral estimates producing these terms are paper-level. -/
theorem refined_lipschitz_rational_margin :
    (13122 : ℚ) / 25 + 2539107 / 5000 + 944784 / 15625 +
      19683 / 320000 ≤ 1100 := by
  norm_num

/-- With the refined allowance, the larger choice `e = 10^(-5)` retains a
    negative margin of at least `1/100`. -/
theorem refined_continuity_rational_margin :
    (-1717369 : ℚ) / 77175000 + 1100 / 100000 ≤ -1 / 100 := by
  norm_num

/-- Numerical constants used in the independent rough-composite criterion.
    The analytic simplex estimate and sieve lower bound are not formalized. -/
theorem log_two_sieve_lower : Real.log (2 : ℝ) ≥ 69 / 100 := by
  have H := Real.sum_range_le_log_div (x := (1 : ℝ) / 3)
    (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at H
  linarith

theorem composite_endpoint_numeric_margin :
    (10 : ℝ) / 9 * Real.log 2 + Real.log 3 / 2 + 85 / 144 +
      100 / 100000 ≤ 48 / 25 := by
  have H2 := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 3)
    (by norm_num) (by norm_num) 3
  have H3 := Real.log_div_le_sum_range_add (x := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at H2 H3
  linarith

theorem composite_lipschitz_rational_margin :
    (36 : ℚ) / 2 * 2 + 216 / 6 * (129/100) +
      1296 / 24 * (72/625) + 7776 / 120 * (1/9600) ≤ 100 := by
  norm_num

/-- Exact rational evaluation of the alternating-series upper bound used for
    the endpoint Richert–Liouville mean. -/
theorem endpoint_rational_margin :
    (4 : ℚ) + 3 * (88087 / 306180) - 12 * (29053 / 71680)
      = -1811 / 2612736 := by
  norm_num

/-- With the stronger atanh-series endpoint estimate, the explicit
    continuity allowance retains the simpler bound `-1/500`. -/
theorem strong_continuity_rational_margin :
    (-94231 : ℚ) / 42875000 + 40000 / 1000000000 ≤ -1 / 500 := by
  norm_num

/-- The alternating-series bound independently leaves a negative margin of
    at least `1/2000` with the same explicit continuity allowance. -/
theorem continuity_rational_margin :
    (-1811 : ℚ) / 2612736 + 40000 / 1000000000 ≤ -1 / 2000 := by
  norm_num

/-- The arithmetic bound used to control the five compact simplex integrals. -/
theorem lipschitz_rational_margin :
    (1764 : ℚ) + 5292 + 10584 + 15876 ≤ 40000 := by
  norm_num

/-- Abstract pointwise parity inequality.  In the analytic application `prime`
    indicates primality, `sgn` is Liouville's sign on a squarefree rough label,
    and `w` is the Richert weight. -/
theorem parity_pointwise (w sgn : ℝ) (prime : Prop) [Decidable prime]
    (hw : w ≤ 1) (hsign : sgn = 1 ∨ sgn = -1)
    (hcomposite : ¬ prime → sgn = -1 → w ≤ 0) :
    (1 - sgn) * w ≤ if prime then 2 else 0 := by
  by_cases hp : prime
  · simp only [hp, ↓reduceIte]
    rcases hsign with hs | hs <;> rw [hs] <;> nlinarith
  · simp only [hp, ↓reduceIte]
    rcases hsign with hs | hs
    · rw [hs]
      norm_num
    · have hw0 := hcomposite hp hs
      rw [hs]
      nlinarith

/-- The pointwise parity bound summed over a finite family. -/
theorem parity_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (w sgn : α → ℝ) (prime : α → Prop)
    [DecidablePred prime]
    (hw : ∀ a ∈ S, w a ≤ 1)
    (hsign : ∀ a ∈ S, sgn a = 1 ∨ sgn a = -1)
    (hcomposite : ∀ a ∈ S, ¬ prime a → sgn a = -1 → w a ≤ 0) :
    (∑ a ∈ S, (1 - sgn a) * w a) ≤ 2 * ((S.filter prime).card : ℝ) := by
  calc
    (∑ a ∈ S, (1 - sgn a) * w a)
        ≤ ∑ a ∈ S, (if prime a then (2 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro a ha
          exact parity_pointwise (w a) (sgn a) (prime a)
            (hw a ha) (hsign a ha) (hcomposite a ha)
    _ = 2 * ((S.filter prime).card : ℝ) := by
      simp [Finset.sum_ite, mul_comm]

/-- A correcting subset from a disjoint prime reservoir is uniquely recoverable
    together with its bulk subset.  Consequently every member of `F` yields a
    different Carmichael number bounded by `X^(t+r)`.

    The theorem assumes the existence of the correctors; it does not assert
    any residue-mixing statement. -/
theorem corrected_family_count
    (A B : Finset ℕ) (F : Finset (Finset ℕ)) (M t r X : ℕ)
    (corr : Finset ℕ → Finset ℕ)
    (hX : 1 ≤ X) (ht : 2 ≤ t) (hdis : Disjoint A B)
    (hprime : ∀ p ∈ A ∪ B, p.Prime)
    (hdiv : ∀ p ∈ A ∪ B, p - 1 ∣ M)
    (hbound : ∀ p ∈ A ∪ B, p ≤ X)
    (hF : ∀ S ∈ F, S ⊆ A ∧ S.card = t ∧ corr S ⊆ B ∧
      (corr S).card ≤ r ∧ (∏ p ∈ S ∪ corr S, p) ≡ 1 [MOD M]) :
    (F.card : ℝ) ≤ Erdos1057.carmichaelCounting ((X : ℝ) ^ (t + r)) := by
  classical
  let G := Erdos1057Indep.goodSubsets M (t + r) (A ∪ B)
  have hrec : ∀ S ∈ F, (S ∪ corr S) ∩ A = S := by
    intro S hS
    obtain ⟨hSA, _, hCB, _, _⟩ := hF S hS
    apply Finset.ext
    intro p
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hpA⟩
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hdis) hpA (hCB h))
    · intro hp
      exact ⟨Or.inl hp, hSA hp⟩
  have hcard : F.card ≤ G.card := by
    apply Finset.card_le_card_of_injOn (fun S : Finset ℕ ↦ S ∪ corr S)
    · intro S hS
      obtain ⟨hSA, hScard, hCB, hCcard, hmod⟩ := hF S hS
      have hlocaldis : Disjoint S (corr S) := hdis.mono hSA hCB
      have hsub : S ∪ corr S ⊆ A ∪ B :=
        Finset.union_subset (hSA.trans Finset.subset_union_left)
          (hCB.trans Finset.subset_union_right)
      have hc : (S ∪ corr S).card = t + (corr S).card := by
        rw [Finset.card_union_of_disjoint hlocaldis, hScard]
      change S ∪ corr S ∈ Erdos1057Indep.goodSubsets M (t + r) (A ∪ B)
      simp only [Erdos1057Indep.goodSubsets, Finset.mem_filter,
        Finset.mem_powerset]
      refine ⟨hsub, ?_, ?_, hmod⟩
      · omega
      · omega
    · intro S hS T hT heq
      have heq' := congrArg (fun U : Finset ℕ ↦ U ∩ A) heq
      simpa only [hrec S hS, hrec T hT] using heq'
  have hcnt := Erdos1057Indep.good_subsets_count_le M (t + r) X (A ∪ B)
    hX hprime hdiv hbound
  exact (by exact_mod_cast hcard : (F.card : ℝ) ≤ G.card).trans hcnt

#print axioms endpoint_log_margin
#print axioms log_one_add_cubic_upper
#print axioms log_one_add_quadratic_upper
#print axioms cubic_endpoint_log_margin
#print axioms cubic_continuity_rational_margin
#print axioms refined_lipschitz_rational_margin
#print axioms refined_continuity_rational_margin
#print axioms log_two_sieve_lower
#print axioms composite_endpoint_numeric_margin
#print axioms composite_lipschitz_rational_margin
#print axioms endpoint_rational_margin
#print axioms strong_continuity_rational_margin
#print axioms continuity_rational_margin
#print axioms lipschitz_rational_margin
#print axioms parity_pointwise
#print axioms parity_sum
#print axioms corrected_family_count

end RichertLiouville1057
