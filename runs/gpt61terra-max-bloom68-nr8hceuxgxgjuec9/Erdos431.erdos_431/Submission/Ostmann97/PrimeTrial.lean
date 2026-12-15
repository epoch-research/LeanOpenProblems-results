import Submission.Ostmann97.Partial

/-! A small, structurally recursive trial-divisor test. The correctness proof
uses the prime criterion up to the square root, not native evaluation. -/
namespace OstmannPrimeTrial

def trialPrime (bound n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range bound).all (fun d =>
    if 2 ≤ d ∧ d < n then decide (n % d ≠ 0) else true)

theorem trialPrime_correct (bound n : ℕ) (hsize : n < bound*bound) :
    trialPrime bound n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn2, hdiv⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hn2, ?_⟩
    intro d hd2 hdroot hdvd
    have hdBound : d < bound := lt_of_le_of_lt hdroot (Nat.sqrt_lt.mpr hsize)
    have hdN : d < n := lt_of_le_of_lt hdroot (Nat.sqrt_lt_self (by omega))
    have h := hdiv d hdBound
    simp [hd2, hdN] at h
    exact h (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hdBound
    by_cases hd : 2 ≤ d ∧ d < n
    · have hnd : ¬ d ∣ n := by
        intro hdiv
        rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega
      have hmod : n%d ≠ 0 := by
        intro h
        exact hnd (Nat.dvd_of_mod_eq_zero h)
      simp [hd, hmod]
    · simp [hd]

#print axioms trialPrime_correct
end OstmannPrimeTrial
