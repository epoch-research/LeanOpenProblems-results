import Submission.PrimeSumBound

/-!
# Elementary bounds for the minimum prime support of pair sums

These are auxiliary results for Erdős problem 126. In particular, divergence of
`f` and a logarithmic lower bound do not establish that `f n / Real.log n`
tends to infinity.
-/

namespace PrimeSumBound

/-- The largest universal lower bound on the prime-support size among sets of
each prescribed cardinality. -/
def IsExtremal (f : ℕ → ℕ) : Prop :=
  ∀ n, IsGreatest
    {m | ∀ A : Finset ℕ, A.card = n → m ≤ (pairSumProduct A).primeFactors.card}
    (f n)

lemma factor_count_exists (n : ℕ) :
    ∃ k, ∃ A : Finset ℕ, A.card = n ∧ (pairSumProduct A).primeFactors.card = k :=
  ⟨_, Finset.range n, Finset.card_range n, rfl⟩

/-- The minimum prime-support size among sets of cardinality `n`. -/
noncomputable def extremum (n : ℕ) : ℕ := by
  classical
  exact Nat.find (factor_count_exists n)

/-- The defining minimum is attained, including at cardinality zero. -/
theorem extremum_attained (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧
      (pairSumProduct A).primeFactors.card = extremum n := by
  classical
  exact Nat.find_spec (factor_count_exists n)

theorem extremum_isExtremal : IsExtremal extremum := by
  classical
  intro n
  constructor
  · intro A hA
    exact Nat.find_min' (factor_count_exists n) ⟨A, hA, rfl⟩
  · intro m hm
    obtain ⟨A, hA, hmin⟩ := extremum_attained n
    exact (hm A hA).trans_eq hmin

theorem IsExtremal.unique {f g : ℕ → ℕ} (hf : IsExtremal f)
    (hg : IsExtremal g) : f = g := by
  funext n
  exact (hf n).unique (hg n)

theorem IsExtremal.eq_extremum {f : ℕ → ℕ} (hf : IsExtremal f) :
    f = extremum :=
  hf.unique extremum_isExtremal

/-- There is exactly one function with the extremal property. -/
theorem existsUnique_extremal : ∃! f : ℕ → ℕ, IsExtremal f := by
  refine ⟨extremum, extremum_isExtremal, ?_⟩
  intro f hf
  exact hf.eq_extremum

/-- Every extremal value is realized by a finite set of the prescribed size. -/
theorem IsExtremal.minimum_attained {f : ℕ → ℕ} (hf : IsExtremal f) (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ (pairSumProduct A).primeFactors.card = f n := by
  simpa only [hf.eq_extremum] using extremum_attained n

/-- The prime-support bound applied to an attaining set of cardinality `n`. -/
theorem IsExtremal.card_le_two_pow_add_one {f : ℕ → ℕ} (hf : IsExtremal f)
    (n : ℕ) : n ≤ 2 ^ (f n) + 1 := by
  obtain ⟨A, hA, hmin⟩ := hf.minimum_attained n
  have hbound := card_le_two_pow_primeFactors_card_add_one A
  change A.card ≤ 2 ^ (pairSumProduct A).primeFactors.card + 1 at hbound
  simpa only [hA, hmin] using hbound

/-- Extremal prime-support sizes tend to infinity with the cardinality.
This makes no assertion about the quotient by `Real.log n`. -/
theorem IsExtremal.tendsto_atTop {f : ℕ → ℕ} (hf : IsExtremal f) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro b
  refine ⟨2 ^ b + 2, ?_⟩
  intro n hn
  by_contra h
  have hpow : 2 ^ (f n) ≤ 2 ^ b :=
    pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2) (by omega)
  have hbound := hf.card_le_two_pow_add_one n
  omega

/-- A logarithmic lower bound, obtained by taking real logarithms of the
exponential cardinality bound. -/
theorem IsExtremal.log_lower_bound {f : ℕ → ℕ} (hf : IsExtremal f)
    {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) - 1) / Real.log 2 ≤ (f n : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbound : (n : ℝ) ≤ (2 : ℝ) ^ (f n) + 1 := by
    exact_mod_cast hf.card_le_two_pow_add_one n
  have hlog : Real.log ((n : ℝ) - 1) ≤ (f n : ℝ) * Real.log 2 := by
    calc
      Real.log ((n : ℝ) - 1) ≤ Real.log ((2 : ℝ) ^ (f n)) :=
        Real.log_le_log (by linarith) (by linarith)
      _ = (f n : ℝ) * Real.log 2 := Real.log_pow 2 (f n)
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

end PrimeSumBound
