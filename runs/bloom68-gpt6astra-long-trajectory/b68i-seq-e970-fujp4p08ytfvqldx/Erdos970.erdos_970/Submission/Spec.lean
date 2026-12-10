import FormalConjecturesUtil
import Submission.JacobsthalBounds
import Submission.PrimeCover

/-!
# Erdős Problem 970

*References:*
- [erdosproblems.com/970](https://www.erdosproblems.com/970)
- [FGKMT18] Ford, Kevin and Green, Ben and Konyagin, Sergei and Maynard, James and Tao, Terence,
  *Long gaps between primes*. J. Amer. Math. Soc. (2018), 65-105.
- [Iw78] Iwaniec, Henryk, *On the problem of {J}acobsthal*. Demonstratio Math. (1978), 225--231.
-/

namespace Erdos970

/--
`IsJacobsthalBound k m` says that every interval of `m` consecutive integers contains an
integer coprime to every positive natural number having at most `k` distinct prime factors.
-/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/--
Jacobsthal's function, uniformly parametrized by the maximum number of distinct prime factors.
-/
noncomputable def jacobsthalFunction (k : ℕ) : ℕ :=
  sInf {m : ℕ | IsJacobsthalBound k m}

/-- A uniform elementary witness for the set defining the infimum. -/
theorem isJacobsthalBound_factorial (k : ℕ) :
    IsJacobsthalBound k ((k + 1) * k.factorial) :=
  fun n hn hk a => Aux.exists_coprime_in_factorial_interval k n hn hk a

theorem jacobsthal_bounds_nonempty (k : ℕ) :
    {m : ℕ | IsJacobsthalBound k m}.Nonempty :=
  ⟨(k + 1) * k.factorial, isJacobsthalBound_factorial k⟩

theorem IsJacobsthalBound.mono_length {k m M : ℕ}
    (h : IsJacobsthalBound k m) (hmM : m ≤ M) : IsJacobsthalBound k M := by
  intro n hn hk a
  obtain ⟨i, hi, hc⟩ := h n hn hk a
  exact ⟨i, hi.trans_le hmM, hc⟩

theorem IsJacobsthalBound.mono_factors {k K m : ℕ}
    (h : IsJacobsthalBound K m) (hkK : k ≤ K) : IsJacobsthalBound k m := by
  intro n hn hk a
  exact h n hn (hk.trans hkK) a

/-- The natural-number infimum is attained; it is not an empty-set default. -/
theorem isJacobsthalBound_jacobsthalFunction (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) :=
  Nat.sInf_mem (jacobsthal_bounds_nonempty k)

theorem isJacobsthalBound_iff_le (k m : ℕ) :
    IsJacobsthalBound k m ↔ jacobsthalFunction k ≤ m := by
  constructor
  · exact fun h => Nat.sInf_le h
  · exact fun h => (isJacobsthalBound_jacobsthalFunction k).mono_length h

theorem jacobsthalFunction_le_factorial (k : ℕ) :
    jacobsthalFunction k ≤ (k + 1) * k.factorial :=
  (isJacobsthalBound_iff_le k _).mp (isJacobsthalBound_factorial k)

theorem jacobsthalFunction_mono : Monotone jacobsthalFunction := by
  intro k K hkK
  exact (isJacobsthalBound_iff_le k _).mp
    ((isJacobsthalBound_jacobsthalFunction K).mono_factors hkK)

theorem jacobsthalFunction_pos (k : ℕ) : 0 < jacobsthalFunction k := by
  obtain ⟨i, hi, _⟩ := isJacobsthalBound_jacobsthalFunction k 1
    (by decide) (by simp) 0
  omega

theorem jacobsthalFunction_zero : jacobsthalFunction 0 = 1 := by
  have h := jacobsthalFunction_le_factorial 0
  have hpos := jacobsthalFunction_pos 0
  simpa using Nat.le_antisymm h hpos

theorem jacobsthalFunction_one : jacobsthalFunction 1 = 2 := by
  have hle : jacobsthalFunction 1 ≤ 2 := by
    simpa using jacobsthalFunction_le_factorial 1
  have hgt : 1 < jacobsthalFunction 1 := by
    by_contra h
    have hb : IsJacobsthalBound 1 1 :=
      (isJacobsthalBound_jacobsthalFunction 1).mono_length (by omega)
    obtain ⟨i, hi, hc⟩ := hb 2 (by decide) (by norm_num) 0
    have hi0 : i = 0 := by omega
    simp [hi0] at hc
  omega

/-- The interval-bound predicate permits arbitrary forbidden prime residues. -/
theorem isJacobsthalBound_iff_primeAvoidance (k m : ℕ) :
    IsJacobsthalBound k m ↔ Aux.PrimeAvoidanceBound k m :=
  Aux.isJacobsthalBound_iff_primeAvoidanceBound k m

/-- Every length below the uniform minimum admits a finite prime-residue cover. -/
theorem lt_jacobsthalFunction_iff_exists_cover (k m : ℕ) :
    m < jacobsthalFunction k ↔
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ P.card ≤ k ∧
        ∃ r : ℕ → ℤ, ∃ a : ℤ, Aux.PrimeResidueCover P r a m := by
  rw [← Nat.not_le, ← isJacobsthalBound_iff_le,
    isJacobsthalBound_iff_primeAvoidance,
    Aux.not_primeAvoidanceBound_iff_exists_cover]

/-- It suffices, and is necessary, to use an integer constant in the uniform
quadratic prime-avoidance bound. -/
theorem quadratic_bound_iff_primeAvoidance :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      Aux.PrimeAvoidanceBound k (C * k ^ 2) := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨N, hN⟩ := exists_nat_gt C
    have hNpos : 0 < N := by exact_mod_cast (hC.trans hN)
    refine ⟨N, hNpos, ?_⟩
    intro k hk
    apply (isJacobsthalBound_iff_primeAvoidance k _).mp
    apply (isJacobsthalBound_iff_le k _).mpr
    have h' : (jacobsthalFunction k : ℝ) ≤ (N : ℝ) * (k : ℝ) ^ 2 :=
      (h k hk).trans (mul_le_mul_of_nonneg_right hN.le (sq_nonneg _))
    exact_mod_cast h'
  · rintro ⟨C, hC, h⟩
    refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
    intro k hk
    have h' := (isJacobsthalBound_iff_le k _).mp
      ((isJacobsthalBound_iff_primeAvoidance k _).mpr (h k hk))
    exact_mod_cast h'

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
