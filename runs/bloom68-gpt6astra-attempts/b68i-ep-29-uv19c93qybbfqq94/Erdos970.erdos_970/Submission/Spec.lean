import FormalConjecturesUtil
import Submission.JacobsthalBounds
import Submission.PrimeCover
import Submission.FinitePrimeCover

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

/-- An elementary uniform witness ensures that the infimum is attained. -/
theorem factorial_isJacobsthalBound (k : ℕ) :
    IsJacobsthalBound k (k + 1).factorial :=
  JacobsthalBounds.factorial_uniform_bound k

theorem jacobsthal_bound_nonempty (k : ℕ) :
    ∃ m, IsJacobsthalBound k m :=
  ⟨(k + 1).factorial, factorial_isJacobsthalBound k⟩

theorem isJacobsthalBound_jacobsthalFunction (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) :=
  Nat.sInf_mem (jacobsthal_bound_nonempty k)

theorem isJacobsthalBound_mono {k m m' : ℕ}
    (h : IsJacobsthalBound k m) (hm : m ≤ m') : IsJacobsthalBound k m' := by
  intro n hn hc a
  obtain ⟨i, hi, hg⟩ := h n hn hc a
  exact ⟨i, hi.trans_le hm, hg⟩

theorem isJacobsthalBound_iff {k m : ℕ} :
    IsJacobsthalBound k m ↔ jacobsthalFunction k ≤ m := by
  exact ⟨fun h => Nat.sInf_le h,
    fun h => isJacobsthalBound_mono (isJacobsthalBound_jacobsthalFunction k) h⟩

theorem jacobsthalFunction_pos (k : ℕ) : 0 < jacobsthalFunction k := by
  obtain ⟨i, hi, _⟩ := isJacobsthalBound_jacobsthalFunction k 1 (by decide) (by simp) 0
  omega

theorem jacobsthalFunction_le_factorial (k : ℕ) :
    jacobsthalFunction k ≤ (k + 1).factorial :=
  isJacobsthalBound_iff.mp (factorial_isJacobsthalBound k)

theorem jacobsthalFunction_mono : Monotone jacobsthalFunction := by
  intro k l hkl
  apply isJacobsthalBound_iff.mp
  intro n hn hc a
  exact isJacobsthalBound_jacobsthalFunction l n hn (hc.trans hkl) a

/-- An integral covering formulation of the conjectured uniform constant. -/
theorem quadratic_iff_integer_bound :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    (∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, 0 < k → IsJacobsthalBound k (D * k ^ 2)) := by
  constructor
  · rintro ⟨C, hC, hquad⟩
    obtain ⟨D, hD⟩ := exists_nat_gt C
    have hDpos : 0 < D := by exact_mod_cast (lt_trans hC hD)
    refine ⟨D, hDpos, ?_⟩
    intro k hk
    apply isJacobsthalBound_iff.mpr
    have hb : (jacobsthalFunction k : ℝ) ≤ (D : ℝ) * k ^ 2 :=
      (hquad k hk).trans (mul_le_mul_of_nonneg_right hD.le (sq_nonneg _))
    exact_mod_cast hb
  · rintro ⟨D, hD, hb⟩
    refine ⟨(D : ℝ), by exact_mod_cast hD, ?_⟩
    intro k hk
    exact_mod_cast isJacobsthalBound_iff.mp (hb k hk)

/-- The interval bound is exactly the absence of a prime-residue cover. -/
theorem isJacobsthalBound_iff_not_primeResidueCover (k m : ℕ) :
    IsJacobsthalBound k m ↔ ¬ JacobsthalBounds.PrimeResidueCover k m :=
  JacobsthalBounds.uniform_bound_iff_not_primeResidueCover k m

/-- A prime-residue cover is exactly a strict lower bound on the Jacobsthal function. -/
theorem primeResidueCover_iff_lt (k m : ℕ) :
    JacobsthalBounds.PrimeResidueCover k m ↔ m < jacobsthalFunction k := by
  constructor
  · intro hc
    by_contra! hm
    exact (isJacobsthalBound_iff_not_primeResidueCover k m).mp
      (isJacobsthalBound_iff.mpr hm) hc
  · intro h
    by_contra hc
    have hm := isJacobsthalBound_iff.mp
      ((isJacobsthalBound_iff_not_primeResidueCover k m).mpr hc)
    exact (not_lt_of_ge hm) h

/-- An interval bound can be checked using only a finite table of small-prime residues. -/
theorem isJacobsthalBound_iff_finite_cost (k m : ℕ) :
    IsJacobsthalBound k m ↔
      ∀ P : Finset ℕ, P ⊆ (Finset.range m).filter Nat.Prime →
        ∀ r : Fin m → Fin m,
          (∀ p : Fin m, (p : ℕ) ∈ P → (r p : ℕ) < p) →
          k < P.card +
            (JacobsthalBounds.uncoveredIndices P
              (JacobsthalBounds.extendFiniteResidues r) m).card := by
  rw [isJacobsthalBound_iff_not_primeResidueCover,
    JacobsthalBounds.primeResidueCover_iff_finite]
  simp only [not_exists, not_and, not_le]

/-- The conjecture is a uniform noncoverage assertion at an integral quadratic scale. -/
theorem quadratic_iff_no_primeResidueCover :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    (∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, 0 < k →
      ¬ JacobsthalBounds.PrimeResidueCover k (D * k ^ 2)) := by
  rw [quadratic_iff_integer_bound]
  simp_rw [isJacobsthalBound_iff_not_primeResidueCover]

/-- The same conjecture as an explicit lower bound for finite covering costs. -/
theorem quadratic_iff_finite_cost :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    (∃ D : ℕ, 0 < D ∧ ∀ k : ℕ, 0 < k →
      ∀ P : Finset ℕ, P ⊆ (Finset.range (D * k ^ 2)).filter Nat.Prime →
        ∀ r : Fin (D * k ^ 2) → Fin (D * k ^ 2),
          (∀ p : Fin (D * k ^ 2), (p : ℕ) ∈ P → (r p : ℕ) < p) →
          k < P.card +
            (JacobsthalBounds.uncoveredIndices P
              (JacobsthalBounds.extendFiniteResidues r) (D * k ^ 2)).card) := by
  rw [quadratic_iff_integer_bound]
  simp_rw [isJacobsthalBound_iff_finite_cost]

/-- Its negation requires arbitrarily large quadratic-scale prime-residue covers. -/
theorem negation_iff_primeResidueCovers :
    (¬ ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
    (∀ D : ℕ, 0 < D → ∃ k : ℕ, 0 < k ∧
      JacobsthalBounds.PrimeResidueCover k (D * k ^ 2)) := by
  rw [quadratic_iff_no_primeResidueCover]
  push Not
  rfl

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
