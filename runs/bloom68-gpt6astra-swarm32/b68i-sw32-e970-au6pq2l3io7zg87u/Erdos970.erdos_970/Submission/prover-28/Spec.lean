import FormalConjecturesUtil
import Submission.JacobsthalAux
import Submission.RationalAnchor
import Submission.SignedAnchor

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

/-- An auxiliary exponential bound, independent of the quadratic conjecture. -/
theorem isJacobsthalBound_two_pow (k : ℕ) : IsJacobsthalBound k (2 ^ k) := by
  intro n hn hk a
  obtain ⟨i, hi, hcop⟩ := exists_coprime_two_pow_interval n hn a
  exact ⟨i, hi.trans_le (Nat.pow_le_pow_right (by decide) hk), hcop⟩

/-- The set used to define the Jacobsthal function is nonempty. -/
theorem jacobsthal_bound_nonempty (k : ℕ) :
    {m : ℕ | IsJacobsthalBound k m}.Nonempty :=
  ⟨2 ^ k, isJacobsthalBound_two_pow k⟩

/-- The minimum defining the Jacobsthal function is itself a valid bound. -/
theorem isJacobsthalBound_jacobsthalFunction (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) :=
  csInf_mem (jacobsthal_bound_nonempty k)

/-- Any valid interval bound bounds the Jacobsthal function. -/
theorem jacobsthalFunction_le_of_bound {k m : ℕ} (h : IsJacobsthalBound k m) :
    jacobsthalFunction k ≤ m :=
  csInf_le' h

/-- The uniform exponential estimate for the function itself. -/
theorem jacobsthalFunction_le_two_pow (k : ℕ) : jacobsthalFunction k ≤ 2 ^ k :=
  jacobsthalFunction_le_of_bound (isJacobsthalBound_two_pow k)

/-- A positive uniform forward jump from each coprime point bounds all intervals. -/
theorem isJacobsthalBound_of_unit_step {k B : ℕ} (hB : 0 < B)
    (hstep : ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ b : ℤ, b.natAbs.Coprime n →
        ∃ t : ℕ, 0 < t ∧ t ≤ B ∧ (b + (t : ℤ)).natAbs.Coprime n) :
    IsJacobsthalBound k B := by
  classical
  intro n hn hk a
  have hex := exists_coprime_backward_offset n hn a
  let j := Nat.find hex
  have hj : (a - (j : ℤ)).natAbs.Coprime n := Nat.find_spec hex
  by_cases hj0 : j = 0
  · exact ⟨0, hB, by simpa [hj0] using hj⟩
  obtain ⟨t, ht, htB, hcop⟩ := hstep n hn hk (a - (j : ℤ)) hj
  have hjt : j ≤ t := by
    by_contra h
    have htj : t < j := by omega
    have he : a - ((j - t : ℕ) : ℤ) = a - (j : ℤ) + (t : ℤ) := by
      rw [Nat.cast_sub htj.le]
      ring
    have hbad : (a - ((j - t : ℕ) : ℤ)).natAbs.Coprime n := by
      rw [he]
      exact hcop
    exact Nat.find_min hex (by change j - t < j; omega) hbad
  refine ⟨t - j, by omega, ?_⟩
  have he : a + ((t - j : ℕ) : ℤ) = a - (j : ℤ) + (t : ℤ) := by
    rw [Nat.cast_sub hjt]
    ring
  rw [he]
  exact hcop

/-- A bounded multiplicative grid after each unit supplies an interval bound. -/
theorem isJacobsthalBound_of_unit_grid {k m : ℕ} (hm : 0 < m)
    (hgrid : ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ b : ℤ, b.natAbs.Coprime n →
        ∃ x y : ℕ, 0 < x ∧ x ≤ m ∧ 0 < y ∧ y ≤ m ∧
          (b + ((x * y : ℕ) : ℤ)).natAbs.Coprime n) :
    IsJacobsthalBound k (m ^ 2) := by
  apply isJacobsthalBound_of_unit_step (pow_pos hm 2)
  intro n hn hk b hb
  obtain ⟨x, y, hx0, hxm, hy0, hym, hcop⟩ := hgrid n hn hk b hb
  refine ⟨x * y, Nat.mul_pos hx0 hy0, ?_, hcop⟩
  simpa [pow_two] using Nat.mul_le_mul hxm hym

/-- A linear-size grid theorem would give exactly the conjectured quadratic estimate. -/
theorem quadratic_bound_of_unit_grids (C : ℕ) (hC : 0 < C)
    (hgrid : ∀ k : ℕ, 0 < k → ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ b : ℤ, b.natAbs.Coprime n →
        ∃ x y : ℕ, 0 < x ∧ x ≤ C * k ∧ 0 < y ∧ y ≤ C * k ∧
          (b + ((x * y : ℕ) : ℤ)).natAbs.Coprime n) :
    ∃ D > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ D * k ^ 2 := by
  refine ⟨(C : ℝ) ^ 2, by positivity, ?_⟩
  intro k hk
  have hb : IsJacobsthalBound k ((C * k) ^ 2) :=
    isJacobsthalBound_of_unit_grid (Nat.mul_pos hC hk) (hgrid k hk)
  calc
    (jacobsthalFunction k : ℝ) ≤ (((C * k) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (jacobsthalFunction_le_of_bound hb)
    _ = (C : ℝ) ^ 2 * (k : ℝ) ^ 2 := by push_cast; ring


/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
