import FormalConjecturesUtil
import Submission.Spare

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

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp E970.spare
  -- A fixed enlargement lets us use the large-interval result even for small k.
  let B := max M 1
  have hB : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨B + 1, by positivity, ?_⟩
  intro k hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hk1
  let X := B * (k:ℝ)^2
  have hBX : B ≤ X := le_mul_of_one_le_right hB0.le hk2
  have hx : 0 < X := hB0.trans_le hBX
  have hsize : (k:ℝ) ≤ Real.sqrt X :=
    (Real.le_sqrt (Nat.cast_nonneg _) hx.le).mpr (le_mul_of_one_le_left (sq_nonneg _) hB)
  have hbound : IsJacobsthalBound k (⌊X⌋₊ + 1) := by
    intro n hn hn' a
    obtain ⟨i, hi, ha⟩ := hM X ((le_max_left M 1).trans hBX) (-a) n.primeFactors
      (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) ((Nat.cast_le.mpr hn').trans hsize)
    refine ⟨i, Nat.lt_succ_of_le (Nat.le_floor (E970.mem_seg.mp hi).2), ?_⟩
    apply Nat.coprime_of_dvd
    intro p hp hi' hp'
    apply ha p (Nat.mem_primeFactors.mpr ⟨hp, hp', hn.ne'⟩)
    rw [sub_neg_eq_add, add_comm]
    exact Int.natCast_dvd.mpr hi'
  have hmin : jacobsthalFunction k ≤ ⌊X⌋₊ + 1 :=
    Nat.sInf_le (s := {m : ℕ | IsJacobsthalBound k m}) hbound
  calc
    _ ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hmin
    _ ≤ X + (k:ℝ)^2 := by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le hx.le) hk2
    _ = (B+1) * (k:ℝ)^2 := by rw [add_mul, one_mul]

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
