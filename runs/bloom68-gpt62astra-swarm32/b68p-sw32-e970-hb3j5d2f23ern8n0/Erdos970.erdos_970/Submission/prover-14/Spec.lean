import FormalConjecturesUtil
import Submission.Proof.Actual14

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
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp JacobFinal14.noncover
  let C := b + 1
  have hC : 0 < C := Nat.succ_pos _
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  intro k hk
  -- At this length both the onset and the square-root restriction are satisfied,
  -- including when `k` is smaller than the onset.
  let X := C * k ^ 2
  have hX : b ≤ X := (Nat.le_succ b).trans (Nat.le_mul_of_pos_right _ (pow_pos hk _))
  have hkX : (k : ℝ) ≤ Real.sqrt X := calc
    (k : ℝ) = Real.sqrt (↑(k ^ 2 : ℕ) : ℝ) := by simp
    _ ≤ Real.sqrt X := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_mul_of_pos_left (k ^ 2) hC)
  suffices h : jacobsthalFunction k ≤ X by
    simpa only [X, Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr h
  apply Nat.sInf_le
  change IsJacobsthalBound k X
  intro n hn hcard a
  have h := hb X hX (a - 1) n.primeFactors (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
    (((Nat.cast_le (α := ℝ)).mpr hcard).trans hkX)
  unfold JacobJoin3.Covers at h
  push Not at h
  obtain ⟨z, hz, hfree⟩ := h
  obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hz
  let i := (z - a).toNat
  have hi : (i : ℤ) = z - a := Int.toNat_of_nonneg (by omega)
  refine ⟨i, by exact_mod_cast (by omega : (i : ℤ) < (X : ℤ)), ?_⟩
  rw [show a + (i : ℤ) = z by omega]
  by_contra hbad
  obtain ⟨p, hp, hpz, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  exact hfree p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩)
    (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpz))

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
