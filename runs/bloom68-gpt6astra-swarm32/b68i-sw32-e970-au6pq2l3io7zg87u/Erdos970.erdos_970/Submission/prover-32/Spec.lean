import FormalConjecturesUtil
import Submission.JacobsthalAux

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

/-- Exact CRT reformulation as avoidance of one residue at each selected prime. -/
theorem isJacobsthalBound_iff_prime_residues (k m : ℕ) :
    IsJacobsthalBound k m ↔
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
        ∀ b : ℕ → ℕ, ∃ i : ℕ, i < m ∧ ∀ p ∈ P, ¬ p ∣ b p + i := by
  classical
  constructor
  · intro h P hP hcard b
    have hne : ∀ p ∈ P, (id p : ℕ) ≠ 0 := fun p hp => (hP p hp).ne_zero
    have hpair : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
    let a := Nat.chineseRemainderOfFinset b id P hne hpair
    let n := ∏ p ∈ P, p
    have hn : 0 < n := Finset.prod_pos (fun p hp => (hP p hp).pos)
    have hncard : n.primeFactors.card ≤ k := by
      simpa only [n, Nat.primeFactors_prod hP] using hcard
    obtain ⟨i, hi, hcop⟩ := h n hn hncard (a : ℕ)
    have hicop : ((a : ℕ) + i).Coprime n := by exact_mod_cast hcop
    refine ⟨i, hi, ?_⟩
    intro p hp hpi
    have hpa : p ∣ (a : ℕ) + i :=
      ((a.property p hp).add_right i).dvd_iff (dvd_refl p) |>.mpr hpi
    have hpn : p ∣ n := Finset.dvd_prod_of_mem id hp
    exact (hP p hp).ne_one (Nat.eq_one_of_dvd_coprimes hicop hpa hpn)
  · intro h n hn hk a
    let b : ℕ → ℕ := fun p => (a % (p : ℤ)).toNat
    obtain ⟨i, hi, havoid⟩ := h n.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hk b
    refine ⟨i, hi, ?_⟩
    by_contra hnot
    obtain ⟨p, hp, hpa, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hpmem := hp.mem_primeFactors hpn hn.ne'
    apply havoid p hpmem
    have hcast : (b p : ℤ) = a % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast hp.ne_zero))
    have hpa' : (p : ℤ) ∣ a + (i : ℤ) := Int.natCast_dvd.mpr hpa
    have hdiff : (p : ℤ) ∣ a - a % (p : ℤ) := Int.dvd_self_sub_emod
    have hbi : (p : ℤ) ∣ (b p : ℤ) + (i : ℤ) := by
      rw [hcast]
      have hh := dvd_sub hpa' hdiff
      have he : (a + (i : ℤ)) - (a - a % (p : ℤ)) = a % (p : ℤ) + (i : ℤ) := by ring
      rw [he] at hh
      exact hh
    exact_mod_cast hbi


theorem isJacobsthalBound_two_pow (k : ℕ) : IsJacobsthalBound k (2 ^ k) := by
  intro n hn hk a
  obtain ⟨i, hi, hcop⟩ := exists_coprime_two_pow_interval n hn a
  exact ⟨i, hi.trans_le (Nat.pow_le_pow_right (by decide) hk), hcop⟩

theorem jacobsthal_bounds_nonempty (k : ℕ) :
    {m : ℕ | IsJacobsthalBound k m}.Nonempty :=
  ⟨2 ^ k, isJacobsthalBound_two_pow k⟩

theorem jacobsthalFunction_isBound (k : ℕ) :
    IsJacobsthalBound k (jacobsthalFunction k) :=
  Nat.sInf_mem (jacobsthal_bounds_nonempty k)

theorem jacobsthalFunction_le_two_pow (k : ℕ) : jacobsthalFunction k ≤ 2 ^ k :=
  Nat.sInf_le (isJacobsthalBound_two_pow k)

theorem jacobsthalFunction_pos (k : ℕ) : 0 < jacobsthalFunction k := by
  obtain ⟨i, hi, _⟩ := jacobsthalFunction_isBound k 1 (by decide) (by simp) 0
  omega

theorem jacobsthalFunction_mono : Monotone jacobsthalFunction := by
  intro k l hkl
  apply Nat.sInf_le
  intro n hn hk a
  exact jacobsthalFunction_isBound l n hn (hk.trans hkl) a

/-- A uniform interval bound remains valid when the permitted length increases. -/
theorem IsJacobsthalBound.mono_length {k m l : ℕ}
    (hm : IsJacobsthalBound k m) (hml : m ≤ l) : IsJacobsthalBound k l := by
  intro n hn hk a
  obtain ⟨i, hi, hcop⟩ := hm n hn hk a
  exact ⟨i, hi.trans_le hml, hcop⟩

theorem jacobsthalFunction_le_iff_bound (k m : ℕ) :
    jacobsthalFunction k ≤ m ↔ IsJacobsthalBound k m := by
  exact ⟨fun h => (jacobsthalFunction_isBound k).mono_length h,
    fun h => Nat.sInf_le h⟩

/-- The real quadratic estimate is equivalent to a uniform natural interval bound. -/
theorem quadratic_real_iff_nat_bound :
    (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2) ↔
      ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 0 < k → IsJacobsthalBound k (C * k ^ 2) := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨D, hD⟩ := exists_nat_gt C
    have hDp : 0 < D := by exact_mod_cast (hC.trans hD)
    refine ⟨D, hDp, ?_⟩
    intro k hk
    apply (jacobsthalFunction_le_iff_bound k (D * k ^ 2)).mp
    have hbound : (jacobsthalFunction k : ℝ) ≤ (D : ℝ) * (k : ℝ) ^ 2 :=
      (h k hk).trans (mul_le_mul_of_nonneg_right hD.le (sq_nonneg _))
    exact_mod_cast hbound
  · rintro ⟨C, hC, h⟩
    refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
    intro k hk
    have hbound := (jacobsthalFunction_le_iff_bound k (C * k ^ 2)).mpr (h k hk)
    exact_mod_cast hbound

/-- Exact finite residue covers required to refute the quadratic estimate. -/
theorem not_quadratic_iff_prime_covers :
    (¬ (∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ C * k ^ 2)) ↔
    ∀ C : ℕ, 0 < C → ∃ k : ℕ, 0 < k ∧
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ P.card ≤ k ∧
        ∃ b : ℕ → ℕ, ∀ i : ℕ, i < C * k ^ 2 →
          ∃ p ∈ P, p ∣ b p + i := by
  classical
  rw [quadratic_real_iff_nat_bound]
  simp only [isJacobsthalBound_iff_prime_residues]
  push Not
  rfl


/-- The interval from 2 to the integer preceding the next prime gives a lower bound. -/
theorem nth_prime_sub_one_le_jacobsthalFunction (k : ℕ) :
    Nat.nth Nat.Prime k - 1 ≤ jacobsthalFunction k := by
  let p := Nat.nth Nat.Prime k
  have hp : 2 ≤ p := (Nat.prime_nth_prime k).two_le
  have hs : (Nat.factorial (p - 1)).primeFactors ⊆ Nat.primesBelow p := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hle : q ≤ p - 1 := hqp.dvd_factorial.mp hqd
    exact Nat.mem_primesBelow.mpr ⟨by omega, hqp⟩
  have hk : (Nat.factorial (p - 1)).primeFactors.card ≤ k := by
    have := Finset.card_le_card hs
    simpa only [Nat.primesBelow_card_eq_primeCounting', p,
      Nat.primeCounting'_nth_eq] using this
  by_contra h
  have hlt : jacobsthalFunction k < p - 1 := by omega
  obtain ⟨i, hi, hcop⟩ := jacobsthalFunction_isBound k
    (Nat.factorial (p - 1)) (Nat.factorial_pos _) hk 2
  have hicop : (2 + i).Coprime (Nat.factorial (p - 1)) := by
    exact_mod_cast hcop
  have hdvd : 2 + i ∣ Nat.factorial (p - 1) :=
    Nat.dvd_factorial (by omega) (by omega)
  have heq := hicop.eq_one_of_dvd hdvd
  omega

theorem lt_jacobsthalFunction (k : ℕ) : k < jacobsthalFunction k := by
  have := nth_prime_sub_one_le_jacobsthalFunction k
  have := Nat.add_two_le_nth_prime k
  omega

@[simp] theorem jacobsthalFunction_zero : jacobsthalFunction 0 = 1 := by
  have := jacobsthalFunction_le_two_pow 0
  have := lt_jacobsthalFunction 0
  norm_num at *
  omega

@[simp] theorem jacobsthalFunction_one : jacobsthalFunction 1 = 2 := by
  have := jacobsthalFunction_le_two_pow 1
  have := lt_jacobsthalFunction 1
  norm_num at *
  omega

@[simp] theorem jacobsthalFunction_two : jacobsthalFunction 2 = 4 := by
  have := jacobsthalFunction_le_two_pow 2
  have := nth_prime_sub_one_le_jacobsthalFunction 2
  norm_num [Nat.nth_prime_two_eq_five] at *
  omega

/--
Let $h(k)$ be Jacobsthal's function, defined to as the minimal $m$ such that, if $n$ has at most $k$ prime factors, then in any set of $m$ consecutive integers there exists an integer coprime to $n$. Determine the order of magnitude of $h(k)$. In particular, is it true that $$h(k) \ll k^2?$$
-/
theorem erdos_970 : 
    ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (jacobsthalFunction k : ℝ) ≤ C * k ^ 2 := by
  sorry

end Erdos970

theorem Erdos970.erdos_970.disproof : ¬ (type_of% @Erdos970.erdos_970) := sorry
