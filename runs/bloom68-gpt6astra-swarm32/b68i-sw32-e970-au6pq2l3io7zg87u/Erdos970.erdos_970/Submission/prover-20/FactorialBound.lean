import FormalConjecturesUtil

/-! An elementary finite uniform bound for Jacobsthal's function. -/

namespace Erdos970

private theorem prime_cannot_divide_two_factorial_progression
    (k p i j : ℕ) (z : ℤ) (hp : p.Prime)
    (hz : (k.factorial : ℤ) ∣ z - 1)
    (hij : i < j) (hjk : j ≤ k)
    (hpi : (p : ℤ) ∣ z + i * (k.factorial : ℤ))
    (hpj : (p : ℤ) ∣ z + j * (k.factorial : ℤ)) : False := by
  have hpq : ¬ (p : ℤ) ∣ (k.factorial : ℤ) := by
    intro h
    have h₁ : (p : ℤ) ∣ (z - 1) + i * (k.factorial : ℤ) :=
      dvd_add (h.trans hz) (dvd_mul_of_dvd_right h (i : ℤ))
    have h₂ : (p : ℤ) ∣ 1 := by
      have hs := dvd_sub hpi h₁
      have he : (z + i * (k.factorial : ℤ)) - ((z - 1) + i * (k.factorial : ℤ)) = 1 := by ring
      rw [he] at hs
      exact hs
    exact hp.not_dvd_one (by exact_mod_cast h₂)
  have hd : (p : ℤ) ∣ ((j - i : ℕ) : ℤ) * (k.factorial : ℤ) := by
    have hs := dvd_sub hpj hpi
    have he : (z + j * (k.factorial : ℤ)) - (z + i * (k.factorial : ℤ)) =
        ((j - i : ℕ) : ℤ) * (k.factorial : ℤ) := by
      rw [Nat.cast_sub hij.le]
      ring
    rw [he] at hs
    exact hs
  have hpji : p ∣ j - i := by
    have h := ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).resolve_right hpq
    exact_mod_cast h
  have hf : j - i ∣ k.factorial :=
    Nat.dvd_factorial (Nat.sub_pos_of_lt hij) ((Nat.sub_le j i).trans hjk)
  exact hpq (by exact_mod_cast hpji.trans hf)

/-- Every interval of `(k+1)!` integers contains one coprime to a positive integer with
at most `k` distinct prime factors. -/
theorem exists_coprime_factorial_interval (k n : ℕ)
    (hn : 0 < n) (hk : n.primeFactors.card ≤ k) (a : ℤ) :
    ∃ i : ℕ, i < (k + 1).factorial ∧ (a + i).natAbs.Coprime n := by
  classical
  let q : ℕ := k.factorial
  have hq : 0 < q := Nat.factorial_pos k
  let b : ℕ := ((1 - a) % (q : ℤ)).toNat
  have hbcast : (b : ℤ) = (1 - a) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hb : b < q := by
    have h := Int.emod_lt_of_pos (1 - a) (show 0 < (q : ℤ) by positivity)
    rw [← hbcast] at h
    exact_mod_cast h
  have hz : (k.factorial : ℤ) ∣ a + b - 1 := by
    refine ⟨-((1 - a) / (q : ℤ)), ?_⟩
    change a + (b : ℤ) - 1 = (q : ℤ) * -((1 - a) / (q : ℤ))
    rw [hbcast]
    have h := Int.emod_add_mul_ediv (1 - a) (q : ℤ)
    nlinarith
  have hindex (j : Fin (k + 1)) : b + j.val * q < (k + 1).factorial := by
    rw [Nat.factorial_succ]
    change b + j.val * q < (k + 1) * q
    have hj : j.val ≤ k := by omega
    nlinarith
  by_contra h
  push Not at h
  have hex (j : Fin (k + 1)) :
      ∃ p : ℕ, p ∈ n.primeFactors ∧ (p : ℤ) ∣ a + (b + j.val * q : ℕ) := by
    obtain ⟨p, hp, hpc, hpn⟩ :=
      Nat.Prime.not_coprime_iff_dvd.mp (h (b + j.val * q) (hindex j))
    exact ⟨p, hp.mem_primeFactors hpn hn.ne', Int.natCast_dvd.mpr hpc⟩
  choose f hf hfd using hex
  have hfinj : Function.Injective f := by
    intro i j heq
    apply Fin.ext
    by_contra hne
    have hpi : (f i).Prime := Nat.prime_of_mem_primeFactors (hf i)
    have hdi : (f i : ℤ) ∣ (a + b) + i.val * (k.factorial : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using hfd i
    have hdj : (f i : ℤ) ∣ (a + b) + j.val * (k.factorial : ℤ) := by
      rw [heq]
      simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using hfd j
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact prime_cannot_divide_two_factorial_progression k (f i) i.val j.val
        (a + b) hpi hz hij (by omega) hdi hdj
    · exact prime_cannot_divide_two_factorial_progression k (f i) j.val i.val
        (a + b) hpi hz hji (by omega) hdj hdi
  have hc : k + 1 ≤ n.primeFactors.card := by
    have hcard := Finset.card_le_card_of_injOn f
      (s := (Finset.univ : Finset (Fin (k + 1)))) (t := n.primeFactors)
      (fun j _ => hf j) (fun _ _ _ _ heq => hfinj heq)
    simpa using hcard
  omega

end Erdos970
