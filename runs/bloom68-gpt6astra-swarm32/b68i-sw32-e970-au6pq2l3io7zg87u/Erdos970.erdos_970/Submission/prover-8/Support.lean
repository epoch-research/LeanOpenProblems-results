import FormalConjecturesUtil

/-! Elementary, finite coprimality bounds for intervals. -/

namespace JacobsthalSupport

lemma exists_coprime_of_pairwise {k n : ℕ} (hn : n ≠ 0)
    (hc : n.primeFactors.card ≤ k) (f : Fin (k + 1) → ℕ)
    (hf : Pairwise fun i j => (f i).Coprime (f j)) :
    ∃ i, (f i).Coprime n := by
  classical
  by_contra h
  have hw (i : Fin (k + 1)) : ∃ p : n.primeFactors, (p : ℕ) ∣ f i := by
    have hi : ¬(f i).Coprime n := fun hi => h ⟨i, hi⟩
    obtain ⟨p, hp, hpf, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hi
    exact ⟨⟨p, hp.mem_primeFactors hpn hn⟩, hpf⟩
  choose p hp using hw
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hcop := hf hne
    have hdiv : (p i : ℕ) ∣ (f i).gcd (f j) :=
      Nat.dvd_gcd (hp i) (by simpa [hij] using hp j)
    have hone : (p i : ℕ) = 1 := Nat.dvd_one.mp (by simpa [hcop.gcd_eq_one] using hdiv)
    exact (Nat.prime_of_mem_primeFactors (p i).property).ne_one hone
  have hle := Fintype.card_le_of_injective p hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

lemma factorial_progression_pairwise (k : ℕ) (b : ℤ)
    (hb : (k.factorial : ℤ) ∣ b - 1) :
    Pairwise fun i j : Fin (k + 1) =>
      (b + (i : ℕ) * k.factorial).natAbs.Coprime
        (b + (j : ℕ) * k.factorial).natAbs := by
  intro i j hij
  wlog hijlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact (this hij.symm (by omega)).symm
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hd : (p : ℤ) ∣ ((j : ℕ) - (i : ℕ) : ℕ) * k.factorial := by
    have hsub := dvd_sub (Int.natCast_dvd.mpr hpj) (Int.natCast_dvd.mpr hpi)
    have heq : (((j : ℕ) - (i : ℕ) : ℕ) : ℤ) * k.factorial =
        (b + (j : ℕ) * k.factorial) - (b + (i : ℕ) * k.factorial) := by
      rw [Int.natCast_sub (Nat.le_of_lt hijlt)]
      ring
    rw [heq]
    exact hsub
  have hpf : p ∣ k.factorial := by
    have hd' : p ∣ ((j : ℕ) - (i : ℕ)) * k.factorial := by exact_mod_cast hd
    rcases hp.dvd_mul.mp hd' with hpd | hpf
    · exact hpd.trans (Nat.dvd_factorial (Nat.sub_pos_of_lt hijlt) (by omega))
    · exact hpf
  have hpf' : (p : ℤ) ∣ (k.factorial : ℤ) := by exact_mod_cast hpf
  have hpb : (p : ℤ) ∣ b := by
    have hmul : (p : ℤ) ∣ (i : ℕ) * (k.factorial : ℤ) := hpf'.mul_left _
    simpa using dvd_sub (Int.natCast_dvd.mpr hpi) hmul
  have hpone : (p : ℤ) ∣ 1 := by
    have hh := dvd_sub hpb (hpf'.trans hb)
    simpa using hh
  have : p ∣ 1 := by exact_mod_cast hpone
  exact hp.ne_one (Nat.dvd_one.mp this)

lemma factorial_interval_bound (k n : ℕ) (hn : 0 < n)
    (hc : n.primeFactors.card ≤ k) (a : ℤ) :
    ∃ i : ℕ, i < (k + 1) * k.factorial ∧ (a + i).natAbs.Coprime n := by
  let r : ℕ := ((1 - a) % (k.factorial : ℤ)).toNat
  have hfac : (0 : ℤ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hr0 := Int.emod_nonneg (1 - a) (ne_of_gt hfac)
  have hr : (r : ℤ) = (1 - a) % (k.factorial : ℤ) := Int.toNat_of_nonneg hr0
  have hrlt : r < k.factorial := by
    dsimp only [r]
    rw [Int.toNat_lt hr0]
    exact Int.emod_lt_of_pos _ hfac
  have hb : (k.factorial : ℤ) ∣ a + r - 1 := by
    refine ⟨-((1 - a) / (k.factorial : ℤ)), ?_⟩
    rw [hr, Int.emod_def]
    ring
  obtain ⟨j, hj⟩ := exists_coprime_of_pairwise hn.ne' hc
    (fun j : Fin (k + 1) => (a + r + (j : ℕ) * k.factorial).natAbs)
    (factorial_progression_pairwise k (a + r) hb)
  refine ⟨r + (j : ℕ) * k.factorial, ?_, ?_⟩
  · have hjle : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    nlinarith
  · simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using hj

end JacobsthalSupport
