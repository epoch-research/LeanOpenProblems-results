import Submission.CarmichaelCriteria

/-!
# Finite counts in arithmetic progressions

The coprime-divisibility count has an additive `1`. For Carmichael numbers
with a prescribed prime divisor, the progression index is positive, so the
corresponding bound has no additive constant.
-/

namespace Erdos1057.Auxiliary

/-- Positive solutions of the two divisibility conditions have the same
residue modulo `d * q`. Positivity excludes truncated subtraction at `0`. -/
lemma coprime_progression_modEq {d q a b : ℕ} (hcop : Nat.Coprime d q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hda : d ∣ a) (hdb : d ∣ b)
    (hqa : q ∣ a - 1) (hqb : q ∣ b - 1) : Nat.ModEq (d * q) a b := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
  refine ⟨hda.modEq_zero_nat.trans hdb.modEq_zero_nat.symm, ?_⟩
  have h : Nat.ModEq q (a - 1) (b - 1) :=
    hqa.modEq_zero_nat.trans hqb.modEq_zero_nat.symm
  simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using h.add_right 1

/-- The natural-number count, obtained by injecting into the quotient blocks
`0, …, N / (d * q)`. This version does not need positivity of `d` or `q`. -/
theorem ncard_coprime_progression_le_nat (N d q : ℕ) (hcop : Nat.Coprime d q) :
    Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ d ∣ n ∧ q ∣ n - 1} ≤
      N / (d * q) + 1 := by
  calc
    _ ≤ (Set.Icc 0 (N / (d * q))).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun n : ℕ ↦ n / (d * q))
        ?_ ?_ (Set.finite_Icc _ _)
      · intro n hn
        exact ⟨Nat.zero_le _, Nat.div_le_div_right hn.2.1⟩
      · intro a ha b hb hab
        exact Nat.ext_div_modEq hab
          (coprime_progression_modEq hcop ha.1 hb.1 ha.2.2.1 hb.2.2.1
            ha.2.2.2 hb.2.2.2)
    _ = N / (d * q) + 1 := by simp

/-- At most `1 + N / (d * q)` positive integers up to `N` satisfy
`d ∣ n` and `q ∣ n - 1`, for coprime positive `d` and `q`. -/
theorem ncard_coprime_progression_le (N d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hcop : Nat.Coprime d q) :
    (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ d ∣ n ∧ q ∣ n - 1} : ℝ) ≤
      1 + (N : ℝ) / ((d : ℝ) * q) := by
  have hfloor : ((N / (d * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((d : ℝ) * q) := by
    apply (le_div_iff₀ (mul_pos (by exact_mod_cast hd) (by exact_mod_cast hq))).2
    exact_mod_cast Nat.div_mul_le_self N (d * q)
  calc
    _ ≤ ((N / (d * q) : ℕ) : ℝ) + 1 := by
      exact_mod_cast ncard_coprime_progression_le_nat N d q hcop
    _ ≤ 1 + (N : ℝ) / ((d : ℝ) * q) := by linarith

/-- If `p` is a prime divisor of a Carmichael number, its cofactor is greater
than `1` and is congruent to `1` modulo `p - 1`. -/
lemma carmichael_cofactor {n p : ℕ} (hn : IsCarmichael n) (hp : p.Prime)
    (hpn : p ∣ n) : 1 < n / p ∧ p - 1 ∣ n / p - 1 := by
  have hk := isCarmichael_iff_korselt.mp hn
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
  have hm : 1 < n / p := by
    have hm0 : n / p ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmul
      omega
    have hm1 : n / p ≠ 1 := by
      intro h
      rw [h, mul_one] at hmul
      exact hk.2.1 (hmul ▸ hp)
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
  refine ⟨hm, ?_⟩
  have hnmod : Nat.ModEq (p - 1) 1 n :=
    (Nat.modEq_iff_dvd' hk.1.le).mpr (hk.2.2.2 p hp hpn)
  have hcofactor : Nat.ModEq (p - 1) n (n / p) := by
    simpa only [hmul, one_mul] using
      (Nat.modEq_sub hp.one_lt.le).mul_right (n / p)
  exact (hnmod.trans hcofactor).dvd'

/-- The explicit positive progression index of a Carmichael number divisible
by `p`. In particular the term with index `0`, namely `p`, is excluded. -/
lemma carmichael_prime_progression {n p : ℕ} (hn : IsCarmichael n) (hp : p.Prime)
    (hpn : p ∣ n) :
    1 ≤ (n / p - 1) / (p - 1) ∧
      n = p + ((n / p - 1) / (p - 1)) * (p * (p - 1)) := by
  obtain ⟨hm, hd⟩ := carmichael_cofactor hn hp hpn
  have hj : (n / p - 1) / (p - 1) * (p - 1) = n / p - 1 :=
    Nat.div_mul_cancel hd
  refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hm) hd)
    (Nat.sub_pos_of_lt hp.one_lt), ?_⟩
  calc
    n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
    _ = p * (1 + ((n / p - 1) / (p - 1)) * (p - 1)) := by
      congr 1
      omega
    _ = p + ((n / p - 1) / (p - 1)) * (p * (p - 1)) := by ring

/-- The natural-number Carmichael count, with no additive constant. The map
`n ↦ (n / p - 1) / (p - 1)` injects into `Icc 1 (N / (p * (p - 1)))`. -/
theorem ncard_carmichael_prime_dvd_le_nat (N p : ℕ) (hp : p.Prime) :
    Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ N ∧ p ∣ n} ≤
      N / (p * (p - 1)) := by
  have hQ : 0 < p * (p - 1) := Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)
  calc
    _ ≤ (Set.Icc 1 (N / (p * (p - 1)))).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun n : ℕ ↦ (n / p - 1) / (p - 1))
        ?_ ?_ (Set.finite_Icc _ _)
      · intro n hn
        have hi := carmichael_prime_progression hn.1 hp hn.2.2
        refine ⟨hi.1, (Nat.le_div_iff_mul_le hQ).mpr ?_⟩
        exact (by omega : ((n / p - 1) / (p - 1)) * (p * (p - 1)) ≤ n).trans hn.2.1
      · intro a ha b hb hab
        have ha' := (carmichael_prime_progression ha.1 hp ha.2.2).2
        have hb' := (carmichael_prime_progression hb.1 hp hb.2.2).2
        change (a / p - 1) / (p - 1) = (b / p - 1) / (p - 1) at hab
        calc
          a = p + ((a / p - 1) / (p - 1)) * (p * (p - 1)) := ha'
          _ = p + ((b / p - 1) / (p - 1)) * (p * (p - 1)) := by rw [hab]
          _ = b := hb'.symm
    _ = N / (p * (p - 1)) := by simp

/-- At most `N / (p * (p - 1))` Carmichael numbers up to `N` have prime divisor
`p`. The subtraction in the denominator is natural-number subtraction. -/
theorem ncard_carmichael_prime_dvd_le (N p : ℕ) (hp : p.Prime) :
    (Set.ncard {n : ℕ | IsCarmichael n ∧ n ≤ N ∧ p ∣ n} : ℝ) ≤
      (N : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
  calc
    _ ≤ ((N / (p * (p - 1)) : ℕ) : ℝ) := by
      exact_mod_cast ncard_carmichael_prime_dvd_le_nat N p hp
    _ ≤ (N : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
      simpa only [Nat.cast_mul] using
        (Nat.cast_div_le (m := N) (n := p * (p - 1)) :
          ((N / (p * (p - 1)) : ℕ) : ℝ) ≤ (N : ℝ) / (p * (p - 1) : ℕ))

end Erdos1057.Auxiliary
