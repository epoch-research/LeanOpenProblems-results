import Submission.Base126

/-! Local signs and mixed residue classes at a prime power. -/
namespace Erdos126

private theorem dvd_dist_iff {q a b : ℕ} : q ∣ a.dist b ↔ a ≡ b [MOD q] := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact (Nat.modEq_iff_dvd' hab).symm
  · rw [Nat.dist_eq_sub_of_le_right hba]
    exact (Nat.modEq_iff_dvd' hba).symm.trans Nat.ModEq.comm

private theorem orbit_eq_iff {q a b : ℕ} (hq : 0 < q) :
    orbit q a = orbit q b ↔ q ∣ a.dist b ∨ q ∣ a + b := by
  rw [dvd_dist_iff, Nat.dvd_iff_mod_eq_zero]
  have ha := Nat.mod_lt a hq
  have hb := Nat.mod_lt b hq
  have hadd := Nat.add_mod_add_ite a b q
  unfold orbit Nat.ModEq
  split_ifs at hadd <;> omega

/-- Given an opposite pair, being self-opposite is exactly being congruent. -/
private theorem dvd_twice_iff_of_sum {q a b : ℕ} (hs : q ∣ a + b) :
    q ∣ 2 * a ↔ q ∣ a.dist b := by
  rw [dvd_dist_iff, two_mul, ← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact Nat.ModEq.add_left_cancel' a (h.trans hs.modEq_zero_nat.symm)
  · intro h
    exact (h.add_left a).trans hs.modEq_zero_nat

private theorem together_of_opp {A : Finset ℕ} {q a b : ℕ} (hq : 0 < q)
    (ha : a ∈ A) (hb : b ∈ A) (hs : q ∣ a + b) (hd : ¬q ∣ a.dist b) :
    together A q a b := by
  have hs' : q ∣ b + a := by rwa [add_comm]
  have hd' : ¬q ∣ b.dist a := by rwa [Nat.dist_comm]
  exact ⟨⟨mt (dvd_twice_iff_of_sum hs).1 hd, b, hb, hs⟩,
         ⟨mt (dvd_twice_iff_of_sum hs').1 hd', a, ha, hs'⟩,
         (orbit_eq_iff hq).2 (.inr hs)⟩

/-- At every sublevel of a common orbit, the two doubles vanish together.
In particular, their first nonvanishing levels coincide if they separate from zero. -/
private theorem common_branch {p k a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hn : ¬p ^ k ∣ 2 * a) (hor : p ^ k ∣ a.dist b ∨ p ^ k ∣ a + b) :
    (2 * a).factorization p = (2 * b).factorization p ∧ (2 * a).factorization p < k := by
  have ha0 : 2 * a ≠ 0 := by omega
  have hb0 : 2 * b ≠ 0 := by omega
  have transfer {j : ℕ} (hj : j ≤ k) :
      j ≤ (2 * a).factorization p ↔ j ≤ (2 * b).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization ha0, ← hp.pow_dvd_iff_le_factorization hb0]
    have hsub := Nat.pow_dvd_pow p hj
    rcases hor with hd | hs
    · exact ((dvd_dist_iff.mp hd).mul_left 2).dvd_iff hsub
    · have hsum : p ^ j ∣ 2 * a + 2 * b := by
        rw [← mul_add]
        exact dvd_mul_of_dvd_right (hsub.trans hs) 2
      exact ⟨fun h => (Nat.dvd_add_right h).mp hsum, fun h => (Nat.dvd_add_left h).mp hsum⟩
  have hlt : (2 * a).factorization p < k :=
    lt_of_not_ge fun h => hn ((hp.pow_dvd_iff_le_factorization ha0).2 h)
  have hlo := (transfer hlt.le).1 le_rfl
  have hhi := mt (transfer hlt).2 (Nat.not_succ_le_self _)
  exact ⟨le_antisymm hlo (Nat.le_of_not_lt hhi), hlt⟩

/-- Distinct opposite residues lie in opposite halves of the modulus. -/
private theorem halves_of_opp {q a b : ℕ} (hs : q ∣ a + b) (hn : ¬q ∣ 2 * a) :
    2 * (b % q) < q ↔ ¬2 * (a % q) < q := by
  have hna : ¬q ∣ a := fun h => hn (dvd_mul_of_dvd_right h 2)
  have hr : a % q + b % q = q := by
    have h := Nat.add_mod_add_of_le_add_mod (Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hs hna)
    simpa only [Nat.mod_eq_zero_of_dvd hs, zero_add] using h.symm
  have hhalf : 2 * (a % q) ≠ q := by
    intro he
    apply hn
    rw [Nat.dvd_iff_mod_eq_zero, two_mul, Nat.add_mod, ← two_mul, he, Nat.mod_self]
  omega

private theorem sign_product {p k a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hn : ¬p ^ k ∣ 2 * a) (hor : p ^ k ∣ a.dist b ∨ p ^ k ∣ a + b) :
    sgn p a * sgn p b = if p ^ k ∣ a.dist b then 1 else -1 := by
  obtain ⟨hval, hlt⟩ := common_branch hp ha hb hn hor
  let m := p ^ ((2 * a).factorization p + 1)
  have hm : m ∣ p ^ k := Nat.pow_dvd_pow p hlt
  unfold sgn
  rw [← hval]
  change (if 2 * (a % m) < m then (1 : ℝ) else -1) * (if 2 * (b % m) < m then 1 else -1) = _
  rcases hor with hd | hs
  · have he : a % m = b % m := (dvd_dist_iff.mp hd).of_dvd hm
    rw [if_pos hd, he]
    split_ifs <;> norm_num
  · have hd := mt (dvd_twice_iff_of_sum hs).2 hn
    have hn' : ¬m ∣ 2 * a := fun h => Nat.not_succ_le_self _
      ((hp.pow_dvd_iff_le_factorization (by omega : 2 * a ≠ 0)).1 h)
    rw [if_neg hd]
    simp only [halves_of_opp (hm.trans hs) hn', ite_not]
    split_ifs <;> norm_num

theorem residueRules : ResidueRules := by
  constructor
  · intro A p k a b hp _hk ha hb hpa hpb _hne
    have hq : 0 < p ^ k := pow_pos hp.pos k
    by_cases ht : together A (p ^ k) a b
    · have hor := (orbit_eq_iff hq).1 ht.2.2
      rw [shared, if_pos ht, mul_one, sign_product hp hpa hpb ht.1.1 hor]
      by_cases hs : p ^ k ∣ a + b
      · have hd := mt (dvd_twice_iff_of_sum hs).2 ht.1.1
        simp [hs, hd]
      · simp [hs, hor.resolve_right hs]
    · rw [shared, if_neg ht, mul_zero]
      by_cases hs : p ^ k ∣ a + b
      · have hd : p ^ k ∣ a.dist b := by
          by_contra h
          exact ht (together_of_opp hq ha hb hs h)
        simp [hd, hs]
      · simp only [if_neg hs, sub_zero]
        split <;> norm_num
  · intro A p k a b hp _hk ha hb _hpa _hpb _hne hs hd
    simp [shared, together_of_opp (pow_pos hp.pos k) ha hb hs hd]

end Erdos126
