import Submission.ECore

/-! Elementary facts on normalized pair sums, heights, and their prime supports. -/

namespace E126

theorem supp_prime {A : Finset ℕ} {p : ℕ} (hp : p ∈ supp A) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem sumprod_ne_zero (A : Finset ℕ) : (∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨a,b⟩ h
  have hab := (Finset.mem_offDiag.mp h).2.2
  dsimp at hab ⊢
  omega

theorem plus_support {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    (plus a b).primeFactors ⊆ supp A := by
  apply Nat.primeFactors_mono _ (sumprod_ne_zero A)
  apply dvd_trans (Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)))
  exact Finset.dvd_prod_of_mem (s := A.offDiag) (a := (a,b)) (fun z : ℕ × ℕ => z.1 + z.2) (Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩)

theorem plus_eq_div_add (a b : ℕ) : plus a b = a / a.gcd b + b / a.gcd b :=
  Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)

theorem ht_le_plus {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b) : ht a b ≤ plus a b := by
  rw [plus_eq_div_add, ht]
  exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem plus_le {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b) : plus a b ≤ 2 * ht a b := by
  rw [plus_eq_div_add, ht]
  omega

theorem ht_pos {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) : 0 < ht a b := by
  have h := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.gcd_pos_of_pos_left b ha)
  exact lt_of_lt_of_le h (le_max_left ..)

theorem plus_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < plus a b :=
  lt_of_lt_of_le (ht_pos ha hb) (ht_le_plus ha hb)

private theorem nat_gcd_dvd_dist (a b : ℕ) : a.gcd b ∣ a.dist b := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

theorem minus_pos {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) (hab : a ≠ b) : 0 < minus a b :=
  Nat.div_pos (Nat.le_of_dvd (Nat.dist_pos_of_ne hab) (nat_gcd_dvd_dist a b)) (Nat.gcd_pos_of_pos_left b ha)

theorem minus_le_ht {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b) : minus a b ≤ ht a b := by
  rcases le_total a b with h | h
  · exact (Nat.div_le_div_right (show a.dist b ≤ b by rw [Nat.dist_eq_sub_of_le h]; omega)).trans (le_max_right ..)
  · exact (Nat.div_le_div_right (show a.dist b ≤ a by rw [Nat.dist_eq_sub_of_le_right h]; omega)).trans (le_max_left ..)

theorem minus_lt_plus {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : minus a b < plus a b := by
  calc minus a b ≤ ht a b := minus_le_ht ha hb
       _ < plus a b := by
         rw [ht, plus_eq_div_add]
         have hx := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.gcd_pos_of_pos_left b ha)
         have hy := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) (Nat.gcd_pos_of_pos_left b ha)
         omega

end E126
