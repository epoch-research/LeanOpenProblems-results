import Submission.Counting

/-!
# Exact quartic scaling descents

The primes two and five do not amplify the count by introducing a common scale:
`r₄(16n) = r₄(n)` and `r₄(625n) = r₄(n)`.
-/

namespace Erdos322

private lemma fourth_mod_sixteen (a : ℕ) :
    a ^ 4 % 16 = 0 ∨ a ^ 4 % 16 = 1 := by
  have ha := Nat.mod_lt a (by decide : 0 < 16)
  interval_cases h : a % 16 <;> norm_num [Nat.pow_mod, h]

private lemma even_of_fourth_mod_sixteen {a : ℕ} (h : a ^ 4 % 16 = 0) :
    2 ∣ a := by
  apply Nat.dvd_of_mod_eq_zero
  have ha := Nat.mod_lt a (by decide : 0 < 16)
  rw [Nat.pow_mod] at h
  interval_cases hr : a % 16 <;> norm_num [hr] at h <;> omega

lemma all_even_of_sixteen_dvd_fourth_sum (a b c d : ℕ)
    (h : 16 ∣ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d := by
  have ha := fourth_mod_sixteen a
  have hb := fourth_mod_sixteen b
  have hc := fourth_mod_sixteen c
  have hd := fourth_mod_sixteen d
  have hs := Nat.mod_eq_zero_of_dvd h
  exact ⟨even_of_fourth_mod_sixteen (by omega),
    even_of_fourth_mod_sixteen (by omega),
    even_of_fourth_mod_sixteen (by omega),
    even_of_fourth_mod_sixteen (by omega)⟩

private lemma fourth_mod_five (a : ℕ) :
    a ^ 4 % 5 = 0 ∨ a ^ 4 % 5 = 1 := by
  have ha := Nat.mod_lt a (by decide : 0 < 5)
  interval_cases h : a % 5 <;> norm_num [Nat.pow_mod, h]

lemma all_five_dvd_of_five_dvd_fourth_sum (a b c d : ℕ)
    (h : 5 ∣ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) :
    5 ∣ a ∧ 5 ∣ b ∧ 5 ∣ c ∧ 5 ∣ d := by
  have ha := fourth_mod_five a
  have hb := fourth_mod_five b
  have hc := fourth_mod_five c
  have hd := fourth_mod_five d
  have hs := Nat.mod_eq_zero_of_dvd h
  have div_of_mod (x : ℕ) (hx : x ^ 4 % 5 = 0) : 5 ∣ x :=
    Nat.prime_five.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hx)
  exact ⟨div_of_mod a (by omega), div_of_mod b (by omega),
    div_of_mod c (by omega), div_of_mod d (by omega)⟩

lemma representationCount_four_mul_sixteen (n : ℕ) :
    representationCount 4 (16 * n) = representationCount 4 n := by
  have h := representationCount_scale_eq (k := 4) (n := n)
    (t := 2) (by decide : 0 < 2) (by
      intro a i
      have hs : 16 ∣ ∑ j, a.val j ^ 4 := by
        rw [a.property.2]
        norm_num
      rw [Fin.sum_univ_four] at hs
      obtain ⟨h0, h1, h2, h3⟩ := all_even_of_sixteen_dvd_fourth_sum _ _ _ _ hs
      fin_cases i <;> assumption)
  norm_num at h ⊢
  exact h

lemma representationCount_four_mul_625 (n : ℕ) :
    representationCount 4 (625 * n) = representationCount 4 n := by
  have h := representationCount_scale_eq (k := 4) (n := n)
    (t := 5) (by decide : 0 < 5) (by
      intro a i
      have hs : 5 ∣ ∑ j, a.val j ^ 4 := by
        rw [a.property.2]
        exact dvd_mul_of_dvd_left (by norm_num : 5 ∣ 5 ^ 4) n
      rw [Fin.sum_univ_four] at hs
      obtain ⟨h0, h1, h2, h3⟩ := all_five_dvd_of_five_dvd_fourth_sum _ _ _ _ hs
      fin_cases i <;> assumption)
  norm_num at h ⊢
  exact h

end Erdos322
