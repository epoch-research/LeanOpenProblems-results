import Submission.Erdos406Progressions

/-!
# A finite classification for sparse ternary exponents

If the exponent m itself has ternary digit sum at most two, then
`4^m` has no ternary digit 2 exactly for `m = 0, 1, 4`. This is an
unconditional theorem covering infinitely many unbounded exponents; it is
not an unrestricted solution to Erdős 406.
-/

namespace Erdos406SparseExponents
open Erdos406Partial Erdos406PrefixCount Erdos406Progressions

lemma digits_sum_zero_implies_zero (n : ℕ) (h : (Nat.digits 3 n).sum = 0) : n = 0 := by
  by_contra hne
  have hdigits_ne : Nat.digits 3 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
  have hlast : 0 < (Nat.digits 3 n).getLast hdigits_ne :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 3 hne)
  have hsum_pos : 0 < (Nat.digits 3 n).sum :=
    List.sum_pos_iff_exists_pos_nat.mpr ⟨_, List.getLast_mem hdigits_ne, hlast⟩
  omega

/-- Digit sum at most one means zero or a power of 3. -/
theorem ternary_sum_le_one (n : ℕ) (hpop : (Nat.digits 3 n).sum ≤ 1) :
    n = 0 ∨ ∃ k : ℕ, n = 3^k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · have hdigits : Nat.digits 3 n = (n%3) :: Nat.digits 3 (n/3) :=
        Nat.digits_def' (by decide) hn
      have hsum : n%3 + (Nat.digits 3 (n/3)).sum ≤ 1 := by
        simpa [hdigits] using hpop
      have hmod : n%3 < 3 := Nat.mod_lt _ (by decide)
      have hdecomp : n = n%3 + 3*(n/3) := (Nat.mod_add_div n 3).symm
      interval_cases hrem : n%3
      · have hlt : n/3 < n := Nat.div_lt_self hn (by decide)
        have htail : (Nat.digits 3 (n/3)).sum ≤ 1 := by omega
        rcases ih (n/3) hlt htail with hz | ⟨k,hk⟩
        · omega
        · right
          refine ⟨k+1, ?_⟩
          rw [hdecomp, hk, pow_succ]
          ring
      · have hzsum : (Nat.digits 3 (n/3)).sum = 0 := by omega
        have hz := digits_sum_zero_implies_zero (n/3) hzsum
        right
        refine ⟨0, ?_⟩
        simp only [pow_zero]
        omega
      · omega

/-- Digit sum at most two means zero, one power of 3, or a sum of two powers. -/
theorem ternary_sum_le_two (n : ℕ) (hpop : (Nat.digits 3 n).sum ≤ 2) :
    n = 0 ∨ (∃ k : ℕ, n = 3^k) ∨ (∃ a b : ℕ, n = 3^a + 3^b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · have hdigits : Nat.digits 3 n = (n%3) :: Nat.digits 3 (n/3) :=
        Nat.digits_def' (by decide) hn
      have hsum : n%3 + (Nat.digits 3 (n/3)).sum ≤ 2 := by
        simpa [hdigits] using hpop
      have hmod : n%3 < 3 := Nat.mod_lt _ (by decide)
      have hdecomp : n = n%3 + 3*(n/3) := (Nat.mod_add_div n 3).symm
      interval_cases hrem : n%3
      · have hlt : n/3 < n := Nat.div_lt_self hn (by decide)
        have htail : (Nat.digits 3 (n/3)).sum ≤ 2 := by omega
        rcases ih (n/3) hlt htail with hz | ⟨k,hk⟩ | ⟨a,b,hab⟩
        · omega
        · right; left
          refine ⟨k+1, ?_⟩
          rw [hdecomp, hk, pow_succ]
          ring
        · right; right
          refine ⟨a+1,b+1, ?_⟩
          rw [hdecomp, hab, pow_succ, pow_succ]
          ring
      · have htail : (Nat.digits 3 (n/3)).sum ≤ 1 := by omega
        rcases ternary_sum_le_one (n/3) htail with hz | ⟨k,hk⟩
        · right; left
          refine ⟨0, ?_⟩
          simp only [pow_zero]
          omega
        · right; right
          refine ⟨0,k+1, ?_⟩
          rw [hk] at hdecomp
          rw [hdecomp, pow_zero, pow_succ]
          ring
      · have hzsum : (Nat.digits 3 (n/3)).sum = 0 := by omega
        have hz := digits_sum_zero_implies_zero (n/3) hzsum
        right; right
        refine ⟨0,0, ?_⟩
        simp only [pow_zero]
        omega

/-- Exponents with exactly one ternary digit 2 never work. -/
theorem no_twice_power_three (v : ℕ) : ¬ Cantor (4^(2*3^v)) := by
  intro hc
  have hlt : 1 < 3^(v+1) := by
    have hh := Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ v+1 by omega)
    norm_num at hh
    omega
  have hbad : (4^(2*3^v)/3^(v+1))%3 = 2 := by
    simpa [Nat.div_eq_of_lt hlt] using four_next_digit_lift v 0 2
  have hgood := cantor_digit (4^(2*3^v)) (v+1) hc
  omega

/-- With ordered exponents, the only successful sum of two powers of 3 is 4. -/
theorem ordered_two_power_exponent (a b : ℕ) (hab : a ≤ b)
    (h : Cantor (4^(3^a+3^b))) : a = 0 ∧ b = 1 := by
  by_cases heq : a = b
  · subst b
    have hs : 3^a + 3^a = 2*3^a := by omega
    rw [hs] at h
    exact False.elim (no_twice_power_three a h)
  have halt : a < b := by omega
  cases a with
  | zero =>
    have h' : Cantor (4^(1+3^b)) := by simpa using h
    exact ⟨rfl, (one_plus_three_power_class b).mp h'⟩
  | succ w =>
    let gap := b-(w+1)
    have hgap : 0 < gap := by dsimp [gap]; omega
    by_cases hgap1 : gap = 1
    · have hb : b = (w+1)+1 := by dsimp [gap] at hgap1; omega
      have he : 3^(w+1)+3^b = 4*3^(w+1) := by
        rw [hb, pow_add]
        norm_num
        ring
      rw [he] at h
      have hw := (four_times_three_power_class (w+1)).mp h
      omega
    · let k := gap-2
      have hb : b = (w+1)+(k+2) := by dsimp [k, gap] at *; omega
      have he : 3^(w+1)+3^b = 3^(w+1)*(1+9*3^k) := by
        rw [hb, pow_add, pow_add]
        norm_num
        ring
      rw [he] at h
      exact False.elim (no_power_three_one_mod_nine w (3^k) h)

/-- The only successful exponent of the form 3^a + 3^b is 4. -/
theorem two_power_exponent (a b : ℕ)
    (h : Cantor (4^(3^a+3^b))) : 3^a+3^b = 4 := by
  rcases le_total a b with hab | hba
  · obtain ⟨rfl,rfl⟩ := ordered_two_power_exponent a b hab h
    norm_num
  · have hs : Cantor (4^(3^b+3^a)) := by simpa [Nat.add_comm] using h
    obtain ⟨rfl,rfl⟩ := ordered_two_power_exponent b a hba hs
    norm_num

/-- Global finite bound for the unbounded class of exponents with ternary
    digit sum at most two. -/
theorem sparse_exponent_class (m : ℕ) :
    ((Nat.digits 3 m).sum ≤ 2 ∧ Cantor (4^m)) ↔ m=0 ∨ m=1 ∨ m=4 := by
  constructor
  · rintro ⟨hpop,h⟩
    rcases ternary_sum_le_two m hpop with hz | ⟨k,hk⟩ | ⟨a,b,hab⟩
    · exact Or.inl hz
    · subst m
      have hk := (three_power_class k).mp h
      subst k
      simp
    · subst m
      exact Or.inr (Or.inr (two_power_exponent a b h))
  · rintro (rfl | rfl | rfl) <;> constructor <;> decide

#print axioms ternary_sum_le_two
#print axioms no_twice_power_three
#print axioms two_power_exponent
#print axioms sparse_exponent_class

end Erdos406SparseExponents
