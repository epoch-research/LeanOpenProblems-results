import Mathlib

/-!
A necessary congruence for collisions of `X^5 + B X`. This is partial:
it does not exclude all collisions or settle Erdős 324.
-/

namespace QuinticCongruence

/-- Every fifth power has the same residue modulo 30 as its base. -/
lemma pow_five_mod_thirty (n : ℕ) : n^5 % 30 = n % 30 := by
  rw [Nat.pow_mod]
  generalize h : n % 30 = r
  have hr : r < 30 := by rw [←h]; exact Nat.mod_lt n (by norm_num)
  interval_cases r <;> norm_num

lemma eval_mod_thirty (B n : ℕ) :
    (n^5 + B*n) % 30 = ((B+1)*n) % 30 := by
  rw [Nat.add_mod, pow_five_mod_thirty]
  rw [← Nat.add_mod]
  congr 1; ring

/-- A collision forces `30` to divide the linear coefficient plus one
    times the difference of the sums of the indices. -/
lemma congruence_collision (B a b c d : ℕ)
    (hdef : a+b ≤ c+d)
    (hcoll : (a^5+B*a)+(b^5+B*b)=(c^5+B*c)+(d^5+B*d)) :
    30 ∣ (B+1)*((c+d)-(a+b)) := by
  have hleft : ((a^5+B*a)+(b^5+B*b)) % 30 =
      ((B+1)*(a+b)) % 30 := by
    rw [Nat.add_mod, eval_mod_thirty, eval_mod_thirty]
    simp only [← Nat.add_mod, Nat.mul_add]
  have hright : ((c^5+B*c)+(d^5+B*d)) % 30 =
      ((B+1)*(c+d)) % 30 := by
    rw [Nat.add_mod, eval_mod_thirty, eval_mod_thirty]
    simp only [← Nat.add_mod, Nat.mul_add]
  have hm : (B+1)*(a+b) ≡ (B+1)*(c+d) [MOD 30] := by
    change ((B+1)*(a+b)) % 30 = ((B+1)*(c+d)) % 30
    rw [← hleft, hcoll, hright]
  have hle : (B+1)*(a+b) ≤ (B+1)*(c+d) := Nat.mul_le_mul_left _ hdef
  have hdvd : 30 ∣ (B+1)*(c+d) - (B+1)*(a+b) :=
    (Nat.modEq_iff_dvd' hle).mp hm
  simpa only [← Nat.mul_sub_left_distrib] using hdvd

/-- In the candidate `X^5 + X`, a collision with nonnegative defect has
    defect divisible by 15. -/
lemma quintic_plus_one_defect_fifteen (a b c d : ℕ)
    (hdef : a+b ≤ c+d)
    (hcoll : (a^5+a)+(b^5+b)=(c^5+c)+(d^5+d)) :
    15 ∣ (c+d)-(a+b) := by
  have hh := congruence_collision 1 a b c d hdef (by simpa using hcoll)
  norm_num at hh
  obtain ⟨k,hk⟩ := hh
  refine ⟨k, ?_⟩
  omega


/-- A collision with positive index-sum defect for `X^5+X` has defect
    at least 15, independently of the size of its indices. -/
theorem quintic_plus_one_defect_at_least_fifteen (a b c d : ℕ)
    (hdef : a+b < c+d)
    (hcoll : (a^5+a)+(b^5+b)=(c^5+c)+(d^5+d)) :
    15 ≤ (c+d)-(a+b) := by
  have hdvd := quintic_plus_one_defect_fifteen a b c d (by omega) hcoll
  exact Nat.le_of_dvd (by omega) hdvd


/-- If `B+1` is coprime to 30, every nonnegative collision defect for
    `X^5+B X` is divisible by 30. -/
theorem coprime_coefficient_defect_thirty (B a b c d : ℕ)
    (hcop : (B+1).Coprime 30) (hdef : a+b ≤ c+d)
    (hcoll : (a^5+B*a)+(b^5+B*b)=(c^5+B*c)+(d^5+B*d)) :
    30 ∣ (c+d)-(a+b) := by
  exact hcop.symm.dvd_of_dvd_mul_left (congruence_collision B a b c d hdef hcoll)

/-- In the coprime-coefficient case, a positive defect is at least 30. -/
theorem coprime_coefficient_defect_at_least_thirty (B a b c d : ℕ)
    (hcop : (B+1).Coprime 30) (hdef : a+b < c+d)
    (hcoll : (a^5+B*a)+(b^5+B*b)=(c^5+B*c)+(d^5+B*d)) :
    30 ≤ (c+d)-(a+b) := by
  have hdvd := coprime_coefficient_defect_thirty B a b c d hcop (by omega) hcoll
  exact Nat.le_of_dvd (by omega) hdvd

end QuinticCongruence
