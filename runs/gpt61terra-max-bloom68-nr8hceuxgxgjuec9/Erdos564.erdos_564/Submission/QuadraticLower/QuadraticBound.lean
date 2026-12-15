import Submission.QuadraticLower.Counting

/-!
# An explicit quadratic-exponential lower bound

The finite first-moment criterion from `Counting` gives, for every `n ≥ 10`,
`2 ^ (n*n/100) < hypergraphRamsey 3 n`.  This well-known single-exponential
lower bound is much weaker than the double-exponential Erdős 564 conjecture.
-/

namespace QuadraticLower

/-- A deliberately coarse lower bound on the number of triples. -/
theorem cube_le_48_choose_three (n : ℕ) (hn : 4 ≤ n) :
    n ^ 3 ≤ 48 * Nat.choose n 3 := by
  have hbase : n ≤ 2 * (n - 2) := by omega
  have hpow : n ^ 3 ≤ (2 * (n - 2)) ^ 3 := Nat.pow_le_pow_left hbase 3
  have hchoose := Nat.pow_sub_le_descFactorial n 3
  have hsub : n + 1 - 3 = n - 2 := by omega
  rw [hsub, Nat.descFactorial_eq_factorial_mul_choose] at hchoose
  norm_num at hchoose
  calc
    n ^ 3 ≤ (2 * (n - 2)) ^ 3 := hpow
    _ = 8 * (n - 2) ^ 3 := by ring
    _ ≤ 8 * (6 * Nat.choose n 3) := Nat.mul_le_mul_left 8 hchoose
    _ = 48 * Nat.choose n 3 := by ring

/-- The exponent paid by the union bound is strictly below the number of
triples in an `n`-set. -/
theorem quadratic_exponent_lt_choose_three (n : ℕ) (hn : 10 ≤ n) :
    1 + ((n * n) / 100) * n < Nat.choose n 3 := by
  let k := (n * n) / 100
  have hk : k * 100 ≤ n * n := Nat.div_mul_le_self (n * n) 100
  have hk3 : 100 * (k * n) ≤ n ^ 3 := by
    calc
      100 * (k * n) = (k * 100) * n := by ring
      _ ≤ (n * n) * n := Nat.mul_le_mul_right n hk
      _ = n ^ 3 := by ring
  have hkpos : 0 < k := by
    dsimp [k]
    apply Nat.div_pos
    · nlinarith
    · norm_num
  have hkn : 1 ≤ k * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h48lt : 48 * (1 + k * n) < 100 * (k * n) := by omega
  have hcube : n ^ 3 ≤ 48 * Nat.choose n 3 := cube_le_48_choose_three n (by omega)
  have hfinal : 48 * (1 + k * n) < 48 * Nat.choose n 3 :=
    (h48lt.trans_le hk3).trans_le hcube
  dsimp [k] at hfinal
  omega

/-- The explicit parameters satisfy the standard first-moment inequality. -/
theorem quadratic_first_moment (n : ℕ) (hn : 10 ≤ n) :
    2 * Nat.choose (2 ^ ((n * n) / 100)) n < 2 ^ Nat.choose n 3 := by
  calc
    2 * Nat.choose (2 ^ ((n * n) / 100)) n
        ≤ 2 * (2 ^ ((n * n) / 100)) ^ n :=
          Nat.mul_le_mul_left 2 (Nat.choose_le_pow _ _)
    _ = 2 ^ (1 + ((n * n) / 100) * n) := by
      rw [← pow_mul, pow_add]
      simp
    _ < 2 ^ Nat.choose n 3 :=
      Nat.pow_lt_pow_right (by norm_num) (quadratic_exponent_lt_choose_three n hn)

/-- At the explicit quadratic-exponential size there is a two-coloring with
no monochromatic `n`-set.  The coloring is defined on all finsets, matching
the domain used in the exact Ramsey definition. -/
theorem exists_quadratic_coloring (n : ℕ) (hn : 10 ≤ n) :
    ∃ c : Finset (Fin (2 ^ ((n * n) / 100))) → Bool,
      ¬ ∃ S : Finset (Fin (2 ^ ((n * n) / 100))), S.card = n ∧
        ∃ color : Bool, ∀ e : Finset (Fin (2 ^ ((n * n) / 100))),
          e ⊆ S → e.card = 3 → c e = color :=
  exists_coloring_of_first_moment _ 3 n (quadratic_first_moment n hn)

/-- An explicit single-exponential lower bound for the exact `R₃(n)`, valid
already for every `n ≥ 10`. -/
theorem hypergraphRamsey_three_quadratic_lower (n : ℕ) (hn : 10 ≤ n) :
    (2 : ℕ) ^ ((n * n) / 100) < Combinatorics.hypergraphRamsey 3 n :=
  ramsey_three_gt_of_first_moment _ n (quadratic_first_moment n hn)

/-- The same lower bound stated in the usual eventual form. -/
theorem eventually_hypergraphRamsey_three_quadratic_lower :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℕ) ^ ((n * n) / 100) < Combinatorics.hypergraphRamsey 3 n := by
  exact Filter.eventually_atTop.2 ⟨10, fun n hn =>
    hypergraphRamsey_three_quadratic_lower n hn⟩

#print axioms quadratic_exponent_lt_choose_three
#print axioms quadratic_first_moment
#print axioms exists_quadratic_coloring
#print axioms hypergraphRamsey_three_quadratic_lower
#print axioms eventually_hypergraphRamsey_three_quadratic_lower

end QuadraticLower
