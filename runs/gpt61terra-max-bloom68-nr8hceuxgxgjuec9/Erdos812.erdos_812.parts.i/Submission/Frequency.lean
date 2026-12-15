import Submission.Exponential

/-!
# Frequently large successive Ramsey ratios

The exponential lower bound for diagonal Ramsey numbers forces the ratio of
successive terms to be at least `4 / 3` arbitrarily far out.  If all ratios
past some point were smaller, telescoping in steps of two would bound the even
terms by a constant times `(16 / 9) ^ k`, contradicting the lower bound
`2 ^ k`.  This frequent statement does not assert the open uniform eventual
bound on every sufficiently large ratio.
-/

open Combinatorics Filter

namespace FrequencyRamsey

/-- The finite Ramsey theorem makes the set defining the infimum nonempty. -/
private theorem good_nonempty (n : ℕ) : {m | ExponentialRamsey.Good n m}.Nonempty := by
  let M := Nat.choose (n + n) n
  have hprop : Diagonal.HasRamseyProperty M n n := Diagonal.hasRamseyProperty_choose n n
  refine ⟨M, ?_⟩
  intro c
  have hM : M ≤ (Finset.univ : Finset (Fin M)).card := by simp
  rcases hprop c Finset.univ hM with ⟨S, _, hS, hmono⟩ | ⟨S, _, hS, hmono⟩
  · exact ⟨S, hS, false, hmono⟩
  · exact ⟨S, hS, true, hmono⟩

/-- In particular, a diagonal Ramsey number is at least the number of vertices sought. -/
theorem le_ramsey (n : ℕ) : n ≤ hypergraphRamsey 2 n :=
  le_hypergraphRamsey 2 n (good_nonempty n)

/-- The consecutive diagonal Ramsey ratio is at least `4 / 3` arbitrarily far out. -/
theorem ramsey_ratio_frequently_ge_four_thirds :
    ∃ᶠ n : ℕ in Filter.atTop,
      (4 : ℝ) / 3 ≤ (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) := by
  classical
  rw [Filter.frequently_atTop]
  intro N
  by_contra h
  have hratio (n : ℕ) (hn : N ≤ n) :
      (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) < (4 : ℝ) / 3 :=
    lt_of_not_ge (fun hge => h ⟨n, hn, hge⟩)
  have hstep (n : ℕ) (hn : N ≤ n) (hnpos : 0 < n) :
      (hypergraphRamsey 2 (n + 1) : ℝ) ≤
        ((4 : ℝ) / 3) * (hypergraphRamsey 2 n : ℝ) := by
    have hposNat : 0 < hypergraphRamsey 2 n := lt_of_lt_of_le hnpos (le_ramsey n)
    have hpos : (0 : ℝ) < (hypergraphRamsey 2 n : ℝ) := by exact_mod_cast hposNat
    exact le_of_lt ((div_lt_iff₀ hpos).mp (hratio n hn))
  -- Start at an even index strictly beyond the exceptional initial segment.
  let M := 2 * (N + 1)
  have htel (k : ℕ) :
      (hypergraphRamsey 2 (M + k) : ℝ) ≤
        (hypergraphRamsey 2 M : ℝ) * ((4 : ℝ) / 3) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hnext := hstep (M + k) (by dsimp [M]; omega) (by dsimp [M]; omega)
      calc
        (hypergraphRamsey 2 (M + (k + 1)) : ℝ) =
            (hypergraphRamsey 2 ((M + k) + 1) : ℝ) := by rw [Nat.add_assoc]
        _ ≤ ((4 : ℝ) / 3) * (hypergraphRamsey 2 (M + k) : ℝ) := hnext
        _ ≤ ((4 : ℝ) / 3) *
            ((hypergraphRamsey 2 M : ℝ) * ((4 : ℝ) / 3) ^ k) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (hypergraphRamsey 2 M : ℝ) * ((4 : ℝ) / 3) ^ (k + 1) := by
              rw [pow_succ]
              ring
  have hupper (k : ℕ) :
      (hypergraphRamsey 2 (2 * (N + 1 + k)) : ℝ) ≤
        (hypergraphRamsey 2 M : ℝ) * ((16 : ℝ) / 9) ^ k := by
    have hindex : M + 2 * k = 2 * (N + 1 + k) := by dsimp [M]; omega
    have hpower : ((4 : ℝ) / 3) ^ (2 * k) = ((16 : ℝ) / 9) ^ k := by
      rw [pow_mul]
      norm_num
    have ht := htel (2 * k)
    rw [hindex, hpower] at ht
    exact ht
  have hlower (k : ℕ) :
      (2 : ℝ) ^ k ≤ (hypergraphRamsey 2 (2 * (N + 1 + k)) : ℝ) := by
    have hbase := ExponentialRamsey.two_pow_half_le_ramsey (2 * (N + 1 + k)) (by omega)
    have hlowerNat : 2 ^ k ≤ hypergraphRamsey 2 (2 * (N + 1 + k)) :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans hbase
    exact_mod_cast hlowerNat
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (hypergraphRamsey 2 M : ℝ)
    (show (1 : ℝ) < 9 / 8 by norm_num)
  have hbound : ((9 : ℝ) / 8) ^ k ≤ (hypergraphRamsey 2 M : ℝ) := by
    have hcomparison := (hlower k).trans (hupper k)
    have hpos : (0 : ℝ) < ((16 : ℝ) / 9) ^ k := by positivity
    calc
      ((9 : ℝ) / 8) ^ k = ((2 : ℝ) / (16 / 9)) ^ k := by norm_num
      _ = (2 : ℝ) ^ k / ((16 : ℝ) / 9) ^ k := div_pow _ _ _
      _ ≤ (hypergraphRamsey 2 M : ℝ) := (div_le_iff₀ hpos).2 hcomparison
  exact (not_lt_of_ge hbound) hk

end FrequencyRamsey

#print axioms FrequencyRamsey.le_ramsey
#print axioms FrequencyRamsey.ramsey_ratio_frequently_ge_four_thirds
