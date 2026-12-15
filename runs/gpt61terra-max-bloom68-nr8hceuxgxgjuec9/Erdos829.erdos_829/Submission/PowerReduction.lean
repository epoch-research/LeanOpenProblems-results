import Submission.CubeUnbounded
import Submission.PerfectCube

/-!
# Power reductions for the sum of two cubes

Write `R n` for the number of ordered representations of `n` as a sum of two
natural cubes, including zero.  For every fixed `m > 0` with `3 ∤ m`, the
polylogarithmic bound with any fixed exponent `C` holds for all `n` if and only
if it holds on `m`th powers, with logarithm measured in the root parameter.

The reverse implication scales every representation of `n` into a power
`(n ^ k) ^ m`, choosing `k = 1` when `m % 3 = 1` and `k = 2` when
`m % 3 = 2`.  If `3 ∣ m`, by contrast, every `m`th power is itself a cube,
and the representation count is bounded by two.  The unrestricted count is
unbounded, so this contrast does not establish the open polylogarithmic bound.
Neither admitted target declaration is used.
-/

open AdditiveCombinatorics Asymptotics Filter Finset

namespace PowerReduction829

/-- Scaling both cube summands by a nonzero cube injects the ordered
representations.  Zero summands and `n = 0` are allowed. -/
theorem scale_representations (n s : ℕ) (hs : s ≠ 0) :
    sumRep Erdos829.cubes n ≤ sumRep Erdos829.cubes (n * s ^ 3) := by
  classical
  simp only [sumRep_def]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 * s ^ 3, p.2 * s ^ 3))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rcases hp with ⟨hsum, ⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨?_, ⟨a * s, ?_⟩, ⟨b * s, ?_⟩⟩
    · rw [← add_mul, hsum]
    · rw [mul_pow, ha]
    · rw [mul_pow, hb]
  · intro p _ q _ heq
    apply Prod.ext
    · exact Nat.mul_right_cancel (pow_pos (Nat.pos_of_ne_zero hs) 3) (congrArg Prod.fst heq)
    · exact Nat.mul_right_cancel (pow_pos (Nat.pos_of_ne_zero hs) 3) (congrArg Prod.snd heq)

/-- The exponent multiplier is exactly `1` in residue class `1` and exactly
`2` in residue class `2`.  In either case the product is `1` modulo `3`. -/
theorem power_reduction_parameters (m : ℕ) (h3 : ¬ 3 ∣ m) :
    ∃ k r : ℕ, ((m % 3 = 1 ∧ k = 1) ∨ (m % 3 = 2 ∧ k = 2)) ∧
      m * k = 1 + 3 * r := by
  have hrem0 : m % 3 ≠ 0 := fun h => h3 (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hrem : m % 3 = 1 ∨ m % 3 = 2 := by
    have hlt := Nat.mod_lt m (by decide : 0 < 3)
    omega
  have hdiv := Nat.mod_add_div m 3
  rcases hrem with h1 | h2
  · refine ⟨1, m / 3, Or.inl ⟨h1, rfl⟩, ?_⟩
    omega
  · refine ⟨2, 2 * (m / 3) + 1, Or.inr ⟨h2, rfl⟩, ?_⟩
    omega

/-- If `m * k = 1 + 3 * r`, scaling gives a pointwise injection into the
`m`th-power fiber at root parameter `n ^ k`.  The case `n = 0` is explicit. -/
theorem scale_to_power (n m k r : ℕ) (hmk : m * k = 1 + 3 * r) :
    sumRep Erdos829.cubes n ≤ sumRep Erdos829.cubes ((n ^ k) ^ m) := by
  have hmkpos : 0 < m * k := by omega
  have hmpos : 0 < m := Nat.pos_of_mul_pos_right hmkpos
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left hmkpos
  by_cases hn : n = 0
  · subst n
    simp [Nat.zero_pow hkpos, Nat.zero_pow hmpos]
  · have hs := scale_representations n (n ^ r) (pow_ne_zero r hn)
    have he : n * (n ^ r) ^ 3 = (n ^ k) ^ m := by
      calc
        n * (n ^ r) ^ 3 = n ^ 1 * n ^ (3 * r) := by
          rw [pow_one, Nat.mul_comm 3 r, pow_mul]
        _ = n ^ (1 + 3 * r) := (pow_add n 1 (3 * r)).symm
        _ = n ^ (k * m) := by rw [← hmk, Nat.mul_comm m k]
        _ = (n ^ k) ^ m := pow_mul n k m
    rwa [he] at hs

/-- One choice of `k`, depending only on `m`, works simultaneously for every
input.  The chosen `k` is `1` or `2` according to the residue of `m` modulo `3`. -/
theorem power_scaling (m : ℕ) (h3 : ¬ 3 ∣ m) :
    ∃ k : ℕ, ((m % 3 = 1 ∧ k = 1) ∨ (m % 3 = 2 ∧ k = 2)) ∧
      ∀ n : ℕ, sumRep Erdos829.cubes n ≤ sumRep Erdos829.cubes ((n ^ k) ^ m) := by
  obtain ⟨k, r, hk, hmk⟩ := power_reduction_parameters m h3
  exact ⟨k, hk, fun n => scale_to_power n m k r hmk⟩

/-- Arbitrarily large `m`th-power parameters have arbitrarily many
representations whenever `3 ∤ m`. -/
theorem power_representations_unbounded_atTop (m M N : ℕ) (h3 : ¬ 3 ∣ m) :
    ∃ t : ℕ, M ≤ t ∧ N ≤ sumRep Erdos829.cubes (t ^ m) := by
  obtain ⟨k, hk, hscale⟩ := power_scaling m h3
  have hkpos : 0 < k := by
    rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  obtain ⟨n, hnM, hnN⟩ := CubeUnbounded829.representations_unbounded_atTop M N
  exact ⟨n ^ k, hnM.trans (Nat.le_pow hkpos), hnN.trans (hscale n)⟩

/-- An explicit eventual-inequality form of a logarithmic big-O bound for a
natural-valued sequence. -/
private theorem bigO_log_iff (f : ℕ → ℕ) (C : ℕ) :
    (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (Real.log n) ^ C) ↔
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (f n : ℝ) ≤ K * (Real.log n) ^ C := by
  constructor
  · intro h
    obtain ⟨K, hK⟩ := isBigO_iff.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hK
    refine ⟨max K 0, le_max_right _ _, N, ?_⟩
    intro n hn
    have hg : 0 ≤ (Real.log (n : ℝ)) ^ C := pow_nonneg (Real.log_natCast_nonneg n) C
    have hf : 0 ≤ (f n : ℝ) := Nat.cast_nonneg _
    have hu := hN n hn
    rw [Real.norm_eq_abs, abs_of_nonneg hf, Real.norm_eq_abs, abs_of_nonneg hg] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hg)
  · rintro ⟨K, hK, N, hN⟩
    apply isBigO_iff.mpr
    refine ⟨K, eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro n hn
    have hg : 0 ≤ (Real.log (n : ℝ)) ^ C := pow_nonneg (Real.log_natCast_nonneg n) C
    have hf : 0 ≤ (f n : ℝ) := Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hf, Real.norm_eq_abs, abs_of_nonneg hg]
      using hN n hn

/-- A general power-restriction principle.  A pointwise comparison with the
`m`th power of `n ^ k` is enough to recover every fixed log-power bound.
The constants change by factors `m ^ C` and `k ^ C`, respectively. -/
theorem bigO_log_iff_power_of_le (f : ℕ → ℕ) (m k C : ℕ)
    (hm : 0 < m) (hk : 0 < k) (hle : ∀ n, f n ≤ f ((n ^ k) ^ m)) :
    ((fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (Real.log n) ^ C)) ↔
    ((fun t : ℕ => (f (t ^ m) : ℝ)) =O[atTop] (fun t : ℕ => (Real.log t) ^ C)) := by
  rw [bigO_log_iff f C, bigO_log_iff (fun t => f (t ^ m)) C]
  constructor
  · rintro ⟨K, hK, N, hN⟩
    refine ⟨K * (m : ℝ) ^ C, mul_nonneg hK (by positivity), N, ?_⟩
    intro t ht
    have htN : N ≤ t ^ m := ht.trans (Nat.le_pow hm)
    calc
      (f (t ^ m) : ℝ) ≤ K * (Real.log (((t ^ m : ℕ) : ℝ))) ^ C := hN (t ^ m) htN
      _ = (K * (m : ℝ) ^ C) * (Real.log t) ^ C := by
        rw [Nat.cast_pow, Real.log_pow, mul_pow]
        ring
  · rintro ⟨K, hK, N, hN⟩
    refine ⟨K * (k : ℝ) ^ C, mul_nonneg hK (by positivity), N, ?_⟩
    intro n hn
    have hnN : N ≤ n ^ k := hn.trans (Nat.le_pow hk)
    have hs : (f n : ℝ) ≤ (f ((n ^ k) ^ m) : ℝ) := Nat.cast_le.mpr (hle n)
    calc
      (f n : ℝ) ≤ (f ((n ^ k) ^ m) : ℝ) := hs
      _ ≤ K * (Real.log (((n ^ k : ℕ) : ℝ))) ^ C := hN (n ^ k) hnN
      _ = (K * (k : ℝ) ^ C) * (Real.log n) ^ C := by
        rw [Nat.cast_pow, Real.log_pow, mul_pow]
        ring

/-- For each fixed `C`, the unrestricted logarithmic bound is equivalent to
its restriction to `m`th powers whenever `m > 0` and `3 ∤ m`. -/
theorem bigO_log_iff_power (m C : ℕ) (hm : 0 < m) (h3 : ¬ 3 ∣ m) :
    ((fun n : ℕ => (sumRep Erdos829.cubes n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C)) ↔
    ((fun t : ℕ => (sumRep Erdos829.cubes (t ^ m) : ℝ)) =O[atTop]
      (fun t : ℕ => (Real.log t) ^ C)) := by
  obtain ⟨k, hk, hscale⟩ := power_scaling m h3
  have hkpos : 0 < k := by
    rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  exact bigO_log_iff_power_of_le (fun n => sumRep Erdos829.cubes n) m k C hm hkpos hscale

/-- The existential polylogarithmic proposition in the specification is
equivalent to the corresponding proposition restricted to `m`th powers.
This is a reduction, not a proof that either proposition holds. -/
theorem polylog_iff_power_polylog (m : ℕ) (hm : 0 < m) (h3 : ¬ 3 ∣ m) :
    (∃ C : ℕ, (fun n : ℕ => (sumRep Erdos829.cubes n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C)) ↔
    (∃ C : ℕ, (fun t : ℕ => (sumRep Erdos829.cubes (t ^ m) : ℝ)) =O[atTop]
      (fun t : ℕ => (Real.log t) ^ C)) :=
  exists_congr fun C => bigO_log_iff_power m C hm h3

/-- If `3 ∣ m`, the input `t ^ m` is a cube.  This exact formula also covers
`m = 0` and Lean's convention `0 ^ 0 = 1`. -/
theorem sumRep_power_of_three_dvd (m t : ℕ) (h3 : 3 ∣ m) :
    sumRep Erdos829.cubes (t ^ m) = if t ^ m = 0 then 1 else 2 := by
  obtain ⟨r, hr⟩ := h3
  have he : t ^ m = (t ^ r) ^ 3 := by
    rw [hr, Nat.mul_comm 3 r, pow_mul]
  calc
    sumRep Erdos829.cubes (t ^ m) = sumRep Erdos829.cubes ((t ^ r) ^ 3) := by rw [he]
    _ = if t ^ r = 0 then 1 else 2 := Erdos829.sumRep_perfect_cube (t ^ r)
    _ = if t ^ m = 0 then 1 else 2 := by rw [he]; simp

/-- For positive `m` divisible by three, the count is `1` at `t = 0` and
exactly `2` at every positive `t`. -/
theorem sumRep_power_of_three_dvd_pos (m t : ℕ) (hm : 0 < m) (h3 : 3 ∣ m) :
    sumRep Erdos829.cubes (t ^ m) = if t = 0 then 1 else 2 := by
  simpa only [pow_eq_zero_iff (Nat.ne_of_gt hm)] using sumRep_power_of_three_dvd m t h3

/-- In particular every such power fiber has at most two representations,
including the exponent-zero case. -/
theorem sumRep_power_le_two (m t : ℕ) (h3 : 3 ∣ m) :
    sumRep Erdos829.cubes (t ^ m) ≤ 2 := by
  rw [sumRep_power_of_three_dvd m t h3]
  split_ifs <;> omega

/-- Unboundedness along arbitrarily large power parameters is characterized
exactly by the condition `3 ∤ m`, even when `m = 0`. -/
theorem power_unbounded_atTop_iff (m : ℕ) :
    (∀ M N : ℕ, ∃ t : ℕ, M ≤ t ∧ N ≤ sumRep Erdos829.cubes (t ^ m)) ↔
      ¬ 3 ∣ m := by
  constructor
  · intro h h3
    obtain ⟨t, _, ht⟩ := h 0 3
    have hb := sumRep_power_le_two m t h3
    omega
  · intro h3 M N
    exact power_representations_unbounded_atTop m M N h3

/-- The restriction to powers of exponent divisible by three satisfies the
`C = 0` bound, unlike the unrestricted count. -/
theorem power_exponent_zero_bigO (m : ℕ) (h3 : 3 ∣ m) :
    (fun t : ℕ => (sumRep Erdos829.cubes (t ^ m) : ℝ)) =O[atTop]
      (fun t : ℕ => (Real.log t) ^ (0 : ℕ)) := by
  apply IsBigO.of_bound 2
  filter_upwards [] with t
  rw [pow_zero, norm_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h := sumRep_power_le_two m t h3
  exact_mod_cast h

/-- The power-restricted exponent-zero bound holds exactly for multiples of
three, including the constant sequence obtained when `m = 0`. -/
theorem power_exponent_zero_bigO_iff (m : ℕ) :
    ((fun t : ℕ => (sumRep Erdos829.cubes (t ^ m) : ℝ)) =O[atTop]
      (fun t : ℕ => (Real.log t) ^ (0 : ℕ))) ↔ 3 ∣ m := by
  constructor
  · intro h
    by_contra h3
    have hm0 : m ≠ 0 := by
      intro he
      subst m
      exact h3 (dvd_zero 3)
    exact CubeUnbounded829.exponent_zero_not_bigO
      ((bigO_log_iff_power m 0 (Nat.pos_of_ne_zero hm0) h3).mpr h)
  · exact power_exponent_zero_bigO m

/-- The requested exponent-zero contrast, with both assertions made explicit. -/
theorem exponent_zero_contrast (m : ℕ) (h3 : 3 ∣ m) :
    ((fun t : ℕ => (sumRep Erdos829.cubes (t ^ m) : ℝ)) =O[atTop]
      (fun t : ℕ => (Real.log t) ^ (0 : ℕ))) ∧
    ¬ ((fun n : ℕ => (sumRep Erdos829.cubes n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ (0 : ℕ))) :=
  ⟨power_exponent_zero_bigO m h3, CubeUnbounded829.exponent_zero_not_bigO⟩

/-- The condition `3 ∤ m` is sharp for equivalence simultaneously at every
logarithmic exponent, including the exceptional case `m = 0`. -/
theorem all_log_exponents_reduction_iff (m : ℕ) :
    (∀ C : ℕ,
      ((fun n : ℕ => (sumRep Erdos829.cubes n : ℝ)) =O[atTop]
        (fun n : ℕ => (Real.log n) ^ C)) ↔
      ((fun t : ℕ => (sumRep Erdos829.cubes (t ^ m) : ℝ)) =O[atTop]
        (fun t : ℕ => (Real.log t) ^ C))) ↔ ¬ 3 ∣ m := by
  constructor
  · intro h h3
    exact CubeUnbounded829.exponent_zero_not_bigO ((h 0).mpr (power_exponent_zero_bigO m h3))
  · intro h3 C
    have hm : 0 < m := by
      have hm0 : m ≠ 0 := by
        intro he
        subst m
        exact h3 (dvd_zero 3)
      exact Nat.pos_of_ne_zero hm0
    exact bigO_log_iff_power m C hm h3

end PowerReduction829
