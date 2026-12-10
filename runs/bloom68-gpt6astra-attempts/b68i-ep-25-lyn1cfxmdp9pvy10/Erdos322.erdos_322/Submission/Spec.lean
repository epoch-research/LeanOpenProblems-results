import FormalConjecturesUtil

/-!
# Erdős Problem 322

*References:*
- [erdosproblems.com/322](https://www.erdosproblems.com/322)
- [Er36] Erdős, Paul, *On the Representation of an Integer as the Sum of k k-th Powers*. J. London
  Math. Soc. (1936), 133-136.
- [Er65b] Erdős, Paul, *Some recent advances and current problems in number theory*. Lectures on
  Modern Mathematics, Vol. III (1965), 196-244.
- [Gu04] Guy, Richard K., *Unsolved problems in number theory*. (2004), xviii+437.
- [Ma36] Mahler, Kurt, *Note on Hypothesis K of Hardy and Littlewood*. J. London Math. Soc. (1936),
  136-138.
-/

namespace Erdos322

/-- For `k ≥ 3`, the number of ordered representations of `n` as a sum of `k` many `k`th
powers of positive integers. The bases can be restricted to the interval from `1` to `n`,
since `x ≤ x ^ k` for positive `x`. -/
def representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card

/-- Mahler's identity, with `v = 3 * m`, gives a positive triple for every
`1 ≤ u ≤ m`. The first coordinate records `u` injectively. -/
private lemma three_cubes_family (m u : ℕ) (hu : 0 < u) (hum : u ≤ m) :
    ∃ a : Fin 3 → Fin ((3 * m) ^ 12 + 1),
      (∀ i, 0 < (a i : ℕ)) ∧
      (∑ i, (a i : ℕ) ^ 3 = (3 * m) ^ 12) ∧ (a 0 : ℕ) = 9 * u ^ 4 := by
  have hm : 0 < m := hu.trans_le hum
  have hp : u ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hum 3
  have hm3 : 0 < m ^ 3 := pow_pos hm 3
  have h3 : u ^ 3 < 3 * m ^ 3 := by omega
  have h9 : u ^ 3 < 9 * m ^ 3 := by omega
  have hd3 : 0 < 3 * m ^ 3 - u ^ 3 := Nat.sub_pos_of_lt h3
  have hd9 : 0 < 9 * m ^ 3 - u ^ 3 := Nat.sub_pos_of_lt h9
  -- These are `9*u^4`, `3*u*v^3 - 9*u^4`, and `v^4 - 9*u^3*v`,
  -- factored so that positivity and natural-number subtraction are transparent.
  let b : Fin 3 → ℕ :=
    ![9 * u ^ 4, 9 * u * (9 * m ^ 3 - u ^ 3), 27 * m * (3 * m ^ 3 - u ^ 3)]
  have hb : ∀ i, 0 < b i := by
    intro i
    fin_cases i <;> dsimp [b] <;> positivity
  have hsum : ∑ i, b i ^ 3 = (3 * m) ^ 12 := by
    rw [Fin.sum_univ_three]
    change (9 * u ^ 4) ^ 3 + (9 * u * (9 * m ^ 3 - u ^ 3)) ^ 3 +
      (27 * m * (3 * m ^ 3 - u ^ 3)) ^ 3 = (3 * m) ^ 12
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub h9.le, Nat.cast_sub h3.le]
    ring
  have hle (i : Fin 3) : b i ≤ (3 * m) ^ 12 := by
    calc
      b i ≤ b i ^ 3 := Nat.le_self_pow (by decide) _
      _ ≤ ∑ j, b j ^ 3 := Finset.single_le_sum (f := fun j => b j ^ 3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = (3 * m) ^ 12 := hsum
  exact ⟨fun i => ⟨b i, Nat.lt_succ_of_le (hle i)⟩, hb, hsum, rfl⟩

/-- The `m` parameters `u = 1, …, m` yield distinct ordered representations. -/
private lemma representationCount_three_ge (m : ℕ) :
    m ≤ representationCount 3 ((3 * m) ^ 12) := by
  classical
  choose a ha_pos ha_sum ha_zero using fun u : Fin m =>
    three_cubes_family m (u.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt u.isLt)
  let s : Finset (Fin 3 → Fin ((3 * m) ^ 12 + 1)) := Finset.univ.filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = (3 * m) ^ 12)
  let f : Fin m → {a // a ∈ s} := fun u =>
    ⟨a u, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
             exact ⟨ha_pos u, ha_sum u⟩⟩
  have hf : Function.Injective f := by
    intro u v h
    have h0 : (a u 0 : ℕ) = (a v 0 : ℕ) :=
      congrArg (fun t : {a // a ∈ s} => (t.val 0 : ℕ)) h
    rw [ha_zero u, ha_zero v] at h0
    have hpow := Nat.mul_left_cancel (by decide : 0 < 9) h0
    have heq := (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp hpow
    apply Fin.ext
    omega
  simpa only [Fintype.card_fin, Fintype.card_coe, s, representationCount] using
    Fintype.card_le_of_injective f hf

/-- On the constructed sequence, exponent `1/24` gives `sqrt (3*m) < m`. -/
private lemma three_rpow_lt (m : ℕ) (hm : 4 ≤ m) :
    (((3 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) < m := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hnonneg : (0 : ℝ) ≤ 3 * m := by positivity
  calc
    (((3 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) =
        ((3 * (m : ℝ)) ^ 12) ^ (1 / 24 : ℝ) := by norm_cast
    _ = (3 * (m : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast_mul hnonneg]
      norm_num
    _ = Real.sqrt (3 * (m : ℝ)) := (Real.sqrt_eq_rpow _).symm
    _ < m := (Real.sqrt_lt hnonneg (by positivity)).2 (by nlinarith)

/-- The cubic subcase of Erdős problem 322, with the explicit exponent `1/24`.
This uses only the constructed family, independently of the general conjecture. -/
theorem erdos_322_three : ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  refine ⟨1 / 24, by norm_num, Set.infinite_of_forall_exists_gt ?_⟩
  intro N
  refine ⟨(3 * (N + 4)) ^ 12, ?_, ?_⟩
  · exact (three_rpow_lt (N + 4) (by omega)).trans_le
      (by exact_mod_cast representationCount_three_ge (N + 4))
  · calc
      N < 3 * (N + 4) := by omega
      _ ≤ (3 * (N + 4)) ^ 12 := Nat.le_self_pow (by decide) _


/--
Let $k\geq 3$ and $A\subset \mathbb{N}$ be the set of $k$th powers. What is the order of growth of $1_A^{(k)}(n)$, i.e. the number of representations of $n$ as the sum of $k$ many $k$th powers? Does there exist some $c>0$ and infinitely many $n$ such that $$1_A^{(k)}(n) >n^c?$$
-/
theorem erdos_322 : 
    ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite := by
  sorry

end Erdos322

theorem Erdos322.erdos_322.disproof : ¬ (type_of% @Erdos322.erdos_322) := sorry
