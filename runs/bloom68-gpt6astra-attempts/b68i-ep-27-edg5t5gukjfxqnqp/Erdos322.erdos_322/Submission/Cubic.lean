import FormalConjecturesUtil

/-!
# A cubic case of the representation-counting problem

Mahler's identity supplies at least `m` ordered positive representations of
`(4 * m)^12` as a sum of three cubes. For `m ≥ 5`, this exceeds the `1/24` power
of that integer. This file treats only the cubic case.
-/

namespace Erdos322Cubic

/-- The number of ordered representations by `k` positive `k`th powers. -/
def representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card

/-- Mahler's three bases, with `v = 4 * (u + h)`, expanded to avoid subtraction. -/
def mahlerTriple (u h : ℕ) : Fin 3 → ℕ :=
  ![9 * u ^ 4,
    183 * u ^ 4 + 576 * u ^ 3 * h + 576 * u ^ 2 * h ^ 2 + 192 * u * h ^ 3,
    220 * u ^ 4 + 988 * u ^ 3 * h + 1536 * u ^ 2 * h ^ 2 +
      1024 * u * h ^ 3 + 256 * h ^ 4]

/-- The non-subtraction form of Mahler's identity. -/
theorem mahlerTriple_sum (u h : ℕ) :
    ∑ i, mahlerTriple u h i ^ 3 = (4 * (u + h)) ^ 12 := by
  simp [Fin.sum_univ_three, mahlerTriple]
  ring

theorem mahlerTriple_pos {u : ℕ} (hu : 0 < u) (h : ℕ) :
    ∀ i, 0 < mahlerTriple u h i := by
  intro i
  fin_cases i <;> dsimp [mahlerTriple] <;> positivity

/-- Each base fits in the finite interval used by `representationCount`. -/
theorem mahlerTriple_le (u h : ℕ) (i : Fin 3) :
    mahlerTriple u h i ≤ (4 * (u + h)) ^ 12 := by
  calc
    mahlerTriple u h i ≤ mahlerTriple u h i ^ 3 := Nat.le_self_pow (by decide) _
    _ ≤ ∑ j, mahlerTriple u h j ^ 3 :=
      Finset.single_le_sum (f := fun j : Fin 3 ↦ mahlerTriple u h j ^ 3)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = (4 * (u + h)) ^ 12 := mahlerTriple_sum u h

/-- The representation indexed by `j`, using `u = j + 1` and `h = m - u`. -/
def cubicRepresentation (m : ℕ) (j : Fin m) : Fin 3 → Fin ((4 * m) ^ 12 + 1) :=
  fun i ↦ ⟨mahlerTriple (j.val + 1) (m - (j.val + 1)) i,
    Nat.lt_succ_of_le (by
      simpa only [Nat.add_sub_of_le (Nat.succ_le_of_lt j.isLt)] using
        mahlerTriple_le (j.val + 1) (m - (j.val + 1)) i)⟩

theorem cubicRepresentation_valid (m : ℕ) (j : Fin m) :
    (∀ i, 0 < (cubicRepresentation m j i : ℕ)) ∧
      ∑ i, (cubicRepresentation m j i : ℕ) ^ 3 = (4 * m) ^ 12 := by
  constructor
  · exact mahlerTriple_pos (Nat.succ_pos j.val) (m - (j.val + 1))
  · change ∑ i, mahlerTriple (j.val + 1) (m - (j.val + 1)) i ^ 3 = _
    rw [mahlerTriple_sum, Nat.add_sub_of_le (Nat.succ_le_of_lt j.isLt)]

/-- Distinct indices have distinct first coordinates `9 * (j + 1)^4`. -/
theorem cubicRepresentation_injective (m : ℕ) :
    Function.Injective (cubicRepresentation m) := by
  intro a b hab
  have h := congrArg (fun f ↦ (f 0).val) hab
  change 9 * (a.val + 1) ^ 4 = 9 * (b.val + 1) ^ 4 at h
  have hpow := Nat.mul_left_cancel (by decide : 0 < 9) h
  have hbase := Nat.pow_left_injective (by decide : 4 ≠ 0) hpow
  apply Fin.ext
  omega

/-- Mahler's identity gives `m` different ordered positive cubic representations. -/
theorem representationCount_lower_bound (m : ℕ) :
    m ≤ representationCount 3 ((4 * m) ^ 12) := by
  classical
  unfold representationCount
  calc
    m = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn (cubicRepresentation m)
      · intro j hj
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, cubicRepresentation_valid m j⟩
      · exact (cubicRepresentation_injective m).injOn

/-- On the constructed family, the count exceeds the `1/24` power once `m ≥ 5`. -/
theorem representationCount_gt_rpow (m : ℕ) (hm : 5 ≤ m) :
    (((4 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) <
      representationCount 3 ((4 * m) ^ 12) := by
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hroot : (((4 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) =
      Real.sqrt (4 * (m : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num [Real.sqrt_eq_rpow]
  calc
    (((4 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) = Real.sqrt (4 * (m : ℝ)) := hroot
    _ < (m : ℝ) := by
      apply (Real.sqrt_lt (by positivity) (Nat.cast_nonneg m)).2
      nlinarith [sq_nonneg ((m : ℝ) - 4)]
    _ ≤ (representationCount 3 ((4 * m) ^ 12) : ℝ) := by
      exact_mod_cast representationCount_lower_bound m

/-- Infinitely many integers have more than their `1/24` power of cubic representations. -/
theorem cubic_growth_infinite :
    {n : ℕ | (n : ℝ) ^ (1 / 24 : ℝ) < representationCount 3 n}.Infinite := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ (4 * (t + 5)) ^ 12)
  · intro a b hab
    have hpow := Nat.pow_left_injective (by decide : 12 ≠ 0) hab
    have hbase := Nat.mul_left_cancel (by decide : 0 < 4) hpow
    omega
  · intro t
    exact representationCount_gt_rpow (t + 5) (by omega)

/-- The positive-exponent representation bound for `k = 3` only. -/
theorem erdos_322_cubic :
    ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  exact ⟨1 / 24, by norm_num, cubic_growth_infinite⟩

end Erdos322Cubic
