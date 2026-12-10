import FormalConjecturesUtil

/-!
# The cubic case of Erdős Problem 322

Mahler's identity supplies `m` distinct ordered representations of `(3 * m)^12`
as a sum of three positive cubes.  This file proves only the cubic case; it does
not address any higher degree and does not import `Submission.Spec`.
-/

namespace Erdos322

/-- Mahler's polynomial identity, over the integers. -/
theorem mahler_cubic_identity (u v : ℤ) :
    (9 * u ^ 4) ^ 3 + (3 * u * v ^ 3 - 9 * u ^ 4) ^ 3 +
      (v ^ 4 - 9 * u ^ 3 * v) ^ 3 = v ^ 12 := by
  ring

/-- The second base after substituting `v = 3 * m`, including its exact expansion. -/
theorem mahler_cubic_second_base (m u : ℤ) :
    3 * u * (3 * m) ^ 3 - 9 * u ^ 4 = 9 * u * (9 * m ^ 3 - u ^ 3) := by
  calc
    3 * u * (3 * m) ^ 3 - 9 * u ^ 4 = 81 * u * m ^ 3 - 9 * u ^ 4 := by ring
    _ = 9 * u * (9 * m ^ 3 - u ^ 3) := by ring

/-- The third base is `81*m^4 - 27*m*u^3 = 27*m*(3*m^3 - u^3)`. -/
theorem mahler_cubic_third_base (m u : ℤ) :
    (3 * m) ^ 4 - 9 * u ^ 3 * (3 * m) = 27 * m * (3 * m ^ 3 - u ^ 3) := by
  calc
    (3 * m) ^ 4 - 9 * u ^ 3 * (3 * m) = 81 * m ^ 4 - 27 * m * u ^ 3 := by ring
    _ = 27 * m * (3 * m ^ 3 - u ^ 3) := by ring

/-- The three bases obtained by setting `v = 3 * m` in Mahler's identity. -/
def cubicBases (m u : ℕ) : Fin 3 → ℕ :=
  ![9 * u ^ 4, 9 * u * (9 * m ^ 3 - u ^ 3), 27 * m * (3 * m ^ 3 - u ^ 3)]

/-- The factored bases have the required sum of cubes.  The hypothesis makes
both natural-number subtractions agree with integer subtraction. -/
theorem cubicBases_sum (m u : ℕ) (hu : u ≤ m) :
    ∑ i, (cubicBases m u i) ^ 3 = (3 * m) ^ 12 := by
  have hpow : u ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hu 3
  have h3 : u ^ 3 ≤ 3 * m ^ 3 := by omega
  have h9 : u ^ 3 ≤ 9 * m ^ 3 := by omega
  simp only [Fin.sum_univ_three, cubicBases, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  zify [h3, h9]
  simpa only [mahler_cubic_second_base, mahler_cubic_third_base] using
    mahler_cubic_identity (u : ℤ) (3 * (m : ℤ))

/-- All three bases are positive when `1 ≤ u ≤ m`. -/
theorem cubicBases_pos (m u : ℕ) (hu : 1 ≤ u) (hum : u ≤ m) (i : Fin 3) :
    0 < cubicBases m u i := by
  have hu0 : 0 < u := by omega
  have hm : 0 < m := lt_of_lt_of_le hu0 hum
  have hpow : u ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hum 3
  have hm3 : 0 < m ^ 3 := pow_pos hm _
  have h3 : 0 < 3 * m ^ 3 - u ^ 3 := Nat.sub_pos_of_lt (by omega)
  have h9 : 0 < 9 * m ^ 3 - u ^ 3 := Nat.sub_pos_of_lt (by omega)
  fin_cases i <;> dsimp [cubicBases] <;> positivity

/-- Every base fits in the finite type used in the raw representation count. -/
theorem cubicBases_le (m u : ℕ) (hu : u ≤ m) (i : Fin 3) :
    cubicBases m u i ≤ (3 * m) ^ 12 := by
  calc
    cubicBases m u i ≤ (cubicBases m u i) ^ 3 := Nat.le_self_pow (by decide) _
    _ ≤ ∑ j, (cubicBases m u j) ^ 3 :=
      Finset.single_le_sum (f := fun j : Fin 3 => (cubicBases m u j) ^ 3)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = (3 * m) ^ 12 := cubicBases_sum m u hu

/-- The representation indexed by `j`, with parameter `u = j + 1`. -/
def cubicRepresentation (m : ℕ) (j : Fin m) : Fin 3 → Fin ((3 * m) ^ 12 + 1) :=
  fun i => ⟨cubicBases m (j.val + 1) i,
    Nat.lt_succ_of_le (cubicBases_le m (j.val + 1) (Nat.succ_le_of_lt j.isLt) i)⟩

/-- Each constructed representation has positive coordinates and the correct sum. -/
theorem cubicRepresentation_valid (m : ℕ) (j : Fin m) :
    (∀ i, 0 < (cubicRepresentation m j i : ℕ)) ∧
      ∑ i, (cubicRepresentation m j i : ℕ) ^ 3 = (3 * m) ^ 12 := by
  constructor
  · intro i
    exact cubicBases_pos m (j.val + 1) (by omega) (Nat.succ_le_of_lt j.isLt) i
  · exact cubicBases_sum m (j.val + 1) (Nat.succ_le_of_lt j.isLt)

/-- The first coordinate `9 * (j + 1)^4` distinguishes the representations. -/
theorem cubicRepresentation_injective (m : ℕ) :
    Function.Injective (cubicRepresentation m) := by
  intro j k h
  have h0 : 9 * (j.val + 1) ^ 4 = 9 * (k.val + 1) ^ 4 :=
    congrArg (fun a => (a 0 : ℕ)) h
  have hp : (j.val + 1) ^ 4 = (k.val + 1) ^ 4 := Nat.mul_left_cancel (by decide) h0
  have heq : j.val + 1 = k.val + 1 := Nat.pow_left_injective (by decide) hp
  apply Fin.ext
  omega

/-- There are at least `m` ordered positive-cube representations of `(3 * m)^12`. -/
theorem cubic_representation_count_lower_bound (m : ℕ) :
    m ≤ ((Finset.univ : Finset (Fin 3 → Fin ((3 * m) ^ 12 + 1))).filter
      (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = (3 * m) ^ 12)).card := by
  classical
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin 3 → Fin ((3 * m) ^ 12 + 1))).filter
      (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = (3 * m) ^ 12))
    (cubicRepresentation m)
    (by
      intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cubicRepresentation_valid m j⟩)
    (cubicRepresentation_injective m).injOn
  simpa using h

/-- The real power in the cubic case is exactly `sqrt (3 * m)`. -/
theorem cubic_parameter_rpow (m : ℕ) :
    (((3 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) = Real.sqrt (3 * (m : ℝ)) := by
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity), Real.sqrt_eq_rpow]
  norm_num

/-- For `m ≥ 4`, the prescribed power is strictly less than the number of
representations constructed above. -/
theorem cubic_parameter_rpow_lt (m : ℕ) (hm : 4 ≤ m) :
    (((3 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) < (m : ℝ) := by
  rw [cubic_parameter_rpow]
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  apply (Real.sqrt_lt (by positivity) (by positivity)).2
  nlinarith

/-- At every parameter `m ≥ 4`, the raw cubic count exceeds the `1/24` power. -/
theorem cubic_count_gt_rpow (m : ℕ) (hm : 4 ≤ m) :
    (((3 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) <
      (((Finset.univ : Finset (Fin 3 → Fin ((3 * m) ^ 12 + 1))).filter
        (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = (3 * m) ^ 12)).card : ℝ) := by
  exact lt_of_lt_of_le (cubic_parameter_rpow_lt m hm)
    (by exact_mod_cast cubic_representation_count_lower_bound m)

/-- The cubic case of Erdős Problem 322, with the explicit exponent `1/24`.
The count is written literally to keep this reusable lemma independent of `Spec`. -/
theorem cubic_infinitely_many :
    {n : ℕ | (n : ℝ) ^ (1 / 24 : ℝ) <
      (((Finset.univ : Finset (Fin 3 → Fin (n + 1))).filter
        (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 3 = n)).card : ℝ)}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (3 * (t + 4)) ^ 12)
  · intro t s h
    have hp : 3 * (t + 4) = 3 * (s + 4) := Nat.pow_left_injective (by decide) h
    omega
  · intro t
    exact cubic_count_gt_rpow (t + 4) (by omega)

end Erdos322
