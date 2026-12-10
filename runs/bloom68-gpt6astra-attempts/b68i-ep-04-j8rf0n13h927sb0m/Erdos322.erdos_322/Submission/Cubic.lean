import Submission.Representations

/-!
# The cubic case of Erdős problem 322

Mahler's identity gives a polynomial lower bound for the cubic representation count.
This file proves the case `k = 3`, independently of either target theorem in `Spec`.
-/

namespace Erdos322

/-- A subtraction-free form of Mahler's three bases, with `v = 4 * (u + d)`. -/
def mahlerTuple (u d : ℕ) : Fin 3 → ℕ :=
  ![9 * u ^ 4,
    3 * u * (61 * u ^ 3 + 192 * u ^ 2 * d + 192 * u * d ^ 2 + 64 * d ^ 3),
    4 * (u + d) * (55 * u ^ 3 + 192 * u ^ 2 * d + 192 * u * d ^ 2 + 64 * d ^ 3)]

lemma mahlerTuple_sum (u d : ℕ) :
    ∑ j, mahlerTuple u d j ^ 3 = (4 * (u + d)) ^ 12 := by
  simp [mahlerTuple, Fin.sum_univ_three]
  ring

lemma mahlerTuple_pos {u : ℕ} (hu : 0 < u) (d : ℕ) (j : Fin 3) :
    0 < mahlerTuple u d j := by
  fin_cases j <;> dsimp [mahlerTuple] <;> positivity

lemma mahler_representationCount_lower (m : ℕ) :
    m ≤ representationCount 3 ((4 * m) ^ 12) := by
  let a (i : Fin m) := mahlerTuple (i.val + 1) (m - (i.val + 1))
  apply representationCount_ge_of_injective (by decide : (3 : ℕ) ≠ 0) a
  · intro i j
    exact mahlerTuple_pos (Nat.succ_pos _) _ j
  · intro i
    dsimp [a]
    rw [mahlerTuple_sum, Nat.add_sub_of_le (by omega : i.val + 1 ≤ m)]
  · intro i j hij
    have h := congrFun hij 0
    change 9 * (i.val + 1) ^ 4 = 9 * (j.val + 1) ^ 4 at h
    have hp : (i.val + 1) ^ 4 = (j.val + 1) ^ 4 := by omega
    have he := Nat.pow_left_injective (by decide : (4 : ℕ) ≠ 0) hp
    apply Fin.ext
    omega

lemma mahler_power_lt {m : ℕ} (hm : 4 < m) :
    (((4 * m) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) < m := by
  have hmR : (4 : ℝ) < m := by exact_mod_cast hm
  have hmul : 4 * (m : ℝ) < (m : ℝ) ^ 2 := by nlinarith
  have hsqrt : ((m : ℝ) ^ 2) ^ (1 / 2 : ℝ) = m := by
    simpa using Real.pow_rpow_inv_natCast (Nat.cast_nonneg m)
      (by decide : (2 : ℕ) ≠ 0)
  have h := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ 4 * m) hmul
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hsqrt] at h
  convert h using 1
  push_cast
  rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ 4 * m)]
  norm_num

/-- Mahler's construction proves the requested conclusion at the cubic exponent. -/
theorem erdos_322_cubic : ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  refine ⟨1 / 24, by norm_num, ?_⟩
  apply Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ (4 * (t + 5)) ^ 12)
  · intro i j hij
    have h := Nat.pow_left_injective (by decide : (12 : ℕ) ≠ 0) hij
    omega
  · intro t
    exact lt_of_lt_of_le (mahler_power_lt (by omega : 4 < t + 5))
      (by exact_mod_cast mahler_representationCount_lower (t + 5))

end Erdos322
