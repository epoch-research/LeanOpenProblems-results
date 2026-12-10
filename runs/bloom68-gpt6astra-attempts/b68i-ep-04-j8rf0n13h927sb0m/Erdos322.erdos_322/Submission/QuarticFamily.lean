import Submission.Quartic

/-!
# An explicit unbounded family of quartic representation counts

The recurrence below expresses powers of `1 + 4 * √(-3)`. Its norm and a
modulo-seven invariant give distinct representations after a common scaling.
This is a logarithmic, not a positive-power, lower bound.
-/

namespace Erdos322.QuarticFamily

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

def xy : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => ((xy j).1 - 12 * (xy j).2, 4 * (xy j).1 + (xy j).2)

def x (j : ℕ) : ℤ := (xy j).1

def y (j : ℕ) : ℤ := (xy j).2

@[simp] lemma x_zero : x 0 = 1 := rfl
@[simp] lemma y_zero : y 0 = 0 := rfl
@[simp] lemma x_succ (j : ℕ) : x (j + 1) = x j - 12 * y j := rfl
@[simp] lemma y_succ (j : ℕ) : y (j + 1) = 4 * x j + y j := rfl

lemma norm_identity (j : ℕ) : x j ^ 2 + 3 * y j ^ 2 = (7 : ℤ) ^ (2 * j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    calc
      x (j + 1) ^ 2 + 3 * y (j + 1) ^ 2 = 49 * (x j ^ 2 + 3 * y j ^ 2) := by
        rw [x_succ, y_succ]
        ring
      _ = 49 * (7 : ℤ) ^ (2 * j) := by rw [ih]
      _ = (7 : ℤ) ^ (2 * (j + 1)) := by
        rw [Nat.mul_add, pow_add]
        norm_num
        ring

lemma plus_mod_seven (j : ℕ) : ((x j + 2 * y j : ℤ) : ZMod 7) = 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have he : x (j + 1) + 2 * y (j + 1) =
        2 * (x j + 2 * y j) + 7 * (x j - 2 * y j) := by
      rw [x_succ, y_succ]
      ring
    rw [he]
    push_cast
    have ih' := ih
    push_cast at ih'
    rw [show (7 : ZMod 7) = 0 by decide, zero_mul, add_zero, ih', pow_succ]
    ring

lemma relation_mod_seven {j : ℕ} (hj : 0 < j) :
    (x j : ZMod 7) = 2 * (y j : ZMod 7) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have h : ((x (j + 1) - 2 * y (j + 1) : ℤ) : ZMod 7) = 0 := by
    have he : x (j + 1) - 2 * y (j + 1) = -7 * (x j + 2 * y j) := by
      rw [x_succ, y_succ]
      ring
    rw [he]
    push_cast
    rw [show (7 : ZMod 7) = 0 by decide]
    simp
  push_cast at h
  exact sub_eq_zero.mp h

lemma y_cast_ne_zero {j : ℕ} (hj : 0 < j) : (y j : ZMod 7) ≠ 0 := by
  intro hy
  have h := plus_mod_seven j
  push_cast at h
  rw [relation_mod_seven hj, hy] at h
  norm_num at h
  exact (pow_ne_zero j (by decide : (2 : ZMod 7) ≠ 0)) h.symm

lemma y_not_dvd_seven {j : ℕ} (hj : 0 < j) : ¬ 7 ∣ (y j).natAbs := by
  intro h
  have hi : (7 : ℤ) ∣ y j := Int.natCast_dvd.mpr h
  exact y_cast_ne_zero hj ((ZMod.intCast_zmod_eq_zero_iff_dvd (y j) 7).mpr hi)

lemma coordinates_ne_zero {j : ℕ} (hj : 0 < j) :
    x j - y j ≠ 0 ∧ y j ≠ 0 ∧ x j + y j ≠ 0 := by
  have hy := y_cast_ne_zero hj
  have hrel := relation_mod_seven hj
  have hminus : ((x j - y j : ℤ) : ZMod 7) ≠ 0 := by
    push_cast
    rw [hrel]
    rw [show 2 * (y j : ZMod 7) - (y j : ZMod 7) = (y j : ZMod 7) by ring]
    exact hy
  have hplus : ((x j + y j : ℤ) : ZMod 7) ≠ 0 := by
    push_cast
    rw [hrel]
    rw [show 2 * (y j : ZMod 7) + (y j : ZMod 7) = 3 * (y j : ZMod 7) by ring]
    exact mul_ne_zero (by decide : (3 : ZMod 7) ≠ 0) hy
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [h] at hminus
  · intro h
    simp [h] at hy
  · intro h
    simp [h] at hplus

def tuple (j : ℕ) : Fin 4 → ℕ :=
  ![(x j - y j).natAbs, 2 * (y j).natAbs, (x j + y j).natAbs, 7 ^ j]

lemma tuple_positive {j : ℕ} (hj : 0 < j) (i : Fin 4) : 0 < tuple j i := by
  obtain ⟨hminus, hy, hplus⟩ := coordinates_ne_zero hj
  have hm := Int.natAbs_pos.mpr hminus
  have hy' := Int.natAbs_pos.mpr hy
  have hp := Int.natAbs_pos.mpr hplus
  fin_cases i <;> dsimp [tuple] <;> positivity

lemma tuple_sum (j : ℕ) : ∑ i, tuple j i ^ 4 = 3 * 7 ^ (4 * j) := by
  apply Int.ofNat_injective
  change ((∑ i, tuple j i ^ 4 : ℕ) : ℤ) = ((3 * 7 ^ (4 * j) : ℕ) : ℤ)
  rw [Fin.sum_univ_four]
  dsimp [tuple]
  push_cast
  simp only [mul_pow, (by decide : Even 4).pow_abs]
  calc
    (x j - y j) ^ 4 + 2 ^ 4 * y j ^ 4 + (x j + y j) ^ 4 + ((7 : ℤ) ^ j) ^ 4 =
        2 * (x j ^ 2 + 3 * y j ^ 2) ^ 2 + ((7 : ℤ) ^ j) ^ 4 := by ring
    _ = 3 * (7 : ℤ) ^ (4 * j) := by
      rw [norm_identity]
      simp only [← pow_mul]
      rw [show 2 * j * 2 = 4 * j by omega, show j * 4 = 4 * j by omega]
      ring

def scaledTuple (m j : ℕ) : Fin 4 → ℕ :=
  fun i ↦ 7 ^ (m - j) * tuple j i

lemma scaledTuple_positive (m : ℕ) {j : ℕ} (hj : 0 < j) (i : Fin 4) :
    0 < scaledTuple m j i := by
  dsimp [scaledTuple]
  exact Nat.mul_pos (by positivity) (tuple_positive hj i)

lemma scaledTuple_sum {m j : ℕ} (hj : j ≤ m) :
    ∑ i, scaledTuple m j i ^ 4 = 3 * 7 ^ (4 * m) := by
  simp only [scaledTuple, mul_pow, ← Finset.mul_sum, tuple_sum, ← pow_mul]
  calc
    7 ^ ((m - j) * 4) * (3 * 7 ^ (4 * j)) =
        3 * (7 ^ ((m - j) * 4) * 7 ^ (4 * j)) := by ring
    _ = 3 * 7 ^ ((m - j) * 4 + 4 * j) := by rw [← pow_add]
    _ = 3 * 7 ^ (4 * m) := by congr 2; omega

lemma scaledTuple_second_valuation (m : ℕ) {j : ℕ} (hj : 0 < j) :
    padicValNat 7 (scaledTuple m j 1) = m - j := by
  have hy : (y j).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (coordinates_ne_zero hj).2.1
  change padicValNat 7 (7 ^ (m - j) * (2 * (y j).natAbs)) = m - j
  rw [padicValNat.mul (by positivity) (mul_ne_zero (by decide) hy),
    padicValNat.prime_pow,
    padicValNat.mul (by decide) hy,
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 2),
    padicValNat.eq_zero_of_not_dvd (y_not_dvd_seven hj)]
  omega

end Erdos322.QuarticFamily

namespace Erdos322

/-- An explicit logarithmic lower bound along a fixed prime-power sequence. -/
theorem quartic_representationCount_lower (m : ℕ) :
    m ≤ representationCount 4 (3 * 7 ^ (4 * m)) := by
  let a (i : Fin m) := QuarticFamily.scaledTuple m (i.val + 1)
  apply representationCount_ge_of_injective (by decide : (4 : ℕ) ≠ 0) a
  · intro i j
    exact QuarticFamily.scaledTuple_positive m (Nat.succ_pos _) j
  · intro i
    exact QuarticFamily.scaledTuple_sum (by omega : i.val + 1 ≤ m)
  · intro i j hij
    have h := congrArg (padicValNat 7) (congrFun hij 1)
    change padicValNat 7 (QuarticFamily.scaledTuple m (i.val + 1) 1) =
      padicValNat 7 (QuarticFamily.scaledTuple m (j.val + 1) 1) at h
    rw [QuarticFamily.scaledTuple_second_valuation m (Nat.succ_pos _),
      QuarticFamily.scaledTuple_second_valuation m (Nat.succ_pos _)] at h
    apply Fin.ext
    omega

/-- Quartic representation counts tend to infinity along this sequence. This does
not assert a positive-power rate relative to the represented integers. -/
theorem quartic_count_tendsto :
    Filter.Tendsto (fun m : ℕ ↦ representationCount 4 (3 * 7 ^ (4 * m)))
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono quartic_representationCount_lower Filter.tendsto_id

/-- Every fixed constant is exceeded by the quartic count at infinitely many integers. -/
theorem quartic_count_exceeds_constant (B : ℕ) :
    {n : ℕ | B < representationCount 4 n}.Infinite := by
  apply Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ 3 * 7 ^ (4 * (B + t + 1)))
  · intro i j hij
    have hp : 7 ^ (4 * (B + i + 1)) = 7 ^ (4 * (B + j + 1)) :=
      Nat.mul_left_cancel (by decide : 0 < 3) hij
    have he := Nat.pow_right_injective (by decide : 2 ≤ 7) hp
    omega
  · intro t
    have h := quartic_representationCount_lower (B + t + 1)
    exact lt_of_lt_of_le (by omega) h

/-- The index lower bound just proved is eventually smaller than every positive
power of the represented integer. This is not an upper bound for the actual count. -/
theorem quartic_family_index_subpower (c : ℝ) (hc : 0 < c) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) < ((3 * 7 ^ (4 * m) : ℕ) : ℝ) ^ c := by
  have hr : 1 < (7 : ℝ) ^ (4 * c) :=
    Real.one_lt_rpow (by norm_num) (mul_pos (by norm_num) hc)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have hevent := hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hevent] with m hm
  simp only [pow_one] at hm
  have hindex : (m : ℝ) < ((7 : ℝ) ^ (4 * c)) ^ m :=
    (div_lt_one (pow_pos (lt_trans zero_lt_one hr) m)).mp hm
  have heq : ((7 : ℝ) ^ (4 * c)) ^ m = ((7 : ℝ) ^ (4 * m : ℕ)) ^ c := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 7),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 7)]
    congr 1
    push_cast
    ring
  rw [heq] at hindex
  refine hindex.trans_le (Real.rpow_le_rpow (by positivity) ?_ hc.le)
  push_cast
  nlinarith [show (0 : ℝ) ≤ 7 ^ (4 * m) by positivity]

end Erdos322
