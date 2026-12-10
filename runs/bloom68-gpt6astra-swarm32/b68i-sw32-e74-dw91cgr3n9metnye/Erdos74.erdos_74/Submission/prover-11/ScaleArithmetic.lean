import FormalConjecturesUtil

/-! Numerical scales for the finite parity-signature argument. -/

namespace Erdos74

/-- The number of allowed signature edges at a scale. -/
def parityBudget (i : ℕ) : ℕ := 2 ^ i

/-- The short-cycle length tested at a scale. -/
def parityLength (i : ℕ) : ℕ := 2 ^ 20 * (parityBudget i) ^ 2

/-- The separation length used to interpolate the ports of a sparse signature. -/
def potentialLength (i : ℕ) : ℕ := 1024 * parityBudget i

/-- A coarse upper bound for the size of a parity-branching certificate. -/
def parityWitnessBound (d : ℕ) : ℕ := (2 ^ 21 * d ^ 2) ^ (d + 1)

lemma parityBudget_pos (i : ℕ) : 0 < parityBudget i := by
  exact Nat.pow_pos (by norm_num)

lemma parityBudget_zero : parityBudget 0 = 1 := rfl

lemma parityBudget_succ (i : ℕ) : parityBudget (i + 1) = 2 * parityBudget i := by
  simp [parityBudget, pow_succ, Nat.mul_comm]

lemma potentialLength_pos (i : ℕ) : 0 < potentialLength i := by
  exact Nat.mul_pos (by norm_num) (parityBudget_pos i)

lemma parityLength_pos (i : ℕ) : 0 < parityLength i := by
  exact Nat.mul_pos (by norm_num) (Nat.pow_pos (parityBudget_pos i))

lemma sparse_size_at_scale {i t : ℕ}
    (ht : t < parityBudget i + parityBudget (i + 1)) :
    t < 3 * parityBudget i := by
  rw [parityBudget_succ] at ht
  omega

/-- This also allows one extra edge per compressed transition. -/
lemma sparse_walk_length_lt_scale {i t : ℕ} (ht : t ≤ 3 * parityBudget i) :
    4 * t * (potentialLength i + 1) < parityLength i := by
  have hd := parityBudget_pos i
  unfold potentialLength parityLength
  norm_num
  have hh : 4 * t * (1024 * parityBudget i + 1) ≤
      4 * (3 * parityBudget i) * (1024 * parityBudget i + 1) := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
  nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ parityBudget i by omega)]

lemma parityLength_large (n : ℕ) : n < parityLength n := by
  have hn : n < parityBudget n := Nat.lt_two_pow_self
  have hp := parityBudget_pos n
  unfold parityLength
  norm_num
  nlinarith

lemma inverse_potentialLength_eq (i : ℕ) :
    (1 : ℝ) / (potentialLength i : ℝ) = (1 / 1024 : ℝ) * (1 / 2 : ℝ) ^ i := by
  simp [potentialLength, parityBudget, div_mul_eq_div_div]
  ring

lemma sum_inverse_potentialLength (N : ℕ) :
    (∑ i ∈ Finset.range N, (1 : ℝ) / (potentialLength i : ℝ)) =
      (1 / 512 : ℝ) * (1 - (1 / 2 : ℝ) ^ N) := by
  simp_rw [inverse_potentialLength_eq]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  ring

lemma sum_inverse_potentialLength_lt (N : ℕ) :
    (∑ i ∈ Finset.range N, (1 : ℝ) / (potentialLength i : ℝ)) < (1 : ℝ) / 512 := by
  rw [sum_inverse_potentialLength]
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ N := pow_pos (by norm_num) _
  linarith

lemma sum_fin_inverse_potentialLength_lt (N : ℕ) :
    (∑ i : Fin N, (1 : ℝ) / (potentialLength i.val : ℝ)) < (1 : ℝ) / 512 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (1 : ℝ) / (potentialLength i : ℝ)) N]
  exact sum_inverse_potentialLength_lt N

lemma sum_powers_le_succ_pow (L d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), L ^ j) ≤ (L + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ]
      calc
        (∑ j ∈ Finset.range (d + 1), L ^ j) + L ^ (d + 1) ≤
            (L + 1) ^ d + L * (L + 1) ^ d := by
          apply Nat.add_le_add ih
          rw [pow_succ, Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ L) d)
        _ = (L + 1) ^ (d + 1) := by ring

lemma sum_positive_powers_le (L d : ℕ) :
    (∑ j ∈ Finset.range d, L ^ (j + 1)) ≤ (L + 1) ^ d := by
  have h := sum_powers_le_succ_pow L d
  rw [Finset.sum_range_succ'] at h
  simpa using (Nat.le_add_right (∑ j ∈ Finset.range d, L ^ (j + 1)) (L ^ 0)).trans h

lemma parity_branching_size_le (i : ℕ) :
    (∑ j ∈ Finset.range (parityBudget i), (parityLength i) ^ (j + 1)) ≤
      parityWitnessBound (parityBudget i) := by
  have hd := parityBudget_pos i
  have hL : parityLength i + 1 ≤ 2 ^ 21 * (parityBudget i) ^ 2 := by
    unfold parityLength
    norm_num
    nlinarith
  exact (sum_positive_powers_le _ _).trans
    ((Nat.pow_le_pow_left hL _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _)))

lemma parityWitnessBound_mono : Monotone parityWitnessBound := by
  intro a b hab
  by_cases hb : b = 0
  · subst b
    have : a = 0 := by omega
    subst a
    rfl
  have hbase : 2 ^ 21 * a ^ 2 ≤ 2 ^ 21 * b ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2)
  exact (Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_right hab 1))

lemma parityWitnessBound_ge (d : ℕ) : d ≤ parityWitnessBound d := by
  by_cases hd : d = 0
  · subst d
    simp [parityWitnessBound]
  have hbase : d ≤ 2 ^ 21 * d ^ 2 := by
    norm_num
    nlinarith
  unfold parityWitnessBound
  exact hbase.trans (by
    simpa using (Nat.pow_le_pow_right (by positivity : 0 < 2 ^ 21 * d ^ 2)
      (show 1 ≤ d + 1 by omega)))

lemma twice_parity_branching_size_le (i : ℕ) :
    2 * (∑ j ∈ Finset.range (parityBudget i), (parityLength i) ^ (j + 1)) ≤
      parityWitnessBound (parityBudget i) := by
  have hd := parityBudget_pos i
  have hL : parityLength i + 1 ≤ 2 ^ 21 * (parityBudget i) ^ 2 := by
    unfold parityLength
    norm_num
    nlinarith
  have hb : 2 ≤ 2 ^ 21 * (parityBudget i) ^ 2 := by
    norm_num
    nlinarith
  calc
    2 * (∑ j ∈ Finset.range (parityBudget i), (parityLength i) ^ (j + 1)) ≤
        2 * (2 ^ 21 * (parityBudget i) ^ 2) ^ parityBudget i :=
      Nat.mul_le_mul_left _ ((sum_positive_powers_le _ _).trans
        (Nat.pow_le_pow_left hL _))
    _ ≤ (2 ^ 21 * (parityBudget i) ^ 2) *
        (2 ^ 21 * (parityBudget i) ^ 2) ^ parityBudget i :=
      Nat.mul_le_mul_right _ hb
    _ = parityWitnessBound (parityBudget i) := by
      simp [parityWitnessBound, pow_succ, Nat.mul_comm]

lemma parityWitnessBound_tendsto :
    Filter.Tendsto parityWitnessBound Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono parityWitnessBound_ge Filter.tendsto_id

end Erdos74

