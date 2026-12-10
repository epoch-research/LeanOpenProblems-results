import Submission.Partial

/-!
# Logarithmic growth of the critical representation count

This is an independent extension of the verified partial result in
`Submission.Partial`; it does not import the specification or its unresolved
theorems. In particular, logarithmic growth does **not** settle the positive-power
growth assertion of Erdős problem 322.

Write `b = k^k + 1`. Retaining the height in the modular pigeonhole argument gives
`M < representationCount k n` with `n ≤ k * (b^(k*J+1))^k`, where
`J = (k+1)*b^(k-1)*M`. Thus, with the explicit natural constant
`C = k*k*(k+1)*b^(k-1) + k + 1`, we have `n ≤ b^(C*(M+1))`.
The logarithmic coefficient used below is `A = 1 / (2*C*Real.log b)`.
-/

namespace Erdos322Aux

/-- The modular pigeonhole criterion, now retaining the output-height bound. -/
theorem exists_large_count_bounded_of_modular_family {k q M : ℕ}
    (hk : k ≠ 0) (hq : 0 < q)
    {α : Type*} [Fintype α] (a : α → Fin k → ℕ)
    (hpos : ∀ u i, 0 < a u i) (hbound : ∀ u i, a u i ≤ q)
    (hmod : ∀ u, q ∣ ∑ i, a u i ^ k) (hinj : Function.Injective a)
    (hcard : (k * q ^ (k - 1) + 1) * M < Fintype.card α) :
    ∃ n, n ≤ k * q ^ k ∧ M < representationCount k n := by
  classical
  let f (u : α) := (∑ i, a u i ^ k) / q
  have hqpow : q ^ k = q ^ (k - 1) * q := by
    rw [← pow_succ]
    congr 1
    omega
  have hf (u : α) : f u ≤ k * q ^ (k - 1) := by
    have hs : ∑ i, a u i ^ k ≤ k * q ^ k := by
      calc
        ∑ i, a u i ^ k ≤ ∑ _i : Fin k, q ^ k := by
          exact Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (hbound u i) k
        _ = k * q ^ k := by simp
    have := Nat.div_le_div_right (c := q) hs
    simpa [f, hqpow, ← mul_assoc, Nat.mul_div_cancel _ hq] using this
  obtain ⟨t, htmem, ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset α))
    (t := Finset.range (k * q ^ (k - 1) + 1)) (f := f)
    (by intro u _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf u)))
    (by simpa using hcard)
  refine ⟨q * t, ?_, ht.trans_le ?_⟩
  · have htbound : t ≤ k * q ^ (k - 1) := by
      have := Finset.mem_range.mp htmem
      omega
    calc
      q * t ≤ q * (k * q ^ (k - 1)) := Nat.mul_le_mul_left _ htbound
      _ = k * q ^ k := by rw [hqpow]; ring
  · have h := count_ge_of_family (n := q * t) hk
      (fun u : {u : α // f u = t} ↦ a u.val)
      (fun u i ↦ hpos u.val i) (fun u ↦ ?_)
      (fun u v huv ↦ Subtype.ext (hinj huv))
    · simpa [Fintype.card_subtype] using h
    · exact (Nat.mul_div_cancel' (hmod u.val)).symm.trans
        (congrArg (fun z ↦ q * z) u.property)

/-- The layered construction with the exact original value of `J` and its height. -/
theorem large_count_bounded_add_two (d M : ℕ) :
    ∃ n, n ≤ (d + 2) *
        (base (d + 2) ^ ((d + 2) * ((d + 3) * base (d + 2) ^ (d + 1) * M) + 1)) ^
          (d + 2) ∧
      M < representationCount (d + 2) n := by
  let b := base (d + 2)
  let J := (d + 3) * b ^ (d + 1) * M
  obtain ⟨a, hinj, hbound, hmod⟩ := layered_family d J
  apply exists_large_count_bounded_of_modular_family
    (k := d + 2) (q := b ^ ((d + 2) * J + 1)) (by omega) (pow_pos (base_pos _) _)
    a (fun u i ↦ (hbound u i).1) (fun u i ↦ (hbound u i).2) hmod hinj
  rw [layer_card]
  have hpow : (b ^ ((d + 2) * J + 1)) ^ (d + 2 - 1) =
      b ^ ((d + 1) * (d + 2) * J) * b ^ (d + 1) := by
    rw [show d + 2 - 1 = d + 1 by omega, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow]
  let H := b ^ ((d + 1) * (d + 2) * J)
  have hH : 0 < H := pow_pos (base_pos _) _
  have hB : 0 < b ^ (d + 1) := pow_pos (base_pos _) _
  change ((d + 2) * (H * b ^ (d + 1)) + 1) * M < (J + 1) * H
  calc
    ((d + 2) * (H * b ^ (d + 1)) + 1) * M ≤
        ((d + 3) * (H * b ^ (d + 1))) * M := by
      apply Nat.mul_le_mul_right M
      have := Nat.mul_pos hH hB
      nlinarith
    _ = J * H := by dsimp [J]; ring
    _ < (J + 1) * H := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self J) hH

/-- For every `k ≥ 2`, the threshold `M` is exceeded below the explicit height
`k * (b^(k*J+1))^k`, with `b = k^k+1` and `J = (k+1)*b^(k-1)*M`. -/
theorem representationCount_large_bounded (k : ℕ) (hk : 2 ≤ k) (M : ℕ) :
    ∃ n, n ≤ k * (base k ^ (k * ((k + 1) * base k ^ (k - 1) * M) + 1)) ^ k ∧
      M < representationCount k n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hk' : k = d + 2 := by omega
  rw [hk']
  simpa only [show d + 2 + 1 = d + 3 by omega, show d + 2 - 1 = d + 1 by omega]
    using large_count_bounded_add_two d M

/-- An explicit natural coefficient for an exponential output-height bound. -/
def heightExponent (k : ℕ) : ℕ :=
  k * k * (k + 1) * base k ^ (k - 1) + k + 1

lemma heightExponent_pos (k : ℕ) : 0 < heightExponent k := by
  unfold heightExponent
  omega

/-- Absorb the prefactor `k` and every exponent constant into `C*(M+1)`. -/
lemma construction_height_le (k : ℕ) (hk : 2 ≤ k) (M : ℕ) :
    k * (base k ^ (k * ((k + 1) * base k ^ (k - 1) * M) + 1)) ^ k ≤
      base k ^ (heightExponent k * (M + 1)) := by
  have hkb : k ≤ base k := (self_lt_base (by omega : k ≠ 0)).le
  let D := k * k * (k + 1) * base k ^ (k - 1)
  have he : 1 + (k * ((k + 1) * base k ^ (k - 1) * M) + 1) * k ≤
      heightExponent k * (M + 1) := by
    calc
      1 + (k * ((k + 1) * base k ^ (k - 1) * M) + 1) * k =
          D * M + k + 1 := by dsimp [D]; ring
      _ ≤ (D + k + 1) * (M + 1) := by nlinarith
      _ = heightExponent k * (M + 1) := rfl
  calc
    k * (base k ^ (k * ((k + 1) * base k ^ (k - 1) * M) + 1)) ^ k ≤
        base k * (base k ^ (k * ((k + 1) * base k ^ (k - 1) * M) + 1)) ^ k :=
      Nat.mul_le_mul_right _ hkb
    _ = base k ^ (1 + (k * ((k + 1) * base k ^ (k - 1) * M) + 1) * k) := by
      rw [← pow_mul, pow_add, pow_one]
    _ ≤ base k ^ (heightExponent k * (M + 1)) :=
      Nat.pow_le_pow_right (base_pos k) he

/-- Unbounded counts with a uniform, explicit exponential height bound in `M`. -/
theorem representationCount_large_exponential_height (k : ℕ) (hk : 2 ≤ k) (M : ℕ) :
    ∃ n, n ≤ base k ^ (heightExponent k * (M + 1)) ∧
      M < representationCount k n := by
  obtain ⟨n, hn, hc⟩ := representationCount_large_bounded k hk M
  exact ⟨n, hn.trans (construction_height_le k hk M), hc⟩

/-- The logarithm of the explicit modulus is positive for every exponent under study. -/
lemma log_base_pos (k : ℕ) (hk : 2 ≤ k) : 0 < Real.log (base k : ℝ) := by
  have hb : 1 < base k := by
    have := self_lt_base (by omega : k ≠ 0)
    omega
  exact Real.log_pos (by exact_mod_cast hb)

/-- An explicit positive coefficient for the logarithmic lower bound.
The factor `2` makes the final inequality strict, including at threshold zero. -/
noncomputable def logarithmicConstant (k : ℕ) : ℝ :=
  1 / (2 * ((heightExponent k : ℝ) * Real.log (base k : ℝ)))

lemma logarithmicConstant_pos (k : ℕ) (hk : 2 ≤ k) :
    0 < logarithmicConstant k := by
  have hC : 0 < (heightExponent k : ℝ) := by exact_mod_cast heightExponent_pos k
  have hb := log_base_pos k hk
  unfold logarithmicConstant
  positivity

/-- Take logarithms of the explicit natural height bound. The case `n = 0`
is handled separately, so no positivity of the output is silently assumed. -/
lemma log_le_of_exponential_height {k n M : ℕ} (hk : 2 ≤ k)
    (hn : n ≤ base k ^ (heightExponent k * (M + 1))) :
    Real.log (n : ℝ) ≤
      ((heightExponent k : ℝ) * Real.log (base k : ℝ)) * ((M : ℝ) + 1) := by
  by_cases hn0 : n = 0
  · subst n
    rw [Nat.cast_zero, Real.log_zero]
    have hC : 0 < (heightExponent k : ℝ) := by exact_mod_cast heightExponent_pos k
    have hb := log_base_pos k hk
    positivity
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    calc
      Real.log (n : ℝ) ≤ Real.log ((base k : ℝ) ^ (heightExponent k * (M + 1))) :=
        Real.log_le_log hnpos (by exact_mod_cast hn)
      _ = ((heightExponent k : ℝ) * Real.log (base k : ℝ)) * ((M : ℝ) + 1) := by
        rw [Real.log_pow]
        push_cast
        ring

/-- Every witness to the count and exponential-height bounds already satisfies
our strict logarithmic inequality. -/
lemma logarithmic_lt_of_exponential_height {k n M : ℕ} (hk : 2 ≤ k)
    (hn : n ≤ base k ^ (heightExponent k * (M + 1)))
    (hc : M < representationCount k n) :
    logarithmicConstant k * Real.log (n : ℝ) < (representationCount k n : ℝ) := by
  let D : ℝ := (heightExponent k : ℝ) * Real.log (base k : ℝ)
  have hD : 0 < D :=
    mul_pos (by exact_mod_cast heightExponent_pos k) (log_base_pos k hk)
  calc
    logarithmicConstant k * Real.log (n : ℝ) ≤
        logarithmicConstant k * (D * ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (log_le_of_exponential_height hk hn)
        (logarithmicConstant_pos k hk).le
    _ = ((M : ℝ) + 1) / 2 := by
      change (1 / (2 * D)) * (D * ((M : ℝ) + 1)) = _
      field_simp [ne_of_gt hD]
    _ < (M : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) M
      linarith
    _ ≤ (representationCount k n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hc

/-- Logarithmically large counts can simultaneously exceed any fixed threshold. -/
theorem representationCount_large_logarithmic (k : ℕ) (hk : 2 ≤ k) (M : ℕ) :
    ∃ n, M < representationCount k n ∧
      logarithmicConstant k * Real.log (n : ℝ) < (representationCount k n : ℝ) := by
  obtain ⟨n, hn, hc⟩ := representationCount_large_exponential_height k hk M
  exact ⟨n, hc, logarithmic_lt_of_exponential_height hk hn hc⟩

/-- Infinitely many distinct outputs satisfy the logarithmic bound with the
explicit coefficient `1 / (2 * heightExponent k * log (base k))`. -/
theorem representationCount_logarithmic_infinite (k : ℕ) (hk : 2 ≤ k) :
    {n : ℕ | logarithmicConstant k * Real.log (n : ℝ) <
      (representationCount k n : ℝ)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let B := ∑ i ∈ Finset.range (N + 1), representationCount k i
  obtain ⟨n, hn, hlog⟩ := representationCount_large_logarithmic k hk B
  refine ⟨n, hlog, ?_⟩
  by_contra h
  have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hle : representationCount k n ≤ B :=
    Finset.single_le_sum (f := representationCount k) (fun i _ ↦ Nat.zero_le _) hmem
  omega

/-- Verified logarithmic growth for every `k ≥ 2`. This is a partial result only:
it does not imply a positive-power lower bound in the output `n`. -/
theorem logarithmic_for_all_k_ge_two :
    ∀ k : ℕ, 2 ≤ k → ∃ A > (0 : ℝ),
      {n : ℕ | A * Real.log (n : ℝ) < (representationCount k n : ℝ)}.Infinite := by
  intro k hk
  exact ⟨logarithmicConstant k, logarithmicConstant_pos k hk,
    representationCount_logarithmic_infinite k hk⟩

end Erdos322Aux
