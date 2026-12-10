import Submission.QuarticPrimitive
import Submission.DivisorGrowth
import Submission.GrowthCriterion

/-!
# Primitive quartic counts and the exact growth question

The divisor decomposition and the subpower divisor bound show that primitive
and unrestricted quartic counts have a positive-power spike simultaneously.
The primitive count is zero at targets divisible by five. These reductions do
not assert a subpower bound or a positive-power spike for either count.
-/

namespace Erdos322

/-- Subpower bounds for all quartic representations are equivalent to the
same bounds for primitive representations. -/
theorem quartic_subpower_iff_primitive_subpower :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (quarticRepresentationCount n : ℝ) ≤ C * (n : ℝ) ^ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (primitiveCount n : ℝ) ≤ C * (n : ℝ) ^ ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    refine ⟨C, hC, fun n hn => ?_⟩
    have hle : (primitiveCount n : ℝ) ≤ quarticRepresentationCount n := by
      exact_mod_cast primitiveCount_le_quarticRepresentationCount n
    exact hle.trans (hbound n hn)
  · intro h ε hε
    obtain ⟨C₁, hC₁, hprim⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨C₂, hC₂, hdiv⟩ :=
      GrowthCriterion.divisor_card_le_const_mul_rpow (ε / 2) (half_pos hε)
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
    intro n hn
    have hnpos : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    let s := n.divisors.filter (fun d => d ^ 4 ∣ n)
    have hterm (d : ℕ) (hd : d ∈ s) :
        (primitiveCount (n / d ^ 4) : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) := by
      have hd' := Finset.mem_filter.mp hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd'.1
      have hquot : 1 ≤ n / d ^ 4 := Nat.succ_le_of_lt
        (Nat.div_pos (Nat.le_of_dvd hnpos hd'.2) (pow_pos hdpos 4))
      calc
        (primitiveCount (n / d ^ 4) : ℝ) ≤ C₁ * (n / d ^ 4 : ℕ) ^ (ε / 2) :=
          hprim _ hquot
        _ ≤ C₁ * (n : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Nat.div_le_self n (d ^ 4)) (half_pos hε).le) hC₁.le
    have hcard : (s.card : ℝ) ≤ n.divisors.card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun d => d ^ 4 ∣ n) n.divisors)
    have hpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hnR, add_halves]
    calc
      (quarticRepresentationCount n : ℝ) =
          ∑ d ∈ s, (primitiveCount (n / d ^ 4) : ℝ) := by
        rw [quarticRepresentationCount_eq_sum_primitiveCount hnpos]
        push_cast
        rfl
      _ ≤ (s.card : ℝ) * (C₁ * (n : ℝ) ^ (ε / 2)) := by
        simpa only [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul s (fun d => (primitiveCount (n / d ^ 4) : ℝ))
            (C₁ * (n : ℝ) ^ (ε / 2)) hterm
      _ ≤ (n.divisors.card : ℝ) * (C₁ * (n : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (C₂ * (n : ℝ) ^ (ε / 2)) * (C₁ * (n : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_right (hdiv n hn) (by positivity)
      _ = (C₁ * C₂) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
      _ = (C₁ * C₂) * (n : ℝ) ^ ε := by rw [hpow]

/-- Common-divisor scaling neither creates nor removes the existence of a
fixed positive-power spike. The exponent on the two sides need not be equal. -/
theorem quartic_power_spike_iff_primitive_power_spike :
    (∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < quarticRepresentationCount n}.Infinite) ↔
    (∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < primitiveCount n}.Infinite) := by
  have h :=
    (GrowthCriterion.not_exists_infinite_rpow_lt_iff_forall_le_const_mul_rpow
      quarticRepresentationCount).trans
      (quartic_subpower_iff_primitive_subpower.trans
        (GrowthCriterion.not_exists_infinite_rpow_lt_iff_forall_le_const_mul_rpow
          primitiveCount).symm)
  simpa only [not_not] using not_congr h

private theorem fourth_mod_five_le_one (x : ℕ) : x ^ 4 % 5 ≤ 1 := by
  have hx : x % 5 < 5 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  interval_cases h : x % 5 <;> norm_num

/-- Zero modulo five forces all four bases to be zero modulo five. -/
theorem five_dvd_of_five_dvd_quartic_sum (a : Fin 4 → ℕ)
    (h : 5 ∣ ∑ i, (a i) ^ 4) : ∀ i, 5 ∣ a i := by
  have hsle : (∑ i, (a i) ^ 4 % 5) ≤ 4 := by
    calc
      (∑ i, (a i) ^ 4 % 5) ≤ ∑ _i : Fin 4, (1 : ℕ) :=
        Finset.sum_le_sum (fun i _ => fourth_mod_five_le_one (a i))
      _ = 4 := by simp
  have hs := Nat.mod_eq_zero_of_dvd h
  rw [Finset.sum_nat_mod, Nat.mod_eq_of_lt (by omega : (∑ i, (a i) ^ 4 % 5) < 5)] at hs
  intro i
  apply (by decide : Nat.Prime 5).dvd_of_dvd_pow (n := 4)
  apply Nat.dvd_of_mod_eq_zero
  have hi : (a i) ^ 4 % 5 ≤ ∑ j, (a j) ^ 4 % 5 :=
    Finset.single_le_sum (f := fun j : Fin 4 => (a j) ^ 4 % 5)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- A primitive quartic representation has a target not divisible by five. -/
theorem primitiveCount_eq_zero_of_five_dvd {n : ℕ} (hn : 5 ∣ n) :
    primitiveCount n = 0 := by
  change ((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter fun a =>
    (∀ i, 0 < (a i : ℕ)) ∧ (∑ i, (a i : ℕ) ^ 4 = n) ∧
      Finset.univ.gcd (fun i => (a i : ℕ)) = 1).card = 0
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro a _ ha
  have hd : ∀ i, 5 ∣ (a i : ℕ) := five_dvd_of_five_dvd_quartic_sum
    (fun i => (a i : ℕ)) (by rw [ha.2.1]; exact hn)
  have hg : 5 ∣ Finset.univ.gcd (fun i => (a i : ℕ)) :=
    Finset.dvd_gcd_iff.mpr (fun i _ => hd i)
  rw [ha.2.2] at hg
  norm_num at hg

/-- In the primitive reduction it suffices to consider positive targets that
are units modulo five. The right side is a sufficient and necessary upper
bound, not an upper bound established by this theorem. -/
theorem quartic_subpower_iff_primitive_unit_subpower :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (quarticRepresentationCount n : ℝ) ≤ C * (n : ℝ) ^ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ¬ 5 ∣ n →
      (primitiveCount n : ℝ) ≤ C * (n : ℝ) ^ ε) := by
  rw [quartic_subpower_iff_primitive_subpower]
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    exact ⟨C, hC, fun n hn _ => hbound n hn⟩
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    refine ⟨C, hC, fun n hn => ?_⟩
    by_cases h5 : 5 ∣ n
    · rw [primitiveCount_eq_zero_of_five_dvd h5, Nat.cast_zero]
      positivity
    · exact hbound n hn h5

/-- Exact positive-power formulation of the primitive, five-adic-unit
reduction. Neither side is asserted to hold. -/
theorem quartic_power_spike_iff_primitive_unit_power_spike :
    (∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < quarticRepresentationCount n}.Infinite) ↔
    (∃ c > (0 : ℝ),
      {n : ℕ | ¬ 5 ∣ n ∧ (n : ℝ) ^ c < primitiveCount n}.Infinite) := by
  rw [quartic_power_spike_iff_primitive_power_spike]
  have hset (c : ℝ) :
      {n : ℕ | (n : ℝ) ^ c < primitiveCount n} =
        {n : ℕ | ¬ 5 ∣ n ∧ (n : ℝ) ^ c < primitiveCount n} := by
    ext n
    constructor
    · intro hn
      refine ⟨?_, hn⟩
      intro h5
      have hz := primitiveCount_eq_zero_of_five_dvd h5
      change (n : ℝ) ^ c < (primitiveCount n : ℝ) at hn
      rw [hz, Nat.cast_zero] at hn
      exact (not_lt_of_ge (Real.rpow_nonneg (Nat.cast_nonneg n) c)) hn
    · exact fun hn => hn.2
  simp only [hset]

end Erdos322
