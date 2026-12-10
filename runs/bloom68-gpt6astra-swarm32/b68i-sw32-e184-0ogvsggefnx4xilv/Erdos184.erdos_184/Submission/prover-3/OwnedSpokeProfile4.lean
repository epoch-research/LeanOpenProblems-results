import Submission.DegreeGapProfile4

/-!
# Quartic profiles of actual selected owned-spoke packets

Only original bin packet mass and pointwise domination of the actual residual
are assumed.  Pools may overlap, packet sizes may be arbitrary (including zero),
and no degree cap on a selected terminal is required.  These are arithmetic
support lemmas, not graph-decomposition or sampling existence assertions.
-/

namespace OwnedSpokeProfile4

open scoped BigOperators

/-- Quartic bit-length profiles are monotone under pointwise degree domination. -/
theorem profile_mono {U : Type*} (us : Finset U) (b c : U → ℕ)
    (h : ∀ u ∈ us, b u ≤ c u) :
    (∑ u ∈ us, (Nat.size (b u) : ℝ) ^ 4) ≤
      ∑ u ∈ us, (Nat.size (c u) : ℝ) ^ 4 := by
  apply Finset.sum_le_sum
  intro u hu
  exact_mod_cast Nat.pow_le_pow_left (Nat.size_le_size (h u hu)) 4

/-- Every dominated union costs at most 64 times the sum of its packet profiles. -/
theorem dominated_union_profile {J U : Type*}
    (js : Finset J) (us : Finset U) (b : J → U → ℕ) (d : U → ℕ)
    (hd : ∀ u ∈ us, d u ≤ ∑ j ∈ js, b j u) :
    (∑ u ∈ us, (Nat.size (d u) : ℝ) ^ 4) ≤
      64 * ∑ j ∈ js, ∑ u ∈ us, (Nat.size (b j u) : ℝ) ^ 4 := by
  refine (profile_mono us d (fun u => ∑ j ∈ js, b j u) hd).trans ?_
  calc
    _ ≤ ∑ u ∈ us, 64 * ∑ j ∈ js, (Nat.size (b j u) : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro u hu
      exact DegreeGapProfile4.real_size_sum_fourth_le_all js (fun j => b j u)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- A selected packet is paid by its large mass or one bounded pool charge. -/
theorem selected_packet_charge {L b : ℕ} (hL : 3 ≤ L)
    (P : Prop) [Decidable P] :
    (Nat.size (if P then b else 0) : ℝ) ^ 4 ≤
      ((2 * L + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (2 * L) * b +
        (if P then ((2 * L + 1 : ℕ) : ℝ) ^ 4 else 0) := by
  by_cases hP : P
  · simp only [if_pos hP]
    by_cases hb : 2 ^ (2 * L) ≤ b
    · exact (DegreeGapProfile4.size_fourth_le_threshold_mul hL (Or.inr hb)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hs : Nat.size b ≤ 2 * L + 1 := by
        have hsmall : b < 2 ^ (2 * L) := by omega
        have := Nat.size_le.mpr hsmall
        omega
      have hfourth : (Nat.size b : ℝ) ^ 4 ≤ ((2 * L + 1 : ℕ) : ℝ) ^ 4 := by
        exact_mod_cast Nat.pow_le_pow_left hs 4
      have hp : 0 ≤ ((2 * L + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (2 * L) * b := by
        positivity
      linarith
  · simp only [if_neg hP, Nat.size_zero, Nat.cast_zero, zero_pow (by decide : 4 ≠ 0),
      add_zero]
    positivity

open Classical in
/-- Actual selected-bank quartic profile for arbitrary exponents at least three. -/
theorem selected_packet_profile {J U : Type*}
    (js : Finset J) (us : Finset U) (L a : J → ℕ) (b : J → U → ℕ)
    (pool : J → Finset U) (d : U → ℕ)
    (hL : ∀ j ∈ js, 3 ≤ L j)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * 2 ^ L j)
    (hd : ∀ u ∈ us, d u ≤ ∑ j ∈ js, if u ∈ pool j then b j u else 0) :
    (∑ u ∈ us, (Nat.size (d u) : ℝ) ^ 4) ≤
      64 * ∑ j ∈ js, (a j : ℝ) *
        (((2 * L j + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ L j) +
      64 * ∑ j ∈ js, ((pool j).card : ℝ) * ((2 * L j + 1 : ℕ) : ℝ) ^ 4 := by
  classical
  have h := dominated_union_profile js us
    (fun j u => if u ∈ pool j then b j u else 0) d hd
  refine h.trans ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 64)
  apply Finset.sum_le_sum
  intro j hj
  have hm : ∑ u ∈ us, (b j u : ℝ) ≤ (a j : ℝ) * (2 : ℝ) ^ L j := by
    exact_mod_cast hmass j hj
  have hc : ((us ∩ pool j).card : ℝ) ≤ ((pool j).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := us) (s₂ := pool j))
  calc
    _ ≤ ∑ u ∈ us,
        (((2 * L j + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (2 * L j) * b j u +
        (if u ∈ pool j then ((2 * L j + 1 : ℕ) : ℝ) ^ 4 else 0)) := by
      apply Finset.sum_le_sum
      intro u hu
      exact selected_packet_charge (hL j hj) (u ∈ pool j)
    _ = (((2 * L j + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (2 * L j)) *
        (∑ u ∈ us, (b j u : ℝ)) +
        ((us ∩ pool j).card : ℝ) * ((2 * L j + 1 : ℕ) : ℝ) ^ 4 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem]
      simp [nsmul_eq_mul]
    _ ≤ (((2 * L j + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (2 * L j)) *
        ((a j : ℝ) * (2 : ℝ) ^ L j) +
        ((pool j).card : ℝ) * ((2 * L j + 1 : ℕ) : ℝ) ^ 4 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = _ := by rw [two_mul, pow_add]; field_simp

/-- The concrete quartic coefficient is uniformly bounded, including shifted indices. -/
theorem scale_coefficient_le (j : ℕ) :
    ((2 * DegreeGapProfile.scaleIndex j + 1 : ℕ) : ℝ) ^ 4 /
      DegreeGapProfile.degreeScale j ≤ (6561 / 16 : ℝ) :=
  DegreeGapProfile4.scale_coefficient j

open Classical in
/-- Linear actual selected-bank profile at any assigned concrete degree scales. -/
theorem selected_scale_packet_profile {J U : Type*}
    (js : Finset J) (us : Finset U) (index a : J → ℕ) (b : J → U → ℕ)
    (pool : J → Finset U) (d : U → ℕ)
    (hmass : ∀ j ∈ js,
      ∑ u ∈ us, b j u ≤ a j * DegreeGapProfile.degreeScale (index j))
    (hd : ∀ u ∈ us, d u ≤ ∑ j ∈ js, if u ∈ pool j then b j u else 0) :
    (∑ u ∈ us, (Nat.size (d u) : ℝ) ^ 4) ≤
      (26244 : ℝ) * (∑ j ∈ js, (a j : ℝ)) +
      64 * ∑ j ∈ js, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 := by
  classical
  have h := selected_packet_profile js us
    (fun j => DegreeGapProfile.scaleIndex (index j)) a b pool d
    (fun j _ => by have := DegreeGapProfile.scaleIndex_ge_four (index j); omega) hmass hd
  refine h.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ 64 * ∑ j ∈ js, (a j : ℝ) * (6561 / 16 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 64)
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (a j))
      simpa only [DegreeGapProfile.degreeScale, Nat.cast_pow, Nat.cast_ofNat] using
        scale_coefficient_le (index j)
    _ = _ := by rw [← Finset.sum_mul]; ring

open Classical in
/-- Incoming incidence mass is bounded by owned-neighbor mass, without a terminal degree cap. -/
theorem incidence_mass_le {W U : Type*}
    (owners : Finset W) (us : Finset U) (N : W → Finset U) :
    (∑ v ∈ us, (owners.filter (fun u => v ∈ N u)).card) ≤
      ∑ u ∈ owners, (N u).card := by
  classical
  calc
    _ = ∑ u ∈ owners, (us.filter (fun v => v ∈ N u)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.card_le_card
      intro v hv
      exact (Finset.mem_filter.mp hv).2

open Classical in
/-- An incidence system satisfies the selected profile using only owner degree caps. -/
theorem selected_incidence_profile {J W U : Type*}
    (js : Finset J) (us : Finset U) (index : J → ℕ)
    (owners : J → Finset W) (N : W → Finset U)
    (pool : J → Finset U) (d : U → ℕ)
    (hcap : ∀ j ∈ js, ∀ u ∈ owners j,
      (N u).card ≤ DegreeGapProfile.degreeScale (index j))
    (hd : ∀ v ∈ us, d v ≤ ∑ j ∈ js,
      if v ∈ pool j then ((owners j).filter (fun u => v ∈ N u)).card else 0) :
    (∑ v ∈ us, (Nat.size (d v) : ℝ) ^ 4) ≤
      (26244 : ℝ) * (∑ j ∈ js, ((owners j).card : ℝ)) +
      64 * ∑ j ∈ js, ((pool j).card : ℝ) *
        ((2 * DegreeGapProfile.scaleIndex (index j) + 1 : ℕ) : ℝ) ^ 4 := by
  classical
  apply selected_scale_packet_profile js us index (fun j => (owners j).card)
    (fun j v => ((owners j).filter (fun u => v ∈ N u)).card) pool d _ hd
  intro j hj
  calc
    _ ≤ ∑ u ∈ owners j, (N u).card := incidence_mass_le _ _ _
    _ ≤ ∑ _u ∈ owners j, DegreeGapProfile.degreeScale (index j) :=
      Finset.sum_le_sum (fun u hu => hcap j hj u hu)
    _ = _ := by simp [Nat.mul_comm]

/-- A dominated residual inherits the exponent-index threshold profile. -/
theorem dominated_threshold_packet_profile {J U : Type*}
    (js : Finset J) (us : Finset U) (L a : J → ℕ) (b : J → U → ℕ) (d : U → ℕ)
    (hL : ∀ j ∈ js, 3 ≤ L j)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ 2 ^ (2 * L j) ≤ b j u)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * 2 ^ L j)
    (hd : ∀ u ∈ us, d u ≤ ∑ j ∈ js, b j u) :
    (∑ u ∈ us, (Nat.size (d u) : ℝ) ^ 4) ≤
      2 * ∑ j ∈ js, (a j : ℝ) *
        (((2 * L j + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ L j) :=
  (profile_mono us d (fun u => ∑ j ∈ js, b j u) hd).trans
    (DegreeGapProfile4.threshold_packet_profile js us L a b hL hthreshold hmass)

/-- A dominated thresholded residual has a uniform linear quartic profile. -/
theorem dominated_scale_packet_profile {J U : Type*}
    (js : Finset J) (us : Finset U) (index a : J → ℕ) (b : J → U → ℕ) (d : U → ℕ)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ DegreeGapProfile.degreeScale (index j) ^ 2 ≤ b j u)
    (hmass : ∀ j ∈ js,
      ∑ u ∈ us, b j u ≤ a j * DegreeGapProfile.degreeScale (index j))
    (hd : ∀ u ∈ us, d u ≤ ∑ j ∈ js, b j u) :
    (∑ u ∈ us, (Nat.size (d u) : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * ∑ j ∈ js, (a j : ℝ) :=
  (profile_mono us d (fun u => ∑ j ∈ js, b j u) hd).trans
    (DegreeGapProfile4.scale_packet_profile js us index a b hthreshold hmass)

end OwnedSpokeProfile4
