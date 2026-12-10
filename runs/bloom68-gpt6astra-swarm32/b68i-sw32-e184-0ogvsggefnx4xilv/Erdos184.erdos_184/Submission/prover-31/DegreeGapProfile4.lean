import Submission.DegreeGapProfile

/-!
# Quartic degree-gap packet profiles

Finite arithmetic for fourth powers of bit lengths.  The concrete scales are
exactly `DegreeGapProfile.scaleIndex` and `DegreeGapProfile.degreeScale`.
These lemmas assert no graph-decomposition or sampling existence theorem.
-/

namespace DegreeGapProfile4

open scoped BigOperators
open DegreeGapProfile (scaleIndex degreeScale scaleIndex_ge_four scaleIndex_succ
  pow_size_le_twice)

/-- From index six onward, the normalized fourth power is nonincreasing. -/
theorem fourth_mul_pow_le {s t : ℕ} (hs : 6 ≤ s) (hst : s ≤ t) :
    t ^ 4 * 2 ^ s ≤ s ^ 4 * 2 ^ t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
      have hlin : 6 * (t + 1) ≤ 7 * t := by omega
      have hp := Nat.pow_le_pow_left hlin 4
      norm_num [mul_pow] at hp
      have hfourth : (t + 1) ^ 4 ≤ 2 * t ^ 4 := by
        nlinarith only [hp, Nat.zero_le (t ^ 4)]
      calc
        (t + 1) ^ 4 * 2 ^ s ≤ (2 * t ^ 4) * 2 ^ s :=
          Nat.mul_le_mul_right _ hfourth
        _ = 2 * (t ^ 4 * 2 ^ s) := by ring
        _ ≤ 2 * (s ^ 4 * 2 ^ t) := Nat.mul_le_mul_left _ ih
        _ = s ^ 4 * 2 ^ (t + 1) := by rw [pow_succ]; ring

/-- One packet of size at least 64 has a sharp cross-multiplication charge. -/
theorem size_fourth_mul_le {b B : ℕ} (hb : 64 ≤ b) (hB : b ≤ B) :
    Nat.size B ^ 4 * b ≤ 2 * Nat.size b ^ 4 * B := by
  have hs : 6 ≤ Nat.size b := by
    have hh : 6 < Nat.size b := Nat.lt_size.mpr (by norm_num; exact hb)
    omega
  have hst := Nat.size_le_size hB
  have hpow := fourth_mul_pow_le hs hst
  have hnext : b ≤ 2 ^ Nat.size b := Nat.le_of_lt (Nat.lt_size_self b)
  have htotal := pow_size_le_twice (b := B) (by omega)
  calc
    Nat.size B ^ 4 * b ≤ Nat.size B ^ 4 * 2 ^ Nat.size b :=
      Nat.mul_le_mul_left _ hnext
    _ ≤ Nat.size b ^ 4 * 2 ^ Nat.size B := hpow
    _ ≤ Nat.size b ^ 4 * (2 * B) := Nat.mul_le_mul_left _ htotal
    _ = 2 * Nat.size b ^ 4 * B := by ring

/-- Arbitrarily many packets of size at least 64 aggregate with constant two. -/
theorem size_sum_fourth_le {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ i ∈ s, 64 ≤ b i) :
    Nat.size (∑ i ∈ s, b i) ^ 4 ≤ 2 * ∑ i ∈ s, Nat.size (b i) ^ 4 := by
  classical
  by_cases he : s = ∅
  · simp [he]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hpos : 0 < ∑ j ∈ s, b j :=
      lt_of_lt_of_le (by have := hb i hi; omega)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have hterm : ∀ i ∈ s,
        Nat.size (∑ j ∈ s, b j) ^ 4 * b i ≤
          2 * Nat.size (b i) ^ 4 * (∑ j ∈ s, b j) := by
      intro i hi
      exact size_fourth_mul_le (hb i hi)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have hsum := Finset.sum_le_sum hterm
    simp only [← Finset.mul_sum, ← Finset.sum_mul] at hsum
    exact Nat.le_of_mul_le_mul_right hsum hpos

/-- The sharp aggregation estimate also permits absent packets encoded by zero. -/
theorem size_sum_fourth_le_of_zero_or_large {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ i ∈ s, b i = 0 ∨ 64 ≤ b i) :
    Nat.size (∑ i ∈ s, b i) ^ 4 ≤ 2 * ∑ i ∈ s, Nat.size (b i) ^ 4 := by
  classical
  let t := s.filter (fun i => b i ≠ 0)
  have hsum : ∑ i ∈ t, b i = ∑ i ∈ s, b i := by
    dsimp [t]
    exact Finset.sum_filter_ne_zero _
  have hsum4 : ∑ i ∈ t, Nat.size (b i) ^ 4 = ∑ i ∈ s, Nat.size (b i) ^ 4 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hit
    have hz : b i = 0 := by simpa [t, hi] using hit
    simp [hz]
  have h := size_sum_fourth_le t b (by
    intro i hi
    obtain ⟨his, hin⟩ := Finset.mem_filter.mp hi
    exact (hb i his).resolve_left hin)
  simpa only [hsum, hsum4] using h

/-- Integer cross-multiplication form of the quartic power-of-two threshold bound. -/
theorem size_fourth_mul_pow_le {L b : ℕ} (hL : 3 ≤ L)
    (hb : 2 ^ (2 * L) ≤ b) :
    Nat.size b ^ 4 * 2 ^ (2 * L) ≤ (2 * L + 1) ^ 4 * b := by
  have hs : 6 ≤ 2 * L + 1 := by omega
  have hst : 2 * L + 1 ≤ Nat.size b := Nat.lt_size.mpr hb
  have hpow := fourth_mul_pow_le hs hst
  have hpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hn := pow_size_le_twice hpos
  have hbig := hpow.trans (Nat.mul_le_mul_left ((2 * L + 1) ^ 4) hn)
  rw [pow_succ (2 : ℕ) (2 * L)] at hbig
  nlinarith

/-- A global linear bound, including bit lengths zero through six. -/
theorem size_fourth_le_sixty_four_mul (b : ℕ) : Nat.size b ^ 4 ≤ 64 * b := by
  by_cases hb : 64 ≤ b
  · have h := size_fourth_mul_pow_le (L := 3) (by decide) (by simpa using hb)
    norm_num at h
    nlinarith
  · have hb' : b ≤ 63 := by omega
    interval_cases b <;> decide

/-- Cross multiplication with an absolute constant and no packet-size restriction. -/
theorem size_fourth_mul_le_all {b B : ℕ} (hB : b ≤ B) :
    Nat.size B ^ 4 * b ≤ 64 * Nat.size b ^ 4 * B := by
  by_cases hb : 64 ≤ b
  · have h := size_fourth_mul_le hb hB
    nlinarith [Nat.zero_le (Nat.size b ^ 4 * B)]
  · have hb' : b ≤ 63 := by omega
    have hsmall : b ≤ Nat.size b ^ 4 := by
      interval_cases b <;> decide
    calc
      Nat.size B ^ 4 * b ≤ (64 * B) * b :=
        Nat.mul_le_mul_right _ (size_fourth_le_sixty_four_mul B)
      _ ≤ (64 * B) * Nat.size b ^ 4 := Nat.mul_le_mul_left _ hsmall
      _ = 64 * Nat.size b ^ 4 * B := by ring

/-- All finite nonnegative packets aggregate with constant 64, including 0, 1, 2, 3. -/
theorem size_sum_fourth_le_all {ι : Type*} (s : Finset ι) (b : ι → ℕ) :
    Nat.size (∑ i ∈ s, b i) ^ 4 ≤ 64 * ∑ i ∈ s, Nat.size (b i) ^ 4 := by
  by_cases hz : (∑ i ∈ s, b i) = 0
  · simp [hz]
  · have hpos : 0 < ∑ i ∈ s, b i := by omega
    have hterm : ∀ i ∈ s,
        Nat.size (∑ j ∈ s, b j) ^ 4 * b i ≤
          64 * Nat.size (b i) ^ 4 * (∑ j ∈ s, b j) := by
      intro i hi
      exact size_fourth_mul_le_all (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have hsum := Finset.sum_le_sum hterm
    simp only [← Finset.mul_sum, ← Finset.sum_mul] at hsum
    exact Nat.le_of_mul_le_mul_right hsum hpos

/-- Real-valued quartic aggregation, with no lower-size or packet-count assumption. -/
theorem real_size_sum_fourth_le_all {ι : Type*} (s : Finset ι) (b : ι → ℕ) :
    (Nat.size (∑ i ∈ s, b i) : ℝ) ^ 4 ≤
      64 * ∑ i ∈ s, (Nat.size (b i) : ℝ) ^ 4 := by
  exact_mod_cast size_sum_fourth_le_all s b

/-- Real quartic threshold charge, also allowing a zero packet. -/
theorem size_fourth_le_threshold_mul {L b : ℕ} (hL : 3 ≤ L)
    (hb : b = 0 ∨ 2 ^ (2 * L) ≤ b) :
    (Nat.size b : ℝ) ^ 4 ≤ ((2 * L + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (2 * L) * b := by
  rcases hb with rfl | hb
  · simp
  · have h : (Nat.size b : ℝ) ^ 4 * (2 : ℝ) ^ (2 * L) ≤
        ((2 * L + 1 : ℕ) : ℝ) ^ 4 * b := by
      exact_mod_cast size_fourth_mul_pow_le hL hb
    have hp : (0 : ℝ) < 2 ^ (2 * L) := by positivity
    simpa only [div_mul_eq_mul_div] using (le_div_iff₀ hp).mpr h

/-- Real aggregation with constant two for zero-or-large packets. -/
theorem real_size_sum_fourth_le {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ i ∈ s, b i = 0 ∨ 64 ≤ b i) :
    (Nat.size (∑ i ∈ s, b i) : ℝ) ^ 4 ≤
      2 * ∑ i ∈ s, (Nat.size (b i) : ℝ) ^ 4 := by
  exact_mod_cast size_sum_fourth_le_of_zero_or_large s b hb

/-- Quartic profile of a union of zero-or-large packets with a mass charge. -/
theorem profile_sum_le {J U : Type*} (js : Finset J) (us : Finset U)
    (b : J → U → ℕ) (c : J → ℝ)
    (hlarge : ∀ j ∈ js, ∀ u ∈ us, b j u = 0 ∨ 64 ≤ b j u)
    (hcharge : ∀ j ∈ js, ∀ u ∈ us, (Nat.size (b j u) : ℝ) ^ 4 ≤ c j * b j u) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 4) ≤
      2 * ∑ j ∈ js, c j * (∑ u ∈ us, (b j u : ℝ)) := by
  calc
    _ ≤ ∑ u ∈ us, 2 * ∑ j ∈ js, (Nat.size (b j u) : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro u hu
      exact real_size_sum_fourth_le js (fun j => b j u) (fun j hj => hlarge j hj u hu)
    _ ≤ ∑ u ∈ us, 2 * ∑ j ∈ js, c j * b j u := by
      apply Finset.sum_le_sum
      intro u hu
      gcongr with j hj
      exact hcharge j hj u hu
    _ = 2 * ∑ j ∈ js, c j * (∑ u ∈ us, (b j u : ℝ)) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]

/-- The unrestricted mass-charge version has constant 64. -/
theorem profile_sum_le_all {J U : Type*} (js : Finset J) (us : Finset U)
    (b : J → U → ℕ) (c : J → ℝ)
    (hcharge : ∀ j ∈ js, ∀ u ∈ us, (Nat.size (b j u) : ℝ) ^ 4 ≤ c j * b j u) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 4) ≤
      64 * ∑ j ∈ js, c j * (∑ u ∈ us, (b j u : ℝ)) := by
  calc
    _ ≤ ∑ u ∈ us, 64 * ∑ j ∈ js, (Nat.size (b j u) : ℝ) ^ 4 := by
      apply Finset.sum_le_sum
      intro u hu
      exact real_size_sum_fourth_le_all js (fun j => b j u)
    _ ≤ ∑ u ∈ us, 64 * ∑ j ∈ js, c j * b j u := by
      apply Finset.sum_le_sum
      intro u hu
      gcongr with j hj
      exact hcharge j hj u hu
    _ = 64 * ∑ j ∈ js, c j * (∑ u ∈ us, (b j u : ℝ)) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]

/-- Doubling a scale exponent at least four does not increase its quartic coefficient. -/
theorem next_scale_fourth_le {L : ℕ} (hL : 4 ≤ L) :
    (4 * L + 1) ^ 4 ≤ (2 * L + 1) ^ 4 * 2 ^ L := by
  have hp : 16 ≤ 2 ^ L := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL)
  calc
    (4 * L + 1) ^ 4 ≤ (2 * (2 * L + 1)) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    _ = (2 * L + 1) ^ 4 * 16 := by ring
    _ ≤ (2 * L + 1) ^ 4 * 2 ^ L := Nat.mul_le_mul_left _ hp

/-- Integer-denominator form of the uniform concrete-scale quartic coefficient. -/
theorem scale_coefficient_nat (j : ℕ) :
    16 * (2 * scaleIndex j + 1) ^ 4 ≤ 6561 * degreeScale j := by
  induction j with
  | zero => norm_num [scaleIndex, degreeScale]
  | succ j ih =>
      have hh := next_scale_fourth_le (scaleIndex_ge_four j)
      change 16 * (2 * scaleIndex (j + 1) + 1) ^ 4 ≤ 6561 * 2 ^ scaleIndex (j + 1)
      rw [scaleIndex_succ]
      calc
        16 * (2 * (2 * scaleIndex j) + 1) ^ 4 =
            16 * (4 * scaleIndex j + 1) ^ 4 := by ring
        _ ≤ 16 * ((2 * scaleIndex j + 1) ^ 4 * 2 ^ scaleIndex j) :=
          Nat.mul_le_mul_left _ hh
        _ = (16 * (2 * scaleIndex j + 1) ^ 4) * 2 ^ scaleIndex j := by ring
        _ ≤ (6561 * degreeScale j) * 2 ^ scaleIndex j := Nat.mul_le_mul_right _ ih
        _ = 6561 * 2 ^ (2 * scaleIndex j) := by
          rw [two_mul, pow_add]
          simp [degreeScale]
          ring

/-- Uniform quartic coefficient for the parent's concrete scales, sharp at index zero. -/
theorem scale_coefficient (j : ℕ) :
    ((2 * scaleIndex j + 1 : ℕ) : ℝ) ^ 4 / degreeScale j ≤ (6561 / 16 : ℝ) := by
  have h : (16 : ℝ) * ((2 * scaleIndex j + 1 : ℕ) : ℝ) ^ 4 ≤
      6561 * (degreeScale j : ℝ) := by exact_mod_cast scale_coefficient_nat j
  have hd : (0 : ℝ) < degreeScale j := by dsimp [degreeScale]; positivity
  apply (div_le_iff₀ hd).mpr
  nlinarith

/-- The scale exponent in the global candidate is exactly a shift of the parent's scale. -/
theorem scaleIndex_shift_eighteen (j : ℕ) : scaleIndex (j + 18) = 2 ^ (j + 20) := by
  simp only [scaleIndex, pow_add]
  norm_num
  ring

/-- The corresponding shifted degree scale uses no new scale convention. -/
theorem degreeScale_shift_eighteen (j : ℕ) :
    degreeScale (j + 18) = 2 ^ (2 ^ (j + 20)) := by
  rw [degreeScale, scaleIndex_shift_eighteen]

/-- General exponent-index quartic profile for thresholded packets and original mass caps. -/
theorem threshold_packet_profile {J U : Type*}
    (js : Finset J) (us : Finset U) (L a : J → ℕ) (b : J → U → ℕ)
    (hL : ∀ j ∈ js, 3 ≤ L j)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ 2 ^ (2 * L j) ≤ b j u)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * 2 ^ L j) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 4) ≤
      2 * ∑ j ∈ js, (a j : ℝ) *
        (((2 * L j + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ L j) := by
  have hlarge : ∀ j ∈ js, ∀ u ∈ us, b j u = 0 ∨ 64 ≤ b j u := by
    intro j hj u hu
    rcases hthreshold j hj u hu with hz | hb
    · exact Or.inl hz
    · right
      have hh : 6 ≤ 2 * L j := by have := hL j hj; omega
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hh
      exact le_trans (by simpa using hp) hb
  have hprofile := profile_sum_le js us b
    (fun j => ((2 * L j + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (2 * L j))
    hlarge (fun j hj u hu => size_fourth_le_threshold_mul (hL j hj) (hthreshold j hj u hu))
  refine hprofile.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num))
  intro j hj
  have hm : (∑ u ∈ us, (b j u : ℝ)) ≤ (a j : ℝ) * (2 : ℝ) ^ L j := by
    exact_mod_cast hmass j hj
  calc
    _ ≤ (((2 * L j + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (2 * L j)) *
        ((a j : ℝ) * (2 : ℝ) ^ L j) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [two_mul, pow_add]; field_simp

/-- Uniform quartic threshold profile for arbitrary assigned concrete scale indices. -/
theorem scale_packet_profile {J U : Type*}
    (js : Finset J) (us : Finset U) (index a : J → ℕ) (b : J → U → ℕ)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ degreeScale (index j) ^ 2 ≤ b j u)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * degreeScale (index j)) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * ∑ j ∈ js, (a j : ℝ) := by
  have hp : ∀ j, 2 ^ (2 * scaleIndex (index j)) = degreeScale (index j) ^ 2 := by
    intro j
    simp [degreeScale, pow_mul, Nat.mul_comm]
  have h := threshold_packet_profile js us (fun j => scaleIndex (index j)) a b
    (fun j _ => by have := scaleIndex_ge_four (index j); omega)
    (fun j hj u hu => by simpa only [hp] using hthreshold j hj u hu) hmass
  refine h.trans ?_
  calc
    _ ≤ 2 * ∑ j ∈ js, (a j : ℝ) * (6561 / 16 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (a j))
      simpa only [degreeScale, Nat.cast_pow, Nat.cast_ofNat] using scale_coefficient (index j)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- The standard bin-indexed quartic exception profile is linear in the total bin mass. -/
theorem degree_scale_packet_profile {U : Type*}
    (js : Finset ℕ) (us : Finset U) (a : ℕ → ℕ) (b : ℕ → U → ℕ)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ degreeScale j ^ 2 ≤ b j u)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * degreeScale j) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * ∑ j ∈ js, (a j : ℝ) :=
  scale_packet_profile js us id a b hthreshold hmass

/-- Naming-compatible linear form of the standard quartic exception profile. -/
theorem degree_scale_packet_profile_linear {U : Type*}
    (js : Finset ℕ) (us : Finset U) (a : ℕ → ℕ) (b : ℕ → U → ℕ)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ degreeScale j ^ 2 ≤ b j u)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * degreeScale j) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 4) ≤
      (6561 / 8 : ℝ) * ∑ j ∈ js, (a j : ℝ) :=
  degree_scale_packet_profile js us a b hthreshold hmass

end DegreeGapProfile4
