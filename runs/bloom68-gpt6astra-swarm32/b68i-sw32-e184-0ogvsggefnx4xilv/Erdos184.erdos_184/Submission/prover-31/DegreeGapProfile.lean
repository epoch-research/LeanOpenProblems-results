import FormalConjecturesUtil

/-!
# Degree-gap packet profile estimates

Pure finite arithmetic supporting the logarithmic outdegree charge of a union of
large oriented packets.  No graph decomposition hypothesis is asserted here.
-/

namespace DegreeGapProfile

open scoped BigOperators

/-- Past three, the normalized squared bit index decreases geometrically. -/
theorem sq_mul_pow_le {s t : ℕ} (hs : 3 ≤ s) (hst : s ≤ t) :
    t ^ 2 * 2 ^ s ≤ s ^ 2 * 2 ^ t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
      have hsq : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
      calc
        (t + 1) ^ 2 * 2 ^ s ≤ (2 * t ^ 2) * 2 ^ s := Nat.mul_le_mul_right _ hsq
        _ = 2 * (t ^ 2 * 2 ^ s) := by ring
        _ ≤ 2 * (s ^ 2 * 2 ^ t) := Nat.mul_le_mul_left _ ih
        _ = s ^ 2 * 2 ^ (t + 1) := by rw [pow_succ]; ring

/-- A positive integer is at least half the next power of two. -/
theorem pow_size_le_twice {b : ℕ} (hb : 0 < b) : 2 ^ Nat.size b ≤ 2 * b := by
  have hs : 0 < Nat.size b := Nat.size_pos.mpr hb
  have hl : Nat.size b - 1 < Nat.size b := by omega
  have hp := Nat.lt_size.mp hl
  have he : Nat.size b = (Nat.size b - 1) + 1 := by omega
  rw [he, pow_succ]
  omega

/-- Pointwise cross-multiplication estimate for one large packet inside a total. -/
theorem size_sq_mul_le {b B : ℕ} (hb : 4 ≤ b) (hB : b ≤ B) :
    Nat.size B ^ 2 * b ≤ 2 * Nat.size b ^ 2 * B := by
  have hs : 3 ≤ Nat.size b := by
    have hh : 2 < Nat.size b := Nat.lt_size.mpr (by norm_num; exact hb)
    omega
  have hst := Nat.size_le_size hB
  have hpow := sq_mul_pow_le hs hst
  have hnext : b ≤ 2 ^ Nat.size b := Nat.le_of_lt (Nat.lt_size_self b)
  have htotal := pow_size_le_twice (b := B) (by omega)
  calc
    Nat.size B ^ 2 * b ≤ Nat.size B ^ 2 * 2 ^ Nat.size b := Nat.mul_le_mul_left _ hnext
    _ ≤ Nat.size b ^ 2 * 2 ^ Nat.size B := hpow
    _ ≤ Nat.size b ^ 2 * (2 * B) := Nat.mul_le_mul_left _ htotal
    _ = 2 * Nat.size b ^ 2 * B := by ring

/-- Aggregating arbitrarily many packets of size at least four costs no extra logarithm. -/
theorem size_sum_sq_le {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ i ∈ s, 4 ≤ b i) :
    Nat.size (∑ i ∈ s, b i) ^ 2 ≤ 2 * ∑ i ∈ s, Nat.size (b i) ^ 2 := by
  classical
  by_cases he : s = ∅
  · simp [he]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hpos : 0 < ∑ j ∈ s, b j :=
      lt_of_lt_of_le (by have := hb i hi; omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have hterm : ∀ i ∈ s,
        Nat.size (∑ j ∈ s, b j) ^ 2 * b i ≤
          2 * Nat.size (b i) ^ 2 * (∑ j ∈ s, b j) := by
      intro i hi
      exact size_sq_mul_le (hb i hi) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have hsum := Finset.sum_le_sum hterm
    simp only [← Finset.mul_sum, ← Finset.sum_mul] at hsum
    exact Nat.le_of_mul_le_mul_right hsum hpos


/-- The aggregation estimate also allows absent packets, encoded by zero. -/
theorem size_sum_sq_le_of_zero_or_large {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ i ∈ s, b i = 0 ∨ 4 ≤ b i) :
    Nat.size (∑ i ∈ s, b i) ^ 2 ≤ 2 * ∑ i ∈ s, Nat.size (b i) ^ 2 := by
  classical
  let t := s.filter (fun i => b i ≠ 0)
  have hsum : ∑ i ∈ t, b i = ∑ i ∈ s, b i := by
    dsimp [t]
    exact Finset.sum_filter_ne_zero _
  have hsum2 : ∑ i ∈ t, Nat.size (b i) ^ 2 = ∑ i ∈ s, Nat.size (b i) ^ 2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hit
    have hz : b i = 0 := by simpa [t, hi] using hit
    simp [hz]
  have h := size_sum_sq_le t b (by
    intro i hi
    obtain ⟨his, hin⟩ := Finset.mem_filter.mp hi
    exact (hb i his).resolve_left hin)
  simpa only [hsum, hsum2] using h

/-- A uniform upper bound for the charge per edge above a power-of-two threshold. -/
theorem size_sq_mul_pow_le {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ^ (2 * L) ≤ b) :
    Nat.size b ^ 2 * 2 ^ (2 * L) ≤ (2 * L + 1) ^ 2 * b := by
  have hs : 3 ≤ 2 * L + 1 := by omega
  have hst : 2 * L + 1 ≤ Nat.size b := Nat.lt_size.mpr hb
  have hpow := sq_mul_pow_le hs hst
  have hpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hn := pow_size_le_twice hpos
  have hbig := hpow.trans (Nat.mul_le_mul_left ((2 * L + 1) ^ 2) hn)
  rw [pow_succ (2 : ℕ) (2 * L)] at hbig
  nlinarith

/-- The squared bit length is at most three times the number itself. -/
theorem size_sq_le_three_mul (b : ℕ) : Nat.size b ^ 2 ≤ 3 * b := by
  by_cases hb : 4 ≤ b
  · have h := size_sq_mul_pow_le (L := 1) (by decide) (by simpa using hb)
    norm_num at h
    omega
  · have hb' : b ≤ 3 := by omega
    interval_cases b <;> decide

/-- A cross-multiplication estimate that also includes small and zero packets. -/
theorem size_sq_mul_le_all {b B : ℕ} (hB : b ≤ B) :
    Nat.size B ^ 2 * b ≤ 3 * Nat.size b ^ 2 * B := by
  by_cases hb : 4 ≤ b
  · have h := size_sq_mul_le hb hB
    nlinarith [Nat.zero_le (Nat.size b ^ 2 * B)]
  · have hb' : b ≤ 3 := by omega
    have h := size_sq_le_three_mul B
    interval_cases b <;> norm_num [show Nat.size 2 = 2 from by decide,
      show Nat.size 3 = 2 from by decide] at * <;> nlinarith

/-- Arbitrary nonnegative packets aggregate with the absolute constant three. -/
theorem size_sum_sq_le_all {ι : Type*} (s : Finset ι) (b : ι → ℕ) :
    Nat.size (∑ i ∈ s, b i) ^ 2 ≤ 3 * ∑ i ∈ s, Nat.size (b i) ^ 2 := by
  by_cases hz : (∑ i ∈ s, b i) = 0
  · simp [hz]
  · have hpos : 0 < ∑ i ∈ s, b i := by omega
    have hterm : ∀ i ∈ s,
        Nat.size (∑ j ∈ s, b j) ^ 2 * b i ≤
          3 * Nat.size (b i) ^ 2 * (∑ j ∈ s, b j) := by
      intro i hi
      exact size_sq_mul_le_all (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have hsum := Finset.sum_le_sum hterm
    simp only [← Finset.mul_sum, ← Finset.sum_mul] at hsum
    exact Nat.le_of_mul_le_mul_right hsum hpos

/-- Real-valued aggregation for arbitrary packets, with no lower-size assumption. -/
theorem real_size_sum_sq_le_all {ι : Type*} (s : Finset ι) (b : ι → ℕ) :
    (Nat.size (∑ i ∈ s, b i) : ℝ) ^ 2 ≤
      3 * ∑ i ∈ s, (Nat.size (b i) : ℝ) ^ 2 := by
  exact_mod_cast size_sum_sq_le_all s b

/-- Real-valued threshold estimate, suitable for weighted sums of packets. -/
theorem size_sq_le_threshold_mul {L b : ℕ} (hL : 1 ≤ L)
    (hb : b = 0 ∨ 2 ^ (2 * L) ≤ b) :
    (Nat.size b : ℝ) ^ 2 ≤ ((2 * L + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * L) * b := by
  rcases hb with rfl | hb
  · simp
  · have h : (Nat.size b : ℝ) ^ 2 * (2 : ℝ) ^ (2 * L) ≤
        ((2 * L + 1 : ℕ) : ℝ) ^ 2 * b := by
      exact_mod_cast size_sq_mul_pow_le hL hb
    have hp : (0 : ℝ) < 2 ^ (2 * L) := by positivity
    simpa only [div_mul_eq_mul_div] using (le_div_iff₀ hp).mpr h

/-- A convenient real form of packet aggregation, including zero packets. -/
theorem real_size_sum_sq_le {ι : Type*} (s : Finset ι) (b : ι → ℕ)
    (hb : ∀ i ∈ s, b i = 0 ∨ 4 ≤ b i) :
    (Nat.size (∑ i ∈ s, b i) : ℝ) ^ 2 ≤
      2 * ∑ i ∈ s, (Nat.size (b i) : ℝ) ^ 2 := by
  exact_mod_cast size_sum_sq_le_of_zero_or_large s b hb

/-- Profile of a union of edge-disjoint oriented packets. -/
theorem profile_sum_le {J U : Type*} (js : Finset J) (us : Finset U)
    (b : J → U → ℕ) (c : J → ℝ)
    (hlarge : ∀ j ∈ js, ∀ u ∈ us, b j u = 0 ∨ 4 ≤ b j u)
    (hcharge : ∀ j ∈ js, ∀ u ∈ us, (Nat.size (b j u) : ℝ) ^ 2 ≤ c j * b j u) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 2) ≤
      2 * ∑ j ∈ js, c j * (∑ u ∈ us, (b j u : ℝ)) := by
  calc
    _ ≤ ∑ u ∈ us, 2 * ∑ j ∈ js, (Nat.size (b j u) : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro u hu
      exact real_size_sum_sq_le js (fun j => b j u) (fun j hj => hlarge j hj u hu)
    _ ≤ ∑ u ∈ us, 2 * ∑ j ∈ js, c j * b j u := by
      apply Finset.sum_le_sum
      intro u hu
      gcongr with j hj
      exact hcharge j hj u hu
    _ = 2 * ∑ j ∈ js, c j * (∑ u ∈ us, (b j u : ℝ)) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]

/-- Concrete doubly exponential degree scales. -/
def scaleIndex (j : ℕ) : ℕ := 4 * 2 ^ j

def degreeScale (j : ℕ) : ℕ := 2 ^ scaleIndex j

lemma scaleIndex_ge_four (j : ℕ) : 4 ≤ scaleIndex j := by
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  have : 1 ≤ (2 : ℕ) ^ j := by omega
  dsimp [scaleIndex]
  omega

lemma scaleIndex_succ (j : ℕ) : scaleIndex (j + 1) = 2 * scaleIndex j := by
  simp only [scaleIndex, pow_succ]
  ring

/-- The next-scale coefficient contracts by a factor of at least four. -/
theorem next_scale_sq_le {L : ℕ} (hL : 4 ≤ L) :
    4 * (4 * L + 1) ^ 2 ≤ (2 * L + 1) ^ 2 * 2 ^ L := by
  have hp : 16 ≤ 2 ^ L := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL)
  have hs : (4 * L + 1) ^ 2 ≤ 4 * (2 * L + 1) ^ 2 := by nlinarith
  nlinarith

/-- An integer-denominator form of the explicit geometrically summable coefficient. -/
theorem scale_coefficient_nat (j : ℕ) :
    16 * (2 * scaleIndex j + 1) ^ 2 * 4 ^ j ≤ 81 * degreeScale j := by
  induction j with
  | zero => norm_num [scaleIndex, degreeScale]
  | succ j ih =>
      have hh := next_scale_sq_le (scaleIndex_ge_four j)
      rw [scaleIndex_succ]
      change 16 * (2 * (2 * scaleIndex j) + 1) ^ 2 * 4 ^ (j + 1) ≤
        81 * 2 ^ scaleIndex (j + 1)
      rw [scaleIndex_succ]
      calc
        16 * (2 * (2 * scaleIndex j) + 1) ^ 2 * 4 ^ (j + 1) =
            (16 * 4 ^ j) * (4 * (4 * scaleIndex j + 1) ^ 2) := by rw [pow_succ]; ring
        _ ≤ (16 * 4 ^ j) * ((2 * scaleIndex j + 1) ^ 2 * 2 ^ scaleIndex j) :=
          Nat.mul_le_mul_left _ hh
        _ = (16 * (2 * scaleIndex j + 1) ^ 2 * 4 ^ j) * 2 ^ scaleIndex j := by ring
        _ ≤ (81 * degreeScale j) * 2 ^ scaleIndex j := Nat.mul_le_mul_right _ ih
        _ = 81 * 2 ^ (2 * scaleIndex j) := by rw [two_mul, pow_add]; simp [degreeScale]; ring

/-- Explicit summable real coefficient for the concrete scales. -/
theorem scale_coefficient (j : ℕ) :
    ((2 * scaleIndex j + 1 : ℕ) : ℝ) ^ 2 / degreeScale j ≤
      (81 / 16 : ℝ) / (4 : ℝ) ^ j := by
  have h : (16 : ℝ) * ((2 * scaleIndex j + 1 : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ j ≤
      81 * (degreeScale j : ℝ) := by exact_mod_cast scale_coefficient_nat j
  have hd : (0 : ℝ) < degreeScale j := by dsimp [degreeScale]; positivity
  have hp : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  apply (div_le_div_iff₀ hd hp).mpr
  nlinarith

/-- Uniform profile bound for thresholded packets with a prescribed total mass. -/
theorem threshold_packet_profile {J U : Type*}
    (js : Finset J) (us : Finset U) (L a : J → ℕ) (b : J → U → ℕ)
    (hL : ∀ j ∈ js, 1 ≤ L j)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ 2 ^ (2 * L j) ≤ b j u)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * 2 ^ L j) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 2) ≤
      2 * ∑ j ∈ js, (a j : ℝ) *
        (((2 * L j + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ L j) := by
  have hlarge : ∀ j ∈ js, ∀ u ∈ us, b j u = 0 ∨ 4 ≤ b j u := by
    intro j hj u hu
    rcases hthreshold j hj u hu with hz | hb
    · exact Or.inl hz
    · right
      have hh : 2 ≤ 2 * L j := by have := hL j hj; omega
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hh
      exact le_trans (by simpa using hp) hb
  have hprofile := profile_sum_le js us b
    (fun j => ((2 * L j + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * L j))
    hlarge (fun j hj u hu => size_sq_le_threshold_mul (hL j hj) (hthreshold j hj u hu))
  refine hprofile.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num))
  intro j hj
  have hm : (∑ u ∈ us, (b j u : ℝ)) ≤ (a j : ℝ) * (2 : ℝ) ^ L j := by
    exact_mod_cast hmass j hj
  calc
    _ ≤ (((2 * L j + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ (2 * L j)) *
        ((a j : ℝ) * (2 : ℝ) ^ L j) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by rw [two_mul, pow_add]; field_simp

/-- The exception profile on concrete degree scales has a geometrically weighted bound. -/
theorem degree_scale_packet_profile {U : Type*}
    (js : Finset ℕ) (us : Finset U) (a : ℕ → ℕ) (b : ℕ → U → ℕ)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ degreeScale j ^ 2 ≤ b j u)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * degreeScale j) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 2) ≤
      (81 / 8 : ℝ) * ∑ j ∈ js, (a j : ℝ) / (4 : ℝ) ^ j := by
  have hp : ∀ j, 2 ^ (2 * scaleIndex j) = degreeScale j ^ 2 := by
    intro j
    simp [degreeScale, pow_mul, Nat.mul_comm]
  have h := threshold_packet_profile js us scaleIndex a b
    (fun j _ => by have := scaleIndex_ge_four j; omega)
    (fun j hj u hu => by simpa only [hp] using hthreshold j hj u hu) hmass
  refine h.trans ?_
  calc
    _ ≤ 2 * ∑ j ∈ js, (a j : ℝ) * ((81 / 16 : ℝ) / (4 : ℝ) ^ j) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (a j))
      simpa only [degreeScale, Nat.cast_pow, Nat.cast_ofNat] using scale_coefficient j
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- A uniform linear bound follows whenever the bin masses sum to the ambient order. -/
theorem degree_scale_packet_profile_linear {U : Type*}
    (js : Finset ℕ) (us : Finset U) (a : ℕ → ℕ) (b : ℕ → U → ℕ)
    (hthreshold : ∀ j ∈ js, ∀ u ∈ us,
      b j u = 0 ∨ degreeScale j ^ 2 ≤ b j u)
    (hmass : ∀ j ∈ js, ∑ u ∈ us, b j u ≤ a j * degreeScale j) :
    (∑ u ∈ us, (Nat.size (∑ j ∈ js, b j u) : ℝ) ^ 2) ≤
      (81 / 8 : ℝ) * ∑ j ∈ js, (a j : ℝ) := by
  refine (degree_scale_packet_profile js us a b hthreshold hmass).trans ?_
  gcongr with j hj
  exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))

end DegreeGapProfile


