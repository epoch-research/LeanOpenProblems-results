import Mathlib

/-!
# Parity weights with a uniform divisor-density estimate

All indices are natural numbers. Division inside `j` is *natural* division;
scales in estimates are *real* quotients. No estimate for unweighted partial
sums of the Liouville function is needed.
-/

namespace ParityToy12
open Finset ArithmeticFunction
noncomputable section

/-- The last base-`K` digit of the floor quotient. -/
def j (K D n : ℕ) : ℝ := (↑((D / n) % K) : ℝ)

/-- Parity weight supported on the positive integers at most `D`. -/
def w (K D n : ℕ) : ℝ := (1 + (liouville n : ℝ)) * j K D n

lemma j_nonneg (K D n : ℕ) : 0 ≤ j K D n := Nat.cast_nonneg _

lemma j_lt {K : ℕ} (hK : 0 < K) (D n : ℕ) : j K D n < (K : ℝ) :=
  Nat.cast_lt.mpr (Nat.mod_lt _ hK)

lemma abs_liouville_le_one (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← Int.cast_abs, liouville_apply hn, abs_neg_one_pow]; simp

lemma w_nonneg (K D n : ℕ) : 0 ≤ w K D n := by
  have h := (abs_le.mp (abs_liouville_le_one n)).1
  exact mul_nonneg (by linarith) (j_nonneg K D n)

lemma w_le {K : ℕ} (hK : 0 < K) (D n : ℕ) : w K D n ≤ 2 * (K : ℝ) := by
  have h := (abs_le.mp (abs_liouville_le_one n)).2
  exact mul_le_mul (by linarith : 1 + (liouville n : ℝ) ≤ 2) (j_lt hK D n).le
    (j_nonneg K D n) (by norm_num)

lemma w_eq_zero_of_not_mem {K D n : ℕ} (hn : n ∉ Ioc 0 D) : w K D n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp [w, j]
  · have h : D < n := by simpa [mem_Ioc, Nat.pos_of_ne_zero hn₀] using hn
    simp [w, j, Nat.div_eq_of_lt h]

theorem w_ge_two {K D n : ℕ} (hK : 2 ≤ K) (hn : n ∈ Ioc (D / K) D)
    (hl : liouville n = 1) : 2 ≤ w K D n := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
  have hpos : 0 < n := (Nat.zero_le _).trans_lt hlo
  have hlt : D / n < K := (Nat.div_lt_iff_lt_mul hpos).2 <| by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).1 hlo
  have h1 : 1 ≤ D / n := Nat.div_pos hhi hpos
  simp only [w, j, hl, Int.cast_one, Nat.mod_eq_of_lt hlt]
  have : (1 : ℝ) ≤ ↑(D / n) := by exact_mod_cast h1
  linarith

/-! ## The unsigned density

The quotient `q ≥ 1` occupies the interval `(X/(q+1), X/q]`. Its normalized
real length is `width q`. The partial densities increase, whereas adding the
bound `K/(R+1)` for the omitted tail gives a decreasing upper envelope.
-/

private def width (q : ℕ) : ℝ := 1 / (q : ℝ) - 1 / ((q : ℝ) + 1)

private lemma width_nonneg {q : ℕ} (hq : 0 < q) : 0 ≤ width q :=
  sub_nonneg.mpr <| one_div_le_one_div_of_le (Nat.cast_pos.mpr hq) (by linarith)

private def part (K R : ℕ) : ℝ := ∑ q ∈ Ioc 0 R, (↑(q % K) : ℝ) * width q

private def upper (K R : ℕ) : ℝ := part K R + (K : ℝ) / ((R : ℝ) + 1)

/-- The supremum of the positive quotient-block partial densities. -/
def density (K : ℕ) : ℝ := sSup (Set.range (part K))

private lemma part_succ (K R : ℕ) : part K (R+1) = part K R + (↑((R+1) % K) : ℝ) * width (R+1) :=
  sum_Ioc_succ_top (Nat.zero_le _) _

private lemma part_mono (K : ℕ) : Monotone (part K) := by
  apply monotone_nat_of_le_succ
  intro R
  rw [part_succ]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (width_nonneg (Nat.succ_pos _)))

private lemma upper_anti {K : ℕ} (hK : 0 < K) : Antitone (upper K) := by
  apply antitone_nat_of_succ_le
  intro R
  have hd : (↑((R+1) % K) : ℝ) ≤ K := Nat.cast_le.mpr (Nat.mod_lt _ hK).le
  have h := mul_le_mul_of_nonneg_right hd (width_nonneg (Nat.succ_pos R))
  unfold upper
  rw [part_succ]
  simp only [width, Nat.cast_add_one, mul_sub, mul_one_div] at h ⊢
  linarith

private lemma part_le_upper {K : ℕ} (hK : 0 < K) (a b : ℕ) : part K a ≤ upper K b := by
  have h (n : ℕ) : part K n ≤ upper K n := le_add_of_nonneg_right (by positivity)
  rcases le_total a b with hab | hba
  · exact ((part_mono K) hab).trans (h b)
  · exact (h a).trans (upper_anti hK hba)

private lemma density_bracket {K : ℕ} (hK : 0 < K) (R : ℕ) :
    part K R ≤ density K ∧ density K ≤ upper K R := by
  constructor
  · apply le_csSup (a := part K R) (s := Set.range (part K))
    · exact ⟨upper K 0, by rintro _ ⟨n, rfl⟩; exact part_le_upper hK n 0⟩
    · exact Set.mem_range_self R
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact part_le_upper hK n R

lemma density_pos {K : ℕ} (hK : 2 ≤ K) : 0 < density K := by
  have h := (density_bracket (by omega : 0 < K) 1).1
  have h1 : 1 % K = 1 := Nat.mod_eq_of_lt (by omega)
  norm_num [part, Nat.Ioc_succ_singleton, h1, width] at h
  linarith

lemma density_le {K : ℕ} (hK : 0 < K) : density K ≤ (K : ℝ) := by
  simpa [upper, part] using (density_bracket hK 0).2

/-! ## Finite hyperbola estimate -/

private def blockCount (X q : ℕ) : ℝ := (↑(X / q) : ℝ) - ↑(X / (q+1))

private def headSum (K X R : ℕ) : ℝ :=
  ∑ q ∈ Ioc 0 R, (↑(q % K) : ℝ) * blockCount X q

private lemma block_sum (K X : ℕ) {q : ℕ} (hq : 0 < q) :
    (∑ m ∈ Ioc (X / (q+1)) (X / q), j K X m) = (↑(q % K) : ℝ) * blockCount X q := by
  have hmono : X / (q+1) ≤ X / q := Nat.div_le_div_left (by omega) hq
  rw [sum_eq_card_nsmul (b := (↑(q % K) : ℝ))]
  · simp [Nat.card_Ioc, Nat.cast_sub hmono, blockCount, mul_comm]
  · intro m hm
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
    have hmpos := (Nat.zero_le _).trans_lt hlo
    have h1 : q ≤ X / m := (Nat.le_div_iff_mul_le hmpos).2 <| by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).1 hhi
    have h2 : X / m < q+1 := (Nat.div_lt_iff_lt_mul hmpos).2 <| by
      simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).1 hlo
    simp [j, show X / m = q by omega]

private lemma split_sum (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    (∑ x ∈ Ioc 0 b, f x) = (∑ x ∈ Ioc 0 a, f x) + ∑ x ∈ Ioc a b, f x := by
  rw [← sum_union (Ioc_disjoint_Ioc_of_le (le_refl a)), Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) h]

private lemma blocks_and_tail (K X R : ℕ) :
    (∑ m ∈ Ioc 0 X, j K X m) = headSum K X R + ∑ m ∈ Ioc 0 (X / (R+1)), j K X m := by
  induction R with
  | zero => simp [headSum]
  | succ R ih =>
    have hsplit := split_sum (j K X) (show X / (R+1+1) ≤ X / (R+1) from
      Nat.div_le_div_left (by omega) (Nat.succ_pos _))
    rw [ih, hsplit, block_sum K X (Nat.succ_pos R), headSum, headSum,
      sum_Ioc_succ_top (Nat.zero_le R)]
    ring

private lemma div_lt_floor_add_one (X : ℕ) {q : ℕ} (hq : 0 < q) :
    (X : ℝ) / q < ↑(X / q) + 1 := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hq), mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ X hq

private lemma block_error (X : ℕ) {q : ℕ} (hq : 0 < q) :
    |blockCount X q - (X : ℝ) * width q| ≤ 1 := by
  have h0 := @Nat.cast_div_le ℝ _ _ _ X q
  have h1 := @Nat.cast_div_le ℝ _ _ _ X (q+1)
  have h2 := div_lt_floor_add_one X hq
  have h3 := div_lt_floor_add_one X (Nat.succ_pos q)
  simp only [Nat.cast_add_one] at h1 h3
  simp only [blockCount, width, mul_sub, mul_one_div, abs_le]
  constructor <;> linarith

private lemma head_error {K : ℕ} (hK : 0 < K) (X R : ℕ) :
    |headSum K X R - (X : ℝ) * part K R| ≤ (K : ℝ) * R := by
  rw [headSum, part, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Ioc 0 R, (K : ℝ) := by
      apply sum_le_sum
      intro q hq
      rw [show (↑(q % K) : ℝ) * blockCount X q - ↑X * (↑(q % K) * width q) =
        (↑(q % K) : ℝ) * (blockCount X q - ↑X * width q) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      simpa only [mul_one] using mul_le_mul (Nat.cast_le.mpr (Nat.mod_lt q hK).le :
        (↑(q % K) : ℝ) ≤ K) (block_error X (mem_Ioc.mp hq).1) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_comm]

/-- Unsigned estimate from floor-quotient blocks, truncated at `Nat.sqrt X`. -/
theorem unsigned_estimate {K : ℕ} (hK : 0 < K) (X : ℕ) :
    |(∑ m ∈ Ioc 0 X, j K X m) - (X : ℝ) * density K| ≤
      2 * (K : ℝ) * Real.sqrt X := by
  let R := X.sqrt
  have hs : (R : ℝ) ≤ Real.sqrt X := Real.nat_sqrt_le_real_sqrt
  have hdiv : (X : ℝ) / ((R : ℝ) + 1) ≤ Real.sqrt X := by
    rw [div_le_iff₀ (by positivity)]
    calc (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left Real.real_sqrt_le_nat_sqrt_succ (Real.sqrt_nonneg _)
  have hcard : (↑(X / (R+1)) : ℝ) ≤ Real.sqrt X :=
    Nat.cast_div_le.trans (by simpa only [Nat.cast_add_one] using hdiv)
  let tail := ∑ m ∈ Ioc 0 (X / (R+1)), j K X m
  have ht0 : 0 ≤ tail := sum_nonneg fun m _ => j_nonneg K X m
  have ht1 : tail ≤ (K : ℝ) * Real.sqrt X := calc
    tail ≤ ∑ _m ∈ Ioc 0 (X / (R+1)), (K : ℝ) := sum_le_sum fun m _ => (j_lt hK X m).le
    _ = (K : ℝ) * ↑(X / (R+1)) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg _)
  obtain ⟨hb0, hb1⟩ := density_bracket hK R
  unfold upper at hb1
  have hd0 : 0 ≤ (X : ℝ) * (density K - part K R) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hb0)
  have hd1 : (X : ℝ) * (density K - part K R) ≤ (K : ℝ) * Real.sqrt X := calc
    _ ≤ (X : ℝ) * ((K : ℝ) / ((R : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = (K : ℝ) * ((X : ℝ) / ((R : ℝ) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
  have hh := (head_error hK X R).trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K))
  rw [blocks_and_tail K X R]
  change |headSum K X R + tail - (X : ℝ) * density K| ≤ _
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1, hh.2, hd0, hd1, ht0, ht1]

/-! ## The signed term: the divisor sum of Liouville detects squares -/

open scoped ArithmeticFunction.zeta

private lemma square_iff_even_factors {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
  constructor
  · intro h p _
    obtain ⟨r, hr⟩ := h.exists_sq
    rw [hr, Nat.factorization_pow]
    exact ⟨r.factorization p, by simp [two_nsmul]⟩
  · intro h
    rw [Nat.prod_primeFactors_pow_factorization hn]
    exact isSquare_prod _ fun p hp => (h p hp).isSquare_pow p

private lemma convolution_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (liouville * ↑ζ) (p ^ k) = (if Even k then 1 else 0 : ℤ) := by
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  calc
    _ = ∑ i ∈ range (k+1), (-1 : ℤ)^i := by
      apply sum_congr rfl
      intro i _
      rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
    _ = _ := by simp only [neg_one_geom_sum, Nat.even_add_one, ite_not]

/-- The Dirichlet convolution `λ * ζ` on positive naturals. -/
theorem liouville_divisor_sum {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, liouville d) = (if IsSquare n then 1 else 0 : ℤ) := by
  classical
  calc
    _ = (liouville * ↑ζ) n := coe_mul_zeta_apply.symm
    _ = ∏ p ∈ n.primeFactors, (liouville * ↑ζ) (p ^ n.factorization p) := by
      rw [(isMultiplicative_liouville.mul isMultiplicative_zeta.natCast).multiplicative_factorization
        _ hn, Nat.prod_factorization_eq_prod_primeFactors]
    _ = ∏ p ∈ n.primeFactors, (if Even (n.factorization p) then 1 else 0 : ℤ) :=
      prod_congr rfl fun p hp => convolution_prime_power (Nat.prime_of_mem_primeFactors hp) _
    _ = _ := by simp only [prod_ite_zero, prod_const_one, square_iff_even_factors hn]

private lemma count_squares (X : ℕ) : ((Ioc 0 X).filter IsSquare).card = X.sqrt := by
  rw [← show (Ioc 0 X.sqrt).card = X.sqrt by simp]
  apply card_nbij' Nat.sqrt (· ^ 2)
  · intro n hn
    have h := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨Nat.sqrt_pos.mpr h.1, Nat.sqrt_le_sqrt h.2⟩
  · intro r hr
    obtain ⟨hr0,hr1⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hr0 _, Nat.le_sqrt'.mp hr1⟩, ⟨r, sq r⟩⟩
  · intro n hn
    obtain ⟨r, hr⟩ := (mem_filter.mp hn).2.exists_sq
    simp [hr]
  · intro r _
    exact Nat.sqrt_eq' _

/-- Reversing the finite divisor sum counts the positive squares up to `X`. -/
theorem liouville_floor_sum (X : ℕ) :
    (∑ m ∈ Ioc 0 X, (liouville m : ℝ) * ↑(X / m)) = (X.sqrt : ℝ) := by
  classical
  calc
    _ = ∑ m ∈ Ioc 0 X, ∑ n ∈ Ioc 0 X, if m ∣ n then (liouville m : ℝ) else 0 := by
      apply sum_congr rfl
      intro m _
      rw [← sum_filter]
      simp [Nat.Ioc_filter_dvd_card_eq_div, mul_comm]
    _ = ∑ n ∈ Ioc 0 X, ∑ m ∈ Ioc 0 X, if m ∣ n then (liouville m : ℝ) else 0 := sum_comm
    _ = ∑ n ∈ Ioc 0 X, if IsSquare n then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hn0, hn1⟩ := mem_Ioc.mp hn
      have hset : (Ioc 0 X).filter (· ∣ n) = n.divisors := by
        ext m
        rw [mem_filter, mem_Ioc, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2, hn0.ne'⟩, fun h =>
          ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0, (Nat.le_of_dvd hn0 h.1).trans hn1⟩, h.1⟩⟩
      rw [← sum_filter, hset, ← Int.cast_sum, liouville_divisor_sum hn0.ne']
      split_ifs <;> simp
    _ = _ := by rw [← sum_filter]; simp [count_squares]

private lemma j_eq_floor_sub (K X m : ℕ) :
    j K X m = (↑(X / m) : ℝ) - (K : ℝ) * ↑(X / K / m) := by
  have h := Nat.mod_add_div (X/m) K
  rw [Nat.div_right_comm X m K] at h
  have h' := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at h'
  unfold j
  linarith

/-- Exact signed contribution, with natural square roots and natural floors. -/
theorem signed_exact (K X : ℕ) :
    (∑ m ∈ Ioc 0 X, (liouville m : ℝ) * j K X m) =
      (X.sqrt : ℝ) - (K : ℝ) * ↑((X / K).sqrt) := by
  have hext : (∑ m ∈ Ioc 0 X, (liouville m : ℝ) * ↑(X / K / m)) = ↑((X / K).sqrt) := by
    rw [← liouville_floor_sum (X / K)]
    symm
    apply sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self X K))
    intro m hm h
    have hlt : X / K < m := lt_of_not_ge (fun hle => h (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, hle⟩))
    simp [Nat.div_eq_of_lt hlt]
  calc
    _ = ∑ m ∈ Ioc 0 X, ((liouville m : ℝ) * ↑(X / m) - (K : ℝ) * ((liouville m : ℝ) * ↑(X / K / m))) := by
      apply sum_congr rfl
      intro m _
      rw [j_eq_floor_sub]
      ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, liouville_floor_sum, hext]

lemma signed_estimate (K X : ℕ) : |∑ m ∈ Ioc 0 X, (liouville m : ℝ) * j K X m| ≤
    ((K : ℝ) + 1) * Real.sqrt X := by
  have h0 : (X.sqrt : ℝ) ≤ Real.sqrt X := Real.nat_sqrt_le_real_sqrt
  have h1 : (↑((X / K).sqrt) : ℝ) ≤ Real.sqrt X :=
    (Nat.cast_le.mpr (Nat.sqrt_le_sqrt (Nat.div_le_self X K))).trans h0
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K (α := ℝ))
  rw [signed_exact, abs_le]
  constructor <;> nlinarith [Real.sqrt_nonneg (X : ℝ), Nat.cast_nonneg (α := ℝ) X.sqrt,
    Nat.cast_nonneg (α := ℝ) (X / K).sqrt, Nat.cast_nonneg (α := ℝ) K]

/-! ## Restriction to multiples of an arbitrary `d` -/

/-- Exact reduction to the same two sums at the integral scale `D / d`. -/
theorem divisible_sum_eq (K D : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ Ioc 0 D with d ∣ n, w K D n) =
      (∑ m ∈ Ioc 0 (D / d), j K (D / d) m) +
      (liouville d : ℝ) * ∑ m ∈ Ioc 0 (D / d), (liouville m : ℝ) * j K (D / d) m := by
  calc
    _ = ∑ m ∈ Ioc 0 (D / d), w K D (m * d) := by
      apply sum_nbij' (· / d) (· * d)
      · intro n hn
        obtain ⟨hn, hdvd⟩ := mem_filter.mp hn
        obtain ⟨hn0,hn1⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdvd) hd, Nat.div_le_div_right hn1⟩
      · intro m hm
        obtain ⟨hm0, hm1⟩ := mem_Ioc.mp hm
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hm0 hd, (Nat.le_div_iff_mul_le hd).mp hm1⟩,
          dvd_mul_left _ _⟩
      · intro n hn; exact Nat.div_mul_cancel (mem_filter.mp hn).2
      · intro m _; exact Nat.mul_div_cancel _ hd
      · intro n hn; rw [Nat.div_mul_cancel (mem_filter.mp hn).2]
    _ = _ := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      have h : j K D (m * d) = j K (D / d) m := by
        simp only [j, Nat.div_div_eq_div_mul, Nat.mul_comm m d]
      rw [w, liouville_apply_mul, Int.cast_mul, h]
      ring

/-- Weighted divisor estimate, with a real (not floor-rounded) main term and error scale. -/
theorem divisor_estimate {K : ℕ} (hK : 2 ≤ K) {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    |(∑ n ∈ Ioc 0 D with d ∣ n, w K D n) - density K * (D : ℝ) / d| ≤
      (4 * (K : ℝ) + 1) * Real.sqrt ((D : ℝ) / d) := by
  let X := D / d
  let t := (D : ℝ) / d
  have hk : 0 < K := by omega
  have hX : (X : ℝ) ≤ t := Nat.cast_div_le
  have ht : t < (X : ℝ) + 1 := div_lt_floor_add_one D hd
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (Nat.div_pos hdD hd)
  have ht1 : 1 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by simpa using hx1.trans hX)
  have hs : Real.sqrt X ≤ Real.sqrt t := Real.sqrt_le_sqrt hX
  have hu := (unsigned_estimate hk X).trans
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * (K : ℝ)))
  have hv : |(liouville d : ℝ) * ∑ m ∈ Ioc 0 X, (liouville m : ℝ) * j K X m| ≤
      ((K : ℝ) + 1) * Real.sqrt t := by
    rw [abs_mul]
    calc
      _ ≤ 1 * (((K : ℝ) + 1) * Real.sqrt X) := mul_le_mul (abs_liouville_le_one d)
        (signed_estimate K X) (abs_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hs (by positivity)
  have he : |(X : ℝ) * density K - density K * t| ≤ (K : ℝ) * Real.sqrt t := by
    rw [mul_comm (X : ℝ), ← mul_sub, abs_mul, abs_of_nonneg (density_pos hK).le,
      abs_of_nonpos (sub_nonpos.mpr hX)]
    exact mul_le_mul (density_le hk) (by linarith) (by linarith) (Nat.cast_nonneg K)
  rw [divisible_sum_eq K D hd, show density K * (D : ℝ) / d = density K * t by dsimp [t]; ring]
  change |((∑ m ∈ Ioc 0 X, j K X m) +
    (liouville d : ℝ) * ∑ m ∈ Ioc 0 X, (liouville m : ℝ) * j K X m) - density K * t| ≤ _ * Real.sqrt t
  rw [abs_le] at hu hv he ⊢
  constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2, he.1, he.2]

/-- Uniform in every `1 ≤ d ≤ D`, for each arbitrary integer base `K ≥ 2`. -/
theorem exists_divisor_estimate (K : ℕ) (hK : 2 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ D d : ℕ, 1 ≤ D → 1 ≤ d → d ≤ D →
      |(∑ n ∈ Ioc 0 D with d ∣ n, w K D n) - c * (D : ℝ) / d| ≤
        C * Real.sqrt ((D : ℝ) / d) :=
  ⟨density K, density_pos hK, 4 * (K : ℝ) + 1, by positivity,
    fun _ _ _ hd hdD => divisor_estimate hK hd hdD⟩

end
end ParityToy12
