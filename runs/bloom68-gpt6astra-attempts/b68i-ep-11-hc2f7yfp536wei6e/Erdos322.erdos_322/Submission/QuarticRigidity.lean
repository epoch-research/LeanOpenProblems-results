import Mathlib

/-!
# Positive quartic integrality rigidity

A partial arithmetic result: distinct positive representations of the same
integer as four fourth powers cannot have all three normalized mixed
coefficients integral. This is not a counting bound and does not settle
Erdős Problem 322. The proof is independent of both target declarations.
-/

namespace Erdos322Aux
open scoped BigOperators

lemma fourth_pow_mod_sixteen (z : ℕ) : z ^ 4 % 16 = z % 2 := by
  have hz : z % 2 = z % 16 % 2 := by omega
  have hb : z % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [hz, Nat.pow_mod]
  interval_cases z % 16 <;> norm_num

lemma quartic_sum_mod_sixteen (x : Fin 4 → ℕ) :
    (∑ i, x i ^ 4) % 16 = ∑ i, x i % 2 := by
  have h0 := Nat.mod_lt (x 0) (by decide : 0 < 2)
  have h1 := Nat.mod_lt (x 1) (by decide : 0 < 2)
  have h2 := Nat.mod_lt (x 2) (by decide : 0 < 2)
  have h3 := Nat.mod_lt (x 3) (by decide : 0 < 2)
  simp only [Fin.sum_univ_four]
  have hp0 := fourth_pow_mod_sixteen (x 0)
  have hp1 := fourth_pow_mod_sixteen (x 1)
  have hp2 := fourth_pow_mod_sixteen (x 2)
  have hp3 := fourth_pow_mod_sixteen (x 3)
  omega

lemma quartic_sum_mod_sixteen_le (x : Fin 4 → ℕ) :
    (∑ i, x i ^ 4) % 16 ≤ 4 := by
  rw [quartic_sum_mod_sixteen, Fin.sum_univ_four]
  have h0 := Nat.mod_lt (x 0) (by decide : 0 < 2)
  have h1 := Nat.mod_lt (x 1) (by decide : 0 < 2)
  have h2 := Nat.mod_lt (x 2) (by decide : 0 < 2)
  have h3 := Nat.mod_lt (x 3) (by decide : 0 < 2)
  omega

lemma all_even_of_quartic_mod_sixteen_zero (x : Fin 4 → ℕ)
    (h : (∑ i, x i ^ 4) % 16 = 0) : ∀ i, x i % 2 = 0 := by
  rw [quartic_sum_mod_sixteen] at h
  exact fun i => (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

lemma all_odd_of_quartic_mod_sixteen_four (x : Fin 4 → ℕ)
    (h : (∑ i, x i ^ 4) % 16 = 4) : ∀ i, x i % 2 = 1 := by
  rw [quartic_sum_mod_sixteen, Fin.sum_univ_four] at h
  have h0 := Nat.mod_lt (x 0) (by decide : 0 < 2)
  have h1 := Nat.mod_lt (x 1) (by decide : 0 < 2)
  have h2 := Nat.mod_lt (x 2) (by decide : 0 < 2)
  have h3 := Nat.mod_lt (x 3) (by decide : 0 < 2)
  intro i
  fin_cases i
  · change x 0 % 2 = 1; omega
  · change x 1 % 2 = 1; omega
  · change x 2 % 2 = 1; omega
  · change x 3 % 2 = 1; omega

lemma mixed_sum_even_of_all_odd (x y : Fin 4 → ℕ)
    (hx : ∀ i, x i % 2 = 1) (hy : ∀ i, y i % 2 = 1) (p q : ℕ) :
    (∑ i, x i ^ p * y i ^ q) % 2 = 0 := by
  simp [Fin.sum_univ_four, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hx, hy]

lemma small_quotient_eq_two {n A a : ℕ}
    (hn : n % 16 ≠ 0) (hnle : n % 16 ≤ 4)
    (hA : n % 16 = 4 → A % 2 = 0)
    (heq : 4 * A = n * a) (ha : 0 < a) (ha' : a < 4) : a = 2 := by
  by_cases h : n % 16 = 4
  · have hpar := hA h
    interval_cases a <;> omega
  · interval_cases a <;> omega


lemma strict_young_sum (x y : Fin 4 → ℤ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hne : x ≠ y) :
    4 * (∑ i, x i ^ 3 * y i) < 3 * (∑ i, x i ^ 4) + ∑ i, y i ^ 4 := by
  have hle (u v : ℤ) (hu : 0 < u) (hv : 0 < v) :
      4 * (u ^ 3 * v) ≤ 3 * u ^ 4 + v ^ 4 := by
    have h := mul_nonneg (sq_nonneg (u - v))
      (show 0 ≤ 3 * u ^ 2 + 2 * u * v + v ^ 2 by positivity)
    nlinarith only [h]
  have hlt (u v : ℤ) (hu : 0 < u) (hv : 0 < v) (h : u ≠ v) :
      4 * (u ^ 3 * v) < 3 * u ^ 4 + v ^ 4 := by
    have hh := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
      (show 0 < 3 * u ^ 2 + 2 * u * v + v ^ 2 by positivity)
    nlinarith only [hh]
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := not_forall.mp (fun h => hne (funext h))
  have hs := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => hle (x i) (y i) (hx i) (hy i))
    ⟨j, Finset.mem_univ j, hlt (x j) (y j) (hx j) (hy j) hj⟩
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs

lemma strict_mixed_square_sum (x y : Fin 4 → ℤ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hne : x ≠ y) :
    2 * (∑ i, x i ^ 2 * y i ^ 2) <
      (∑ i, x i ^ 3 * y i) + ∑ i, x i * y i ^ 3 := by
  have hle (u v : ℤ) (hu : 0 < u) (hv : 0 < v) :
      2 * (u ^ 2 * v ^ 2) ≤ u ^ 3 * v + u * v ^ 3 := by
    have h := mul_nonneg (le_of_lt (mul_pos hu hv)) (sq_nonneg (u - v))
    nlinarith only [h]
  have hlt (u v : ℤ) (hu : 0 < u) (hv : 0 < v) (h : u ≠ v) :
      2 * (u ^ 2 * v ^ 2) < u ^ 3 * v + u * v ^ 3 := by
    have hh := mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    nlinarith only [hh]
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := not_forall.mp (fun h => hne (funext h))
  have hs := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => hle (x i) (y i) (hx i) (hy i))
    ⟨j, Finset.mem_univ j, hlt (x j) (y j) (hx j) (hy j) hj⟩
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs

lemma strict_quartic_difference_sum (x y : Fin 4 → ℤ) (hne : x ≠ y) :
    4 * (∑ i, x i ^ 3 * y i) + 4 * (∑ i, x i * y i ^ 3) <
      (∑ i, x i ^ 4) + (∑ i, y i ^ 4) + 6 * (∑ i, x i ^ 2 * y i ^ 2) := by
  have hle (u v : ℤ) :
      4 * (u ^ 3 * v) + 4 * (u * v ^ 3) ≤
        u ^ 4 + v ^ 4 + 6 * (u ^ 2 * v ^ 2) := by
    nlinarith only [sq_nonneg ((u - v) ^ 2)]
  have hlt (u v : ℤ) (h : u ≠ v) :
      4 * (u ^ 3 * v) + 4 * (u * v ^ 3) <
        u ^ 4 + v ^ 4 + 6 * (u ^ 2 * v ^ 2) := by
    have hh := sq_pos_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    nlinarith only [hh]
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := not_forall.mp (fun h => hne (funext h))
  have hs := Finset.sum_lt_sum (s := Finset.univ)
    (fun i _ => hle (x i) (y i))
    ⟨j, Finset.mem_univ j, hlt (x j) (y j) hj⟩
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs


/-- The three strict estimates needed for distinct positive, equal-level tuples. -/
lemma positive_quartic_bounds (x y : Fin 4 → ℕ) (n : ℕ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxn : ∑ i, x i ^ 4 = n) (hyn : ∑ i, y i ^ 4 = n) (hne : x ≠ y) :
    (4 * (∑ i, x i ^ 3 * y i) < 4 * n) ∧
    (4 * (∑ i, x i * y i ^ 3) < 4 * n) ∧
    (4 * (∑ i, x i ^ 3 * y i) + 4 * (∑ i, x i * y i ^ 3) <
      2 * n + 6 * (∑ i, x i ^ 2 * y i ^ 2)) ∧
    (2 * (∑ i, x i ^ 2 * y i ^ 2) <
      (∑ i, x i ^ 3 * y i) + ∑ i, x i * y i ^ 3) := by
  have hxZ (i) : (0 : ℤ) < x i := by exact_mod_cast hx i
  have hyZ (i) : (0 : ℤ) < y i := by exact_mod_cast hy i
  have hxnZ : (∑ i, (x i : ℤ) ^ 4) = n := by exact_mod_cast hxn
  have hynZ : (∑ i, (y i : ℤ) ^ 4) = n := by exact_mod_cast hyn
  have hneZ : (fun i => (x i : ℤ)) ≠ (fun i => (y i : ℤ)) := by
    intro h
    apply hne
    funext i
    exact_mod_cast congrFun h i
  have hA := strict_young_sum _ _ hxZ hyZ hneZ
  have hC := strict_young_sum _ _ hyZ hxZ (Ne.symm hneZ)
  have hD := strict_quartic_difference_sum _ _ hneZ
  have hB := strict_mixed_square_sum _ _ hxZ hyZ hneZ
  rw [hxnZ, hynZ] at hA hC hD
  have hA' : 4 * (∑ i, (x i : ℤ) ^ 3 * y i) < 4 * (n : ℤ) := by
    linarith only [hA]
  have hC' : 4 * (∑ i, (y i : ℤ) ^ 3 * x i) < 4 * (n : ℤ) := by
    linarith only [hC]
  have hC'' : 4 * (∑ i, (x i : ℤ) * y i ^ 3) < 4 * (n : ℤ) := by
    simpa only [mul_comm] using hC'
  have hD' : 4 * (∑ i, (x i : ℤ) ^ 3 * y i) +
      4 * (∑ i, (x i : ℤ) * y i ^ 3) <
      2 * (n : ℤ) + 6 * (∑ i, (x i : ℤ) ^ 2 * y i ^ 2) := by
    linarith only [hD]
  exact ⟨by exact_mod_cast hA', by exact_mod_cast hC'',
    by exact_mod_cast hD', by exact_mod_cast hB⟩

/-- Rigidity when the common level is not divisible by 16. -/
lemma quartic_rigidity_primitive (n : ℕ) (x y : Fin 4 → ℕ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxn : ∑ i, x i ^ 4 = n) (hyn : ∑ i, y i ^ 4 = n)
    (hA : n ∣ 4 * (∑ i, x i ^ 3 * y i))
    (hB : n ∣ 6 * (∑ i, x i ^ 2 * y i ^ 2))
    (hC : n ∣ 4 * (∑ i, x i * y i ^ 3))
    (hn : n % 16 ≠ 0) : x = y := by
  by_contra hne
  obtain ⟨hAl, hCl, hDl, hBl⟩ := positive_quartic_bounds x y n hx hy hxn hyn hne
  have hnpos : 0 < n := by
    rw [← hxn]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨0, Finset.mem_univ _, pow_pos (hx 0) 4⟩
  have hApos : 0 < ∑ i, x i ^ 3 * y i :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨0, Finset.mem_univ _, mul_pos (pow_pos (hx 0) 3) (hy 0)⟩
  have hCpos : 0 < ∑ i, x i * y i ^ 3 :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨0, Finset.mem_univ _, mul_pos (hx 0) (pow_pos (hy 0) 3)⟩
  have hnle : n % 16 ≤ 4 := by
    rw [← hxn]
    exact quartic_sum_mod_sixteen_le x
  have hpar (hn4 : n % 16 = 4) :
      (∑ i, x i ^ 3 * y i) % 2 = 0 ∧ (∑ i, x i * y i ^ 3) % 2 = 0 := by
    have hxo := all_odd_of_quartic_mod_sixteen_four x (by rwa [hxn])
    have hyo := all_odd_of_quartic_mod_sixteen_four y (by rwa [hyn])
    constructor
    · simpa only [pow_one] using mixed_sum_even_of_all_odd x y hxo hyo 3 1
    · simpa only [pow_one] using mixed_sum_even_of_all_odd x y hxo hyo 1 3
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  have hap : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    simp only [ha0, mul_zero] at ha
    omega
  have hcp : 0 < c := by
    by_contra h
    have hc0 : c = 0 := by omega
    simp only [hc0, mul_zero] at hc
    omega
  have halt : a < 4 := by
    apply (Nat.mul_lt_mul_left hnpos).mp
    nlinarith only [ha, hAl]
  have hclt : c < 4 := by
    apply (Nat.mul_lt_mul_left hnpos).mp
    nlinarith only [hc, hCl]
  have ha2 := small_quotient_eq_two hn hnle (fun h => (hpar h).1) ha hap halt
  have hc2 := small_quotient_eq_two hn hnle (fun h => (hpar h).2) hc hcp hclt
  rw [ha2] at ha
  rw [hc2] at hc
  have hbgt : 2 < b := by
    apply (Nat.mul_lt_mul_left hnpos).mp
    nlinarith only [ha, hb, hc, hDl]
  have hblt : b < 3 := by
    apply (Nat.mul_lt_mul_left hnpos).mp
    nlinarith only [ha, hb, hc, hBl]
  omega


/-- Removing a common factor 2 scales every degree-four mixed sum by 16. -/
lemma mixed_sum_scale_two (x y x' y' : Fin 4 → ℕ)
    (hx : ∀ i, x i = 2 * x' i) (hy : ∀ i, y i = 2 * y' i)
    (p q : ℕ) (hpq : p + q = 4) :
    (∑ i, x i ^ p * y i ^ q) = 16 * (∑ i, x' i ^ p * y' i ^ q) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hx i, hy i, mul_pow, mul_pow]
  calc
    (2 ^ p * x' i ^ p) * (2 ^ q * y' i ^ q) =
        2 ^ (p + q) * (x' i ^ p * y' i ^ q) := by rw [pow_add]; ring
    _ = 16 * (x' i ^ p * y' i ^ q) := by rw [hpq]; norm_num

/-- Positive quartic integrality rigidity in four coordinates.

This is the positive equal-level integrality lemma, not a counting estimate.
The divisibility hypotheses are exactly the three mixed-coefficient
integrality conditions for the normalized quartic pencil.
-/
theorem quartic_rigidity (n : ℕ) (x y : Fin 4 → ℕ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxn : n = ∑ i, x i ^ 4) (hyn : n = ∑ i, y i ^ 4)
    (hA : n ∣ 4 * (∑ i, x i ^ 3 * y i))
    (hB : n ∣ 6 * (∑ i, x i ^ 2 * y i ^ 2))
    (hC : n ∣ 4 * (∑ i, x i * y i ^ 3)) : x = y := by
  symm at hxn hyn
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hn : n % 16 = 0
    · have hxe := all_even_of_quartic_mod_sixteen_zero x (by rwa [hxn])
      have hye := all_even_of_quartic_mod_sixteen_zero y (by rwa [hyn])
      let x' : Fin 4 → ℕ := fun i => x i / 2
      let y' : Fin 4 → ℕ := fun i => y i / 2
      have ex (i) : x i = 2 * x' i := by
        have h := Nat.mod_add_div (x i) 2
        have he := hxe i
        dsimp [x']
        omega
      have ey (i) : y i = 2 * y' i := by
        have h := Nat.mod_add_div (y i) 2
        have he := hye i
        dsimp [y']
        omega
      have hx' (i) : 0 < x' i := by have := hx i; have := ex i; omega
      have hy' (i) : 0 < y' i := by have := hy i; have := ey i; omega
      let m : ℕ := ∑ i, x' i ^ 4
      have sx : (∑ i, x i ^ 4) = 16 * m := by
        simpa only [pow_zero, mul_one] using
          mixed_sum_scale_two x y x' y' ex ey 4 0 (by decide)
      have sy : (∑ i, y i ^ 4) = 16 * (∑ i, y' i ^ 4) := by
        simpa only [pow_zero, one_mul] using
          mixed_sum_scale_two x y x' y' ex ey 0 4 (by decide)
      have hnm : n = 16 * m := hxn.symm.trans sx
      have hym : (∑ i, y' i ^ 4) = m := by omega
      have hmpos : 0 < m := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨0, Finset.mem_univ _, pow_pos (hx' 0) 4⟩
      have hmn : m < n := by omega
      have descend (k p q : ℕ) (hpq : p + q = 4)
          (hd : n ∣ k * (∑ i, x i ^ p * y i ^ q)) :
          m ∣ k * (∑ i, x' i ^ p * y' i ^ q) := by
        rw [hnm, mixed_sum_scale_two x y x' y' ex ey p q hpq] at hd
        apply Nat.dvd_of_mul_dvd_mul_left (k := 16) (by decide)
        simpa only [mul_assoc, mul_left_comm] using hd
      have hA' : m ∣ 4 * (∑ i, x' i ^ 3 * y' i) := by
        simpa only [pow_one] using
          descend 4 3 1 (by decide) (by simpa only [pow_one] using hA)
      have hB' : m ∣ 6 * (∑ i, x' i ^ 2 * y' i ^ 2) :=
        descend 6 2 2 (by decide) hB
      have hC' : m ∣ 4 * (∑ i, x' i * y' i ^ 3) := by
        simpa only [pow_one] using
          descend 4 1 3 (by decide) (by simpa only [pow_one] using hC)
      have heq : x' = y' := ih m hmn x' y' hx' hy' rfl hym hA' hB' hC'
      funext i
      rw [ex i, ey i, congrFun heq i]
    · exact quartic_rigidity_primitive n x y hx hy hxn hyn hA hB hC hn

end Erdos322Aux
