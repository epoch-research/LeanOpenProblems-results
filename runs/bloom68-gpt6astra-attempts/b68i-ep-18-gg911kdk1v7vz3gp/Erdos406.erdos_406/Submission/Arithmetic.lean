import Mathlib

set_option backward.isDefEq.respectTransparency false

/-!
# Moving-depth arithmetic obstructions for Erdős 406

Unconditional partial results toward Erdős 406. This file does not prove
finiteness for arbitrary exponents.
-/

namespace Erdos406.Arithmetic

/-- Digit positions are zero based, starting with the units digit. -/
def digit (n j : ℕ) : ℕ := n / 3 ^ j % 3

lemma two_mem_digits_of_digit_eq_two {n j : ℕ} (h : digit n j = 2) :
    2 ∈ Nat.digits 3 n := by
  have hg : (Nat.digits 3 n).getD j 0 = 2 := by
    simpa [digit] using (Nat.getD_digits n j (by decide : 2 ≤ 3)).trans h
  have hj : j < (Nat.digits 3 n).length := by
    by_contra hn
    have hz : (Nat.digits 3 n).getD j 0 = 0 := by
      simp [List.getD, List.getElem?_eq_none (by omega : (Nat.digits 3 n).length ≤ j)]
    omega
  have he : (Nat.digits 3 n)[j] = 2 := by
    simpa only [List.getElem_eq_getD 0] using hg
  exact he ▸ List.getElem_mem hj

lemma digit_eq_of_modEq {n m j : ℕ}
    (h : n ≡ m [MOD 3 ^ (j + 1)]) : digit n j = digit m j := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  simpa [pow_succ] using congrArg (fun t => t / 3 ^ j) h

/-- Integer normalized odd cube powers: `(2^(3^r)+1)/3^(r+1)`. -/
def v : ℕ → ℤ
  | 0 => 1
  | r + 1 => v r - 3 ^ (r + 1) * v r ^ 2 + 3 ^ (2 * r + 1) * v r ^ 3

lemma v_spec (r : ℕ) : (2 : ℤ) ^ (3 ^ r) + 1 = 3 ^ (r + 1) * v r := by
  induction r with
  | zero => norm_num [v]
  | succ r ih =>
    have hp : (2 : ℤ) ^ (3 ^ r) = 3 ^ (r + 1) * v r - 1 := by omega
    rw [show (3 : ℕ) ^ (r + 1) = 3 ^ r * 3 by rw [pow_succ], pow_mul, hp, v]
    rw [show 2 * r = r * 2 by omega]
    simp only [pow_add, pow_mul]
    ring

lemma v_step_mod (C r : ℕ) (hC : C ≤ r + 1) :
    v (r + 1) ≡ v r [ZMOD (3 : ℤ) ^ C] := by
  apply Int.modEq_of_dvd
  change (3 : ℤ) ^ C ∣ v r -
    (v r - 3 ^ (r + 1) * v r ^ 2 + 3 ^ (2 * r + 1) * v r ^ 3)
  have h₁ : (3 : ℤ) ^ C ∣ 3 ^ (r + 1) * v r ^ 2 :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 hC) _
  have h₂ : (3 : ℤ) ^ C ∣ 3 ^ (2 * r + 1) * v r ^ 3 :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
  have he : v r - (v r - 3 ^ (r + 1) * v r ^ 2 + 3 ^ (2 * r + 1) * v r ^ 3) =
      3 ^ (r + 1) * v r ^ 2 - 3 ^ (2 * r + 1) * v r ^ 3 := by ring
  rw [he]
  exact dvd_sub h₁ h₂

lemma v_stable (C b t : ℕ) (hC : C ≤ b + 1) :
    v (b + t) ≡ v b [ZMOD (3 : ℤ) ^ C] := by
  induction t with
  | zero => simp
  | succ t ih =>
    exact (v_step_mod C (b + t) (by omega)).trans ih

lemma v_mod_twentySeven {b : ℕ} (hb : 2 ≤ b) : v b ≡ 19 [ZMOD 27] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact (v_stable 3 2 t (by decide)).trans (by norm_num [v, Int.ModEq])

lemma v_mod_twoFortyThree {b : ℕ} (hb : 4 ≤ b) : v b ≡ 154 [ZMOD 243] := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact (v_stable 5 4 t (by decide)).trans (by norm_num [v, Int.ModEq])

lemma inverse_first_order {R : Type*} [CommRing R] (n x : R)
    (h : n * (-1 + x) = -1) (hx : x ^ 2 = 0) : n = 1 + x := by
  linear_combination -(1 + x) * h + n * hx

lemma three_pow_zmod_zero {m e : ℕ} (h : m ≤ e) :
    (3 : ZMod (3 ^ m)) ^ e = 0 := by
  have hz := (ZMod.natCast_eq_zero_iff (3 ^ e) (3 ^ m)).mpr (pow_dvd_pow 3 h)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz

/-- A genuinely moving-depth, two-parameter congruence. -/
theorem block_interior_congruence (b d : ℕ) (hb : 2 ≤ b) (hd : 3 ≤ d) :
    2 ^ (3 ^ (b + d) - 3 ^ b) ≡ 1 + 19 * 3 ^ (b + 1) [MOD 3 ^ (b + 4)] := by
  let R := ZMod (3 ^ (b + 4))
  have hs (r : ℕ) : (2 : R) ^ (3 ^ r) + 1 = 3 ^ (r + 1) * (v r : R) := by
    have h := congrArg (fun z : ℤ => (z : R)) (v_spec r)
    rw [Int.cast_add, Int.cast_one] at h
    rw [Int.cast_mul (α := R) ((3 : ℤ) ^ (r + 1)) (v r)] at h
    simpa only [Int.cast_pow, Int.cast_ofNat] using h
  have hV : (3 : ℤ) ^ (b + 1) * v b ≡
      (3 : ℤ) ^ (b + 1) * 19 [ZMOD (3 : ℤ) ^ (b + 4)] := by
    have h := (v_mod_twentySeven hb).mul_left' (c := (3 : ℤ) ^ (b + 1))
    have hm : (3 : ℤ) ^ (b + 1) * 27 = 3 ^ (b + 4) := by
      simp only [pow_add]
      norm_num
      ring
    rwa [hm] at h
  have hVc : (3 : R) ^ (b + 1) * (v b : R) = (3 : R) ^ (b + 1) * 19 := by
    have h := (ZMod.intCast_eq_intCast_iff
      ((3 : ℤ) ^ (b + 1) * v b) ((3 : ℤ) ^ (b + 1) * 19) (3 ^ (b + 4))).mpr
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hV)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
  have hbase : (2 : R) ^ (3 ^ b) = -1 + 19 * (3 : R) ^ (b + 1) := by
    have h := hs b
    rw [hVc] at h
    linear_combination h
  have hlarge : (2 : R) ^ (3 ^ (b + d)) = -1 := by
    have h := hs (b + d)
    have hz : (3 : R) ^ (b + d + 1) = 0 := three_pow_zmod_zero (by omega)
    rw [hz, zero_mul] at h
    linear_combination h
  have hle : (3 : ℕ) ^ b ≤ 3 ^ (b + d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hprod : (2 : R) ^ (3 ^ (b + d) - 3 ^ b) *
      (-1 + 19 * (3 : R) ^ (b + 1)) = -1 := by
    rw [← hbase, ← pow_add, Nat.sub_add_cancel hle, hlarge]
  have hsq : (19 * (3 : R) ^ (b + 1)) ^ 2 = 0 := by
    rw [mul_pow, ← pow_mul,
      three_pow_zmod_zero (by omega : b + 4 ≤ (b + 1) * 2), mul_zero]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact inverse_first_order _ _ hprod hsq

/-- All exponents with one block of at least three ternary `2`s after at
least two trailing zeroes have a forced `2` at position `b+3`. -/
theorem block_interior_digit (b d : ℕ) (hb : 2 ≤ b) (hd : 3 ≤ d) :
    digit (2 ^ (3 ^ (b + d) - 3 ^ b)) (b + 3) = 2 := by
  have h := block_interior_congruence b d hb hd
  rw [digit_eq_of_modEq (j := b + 3) (by simpa [Nat.add_assoc] using h)]
  unfold digit
  have hp : 0 < (3 : ℕ) ^ (b + 1) := pow_pos (by decide) _
  have he : (3 : ℕ) ^ (b + 3) = 9 * 3 ^ (b + 1) := by
    rw [show b + 3 = (b + 1) + 2 by omega, pow_add]
    ring
  have hdiv : (1 + 19 * (3 : ℕ) ^ (b + 1)) / 3 ^ (b + 3) = 2 := by
    apply Nat.div_eq_of_lt_le <;> rw [he] <;> omega
  rw [hdiv]

theorem block_interior_has_two (b d : ℕ) (hb : 2 ≤ b) (hd : 3 ≤ d) :
    2 ∈ Nat.digits 3 (2 ^ (3 ^ (b + d) - 3 ^ b)) :=
  two_mem_digits_of_digit_eq_two (block_interior_digit b d hb hd)

/-- Positive normalized cubing, with arbitrary starting coefficient. -/
def u (a : ℕ) : ℕ → ℕ
  | 0 => a
  | r + 1 => u a r + 3 ^ (r + 1) * u a r ^ 2 + 3 ^ (2 * r + 1) * u a r ^ 3

lemma u_spec (a r : ℕ) : (1 + 3 * a) ^ (3 ^ r) = 1 + 3 ^ (r + 1) * u a r := by
  induction r with
  | zero => simp [u]
  | succ r ih =>
    rw [show (3 : ℕ) ^ (r + 1) = 3 ^ r * 3 by rw [pow_succ], pow_mul, ih, u]
    rw [show 2 * r = r * 2 by omega]
    simp only [pow_add, pow_mul]
    ring

lemma u_step_mod (a C r : ℕ) (hC : C ≤ r + 1) :
    u a (r + 1) ≡ u a r [MOD 3 ^ C] := by
  have h₁ : 3 ^ (r + 1) * u a r ^ 2 ≡ 0 [MOD 3 ^ C] :=
    (dvd_mul_of_dvd_left (pow_dvd_pow 3 hC) _).modEq_zero_nat
  have h₂ : 3 ^ (2 * r + 1) * u a r ^ 3 ≡ 0 [MOD 3 ^ C] :=
    (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : C ≤ 2 * r + 1)) _).modEq_zero_nat
  simpa only [u, add_zero] using ((Nat.ModEq.refl (u a r)).add h₁).add h₂

lemma u_stable (a C b t : ℕ) (hC : C ≤ b + 1) :
    u a (b + t) ≡ u a b [MOD 3 ^ C] := by
  induction t with
  | zero => exact Nat.ModEq.refl _
  | succ t ih => exact (u_step_mod a C (b + t) (by omega)).trans ih

lemma digit_scaled_one (r e x : ℕ) :
    digit (1 + 3 ^ (r + 1) * x) (r + 1 + e) = digit x e := by
  unfold digit
  rw [pow_add (3 : ℕ) (r + 1) e, ← Nat.div_div_eq_div_mul]
  have hp : 1 < (3 : ℕ) ^ (r + 1) := Nat.one_lt_pow (by omega) (by decide)
  have hdiv : (1 + 3 ^ (r + 1) * x) / 3 ^ (r + 1) = x := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, zero_add]
  rw [hdiv]

/-- The supplied one-place family, checked here as a boundary of the larger theorem. -/
theorem two_times_three_pow_digit (b : ℕ) (hb : 1 ≤ b) :
    digit (2 ^ (2 * 3 ^ b)) (b + 2) = 2 := by
  have hs : 2 ^ (2 * 3 ^ b) = 1 + 3 ^ (b + 1) * u 1 b := by
    simpa only [pow_mul, show 2 ^ 2 = 1 + 3 * 1 by decide] using u_spec 1 b
  have hu : u 1 b ≡ 7 [MOD 9] := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
    exact (u_stable 1 2 1 t (by decide)).trans (by norm_num [u, Nat.ModEq])
  rw [hs, show b + 2 = b + 1 + 1 by omega, digit_scaled_one]
  rw [digit_eq_of_modEq (j := 1) hu]
  rfl

/-- New scaled `8` ray; the two small positive scales are separate finite certificates. -/
theorem eight_times_three_pow_digit (b : ℕ) (hb : 3 ≤ b) :
    digit (2 ^ (8 * 3 ^ b)) (b + 4) = 2 := by
  have hs : 2 ^ (8 * 3 ^ b) = 1 + 3 ^ (b + 1) * u 85 b := by
    simpa only [pow_mul, show 2 ^ 8 = 1 + 3 * 85 by decide] using u_spec 85 b
  have hu : u 85 b ≡ 64 [MOD 81] := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
    exact (u_stable 85 4 3 t (by decide)).trans (by norm_num [u, Nat.ModEq])
  rw [hs, show b + 4 = b + 1 + 3 by omega, digit_scaled_one]
  rw [digit_eq_of_modEq (j := 3) hu]
  rfl

/-- Transfer a normalized odd-cube congruence through a fixed power-of-two denominator. -/
lemma boundary_quotient_congruence (r t C z q R : ℕ) (ht : t ≤ 3 ^ r)
    (hv : v r ≡ (z : ℤ) [ZMOD (3 : ℤ) ^ C])
    (hR : 2 ^ t * R + 1 = 3 ^ (r + 1) * (z + 3 ^ C * q)) :
    2 ^ (3 ^ r - t) ≡ R [MOD 3 ^ (r + 1 + C)] := by
  have hc : Nat.Coprime (3 ^ (r + 1 + C)) (2 ^ t) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  apply Nat.ModEq.cancel_left_of_coprime (c := 2 ^ t) hc
  apply Nat.ModEq.add_right_cancel' 1
  have hleft : 2 ^ t * 2 ^ (3 ^ r - t) + 1 ≡ 3 ^ (r + 1) * z
      [MOD 3 ^ (r + 1 + C)] := by
    rw [← pow_add, Nat.add_sub_of_le ht]
    have h := hv.mul_left' (c := (3 : ℤ) ^ (r + 1))
    rw [← pow_add, ← v_spec] at h
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact h
  have hright : 2 ^ t * R + 1 ≡ 3 ^ (r + 1) * z
      [MOD 3 ^ (r + 1 + C)] := by
    rw [hR, pow_add (3 : ℕ) (r + 1) C, Nat.mul_add,
      ← Nat.mul_assoc (3 ^ (r + 1)) (3 ^ C) q]
    simp [Nat.ModEq]
  exact hleft.trans hright.symm

/-- The known unshifted block boundary, with an explicit position. -/
theorem three_pow_sub_one_digit (r : ℕ) (hr : 4 ≤ r) :
    digit (2 ^ (3 ^ r - 1)) (r + 5) = 2 := by
  let S := 3 ^ (r + 1)
  let R := (397 * S - 1) / 2
  have hS : S % 2 = 1 := by simp [S, Nat.pow_mod]
  have hp : 0 < S := pow_pos (by decide) _
  have hR : 2 ^ 1 * R + 1 = 3 ^ (r + 1) * (154 + 3 ^ 5 * 1) := by
    change 2 * ((397 * S - 1) / 2) + 1 = S * 397
    omega
  have h := boundary_quotient_congruence r 1 5 154 1 R
    (Nat.one_le_pow _ _ (by decide)) (v_mod_twoFortyThree hr) hR
  rw [digit_eq_of_modEq (j := r + 5) (by simpa [Nat.add_assoc] using h)]
  unfold digit R
  rw [Nat.div_div_eq_div_mul]
  have he : (3 : ℕ) ^ (r + 5) = 81 * S := by
    dsimp [S]
    rw [show r + 5 = (r + 1) + 4 by omega, pow_add (3 : ℕ) (r + 1) 4]
    ring
  rw [he]
  have hdiv : (397 * S - 1) / (2 * (81 * S)) = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hdiv]

/-- New boundary `k=3^r-3`, even `r`. -/
theorem three_pow_sub_three_even_digit (r : ℕ) (hr : 2 ≤ r) (heven : r % 2 = 0) :
    digit (2 ^ (3 ^ r - 3)) (r + 1) = 2 := by
  let S := 3 ^ (r + 1)
  let R := (19 * S - 1) / 8
  have hS : S % 8 = 3 := by
    dsimp [S]
    rw [show r + 1 = 2 * (r / 2) + 1 by omega]
    simp [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have hp : 0 < S := pow_pos (by decide) _
  have hR : 2 ^ 3 * R + 1 = 3 ^ (r + 1) * (1 + 3 ^ 1 * 6) := by
    change 8 * ((19 * S - 1) / 8) + 1 = S * 19
    omega
  have hv : v r ≡ (1 : ℤ) [ZMOD (3 : ℤ) ^ 1] := by
    simpa [v] using v_stable 1 0 r (by decide)
  have ht : 3 ≤ (3 : ℕ) ^ r := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ r by omega)
  have h := boundary_quotient_congruence r 3 1 1 6 R ht hv hR
  rw [digit_eq_of_modEq (j := r + 1) h]
  unfold digit R
  rw [Nat.div_div_eq_div_mul]
  change (19 * S - 1) / (8 * S) % 3 = 2
  have hdiv : (19 * S - 1) / (8 * S) = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hdiv]

/-- New boundary `k=3^r-3`, odd `r` beyond the finite exception `r=3`. -/
theorem three_pow_sub_three_odd_digit (r : ℕ) (hr : 5 ≤ r) (hodd : r % 2 = 1) :
    digit (2 ^ (3 ^ r - 3)) (r + 5) = 2 := by
  let S := 3 ^ (r + 1)
  let R := (1369 * S - 1) / 8
  have hS : S % 8 = 1 := by
    dsimp [S]
    rw [show r + 1 = 2 * (r / 2 + 1) by omega]
    simp [pow_mul, Nat.pow_mod]
  have hp : 0 < S := pow_pos (by decide) _
  have hR : 2 ^ 3 * R + 1 = 3 ^ (r + 1) * (154 + 3 ^ 5 * 5) := by
    change 8 * ((1369 * S - 1) / 8) + 1 = S * 1369
    omega
  have ht : 3 ≤ (3 : ℕ) ^ r := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ r by omega)
  have h := boundary_quotient_congruence r 3 5 154 5 R ht
    (v_mod_twoFortyThree (by omega)) hR
  rw [digit_eq_of_modEq (j := r + 5) (by simpa [Nat.add_assoc] using h)]
  unfold digit R
  rw [Nat.div_div_eq_div_mul]
  have he : (3 : ℕ) ^ (r + 5) = 81 * S := by
    dsimp [S]
    rw [show r + 5 = (r + 1) + 4 by omega, pow_add (3 : ℕ) (r + 1) 4]
    ring
  rw [he]
  have hdiv : (1369 * S - 1) / (8 * (81 * S)) = 2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hdiv]

/-- A forced digit in logarithmic depth for every nonexceptional single-block exponent. -/
theorem single_block_digit_certificate (a b : ℕ) (hab : b ≤ a)
    (hne : ¬ (a = b ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0))) :
    ∃ j ≤ a + 7, digit (2 ^ (3 ^ a - 3 ^ b)) j = 2 := by
  by_cases hb0 : b = 0
  · subst b
    have ha : 3 ≤ a := by omega
    by_cases ha3 : a = 3
    · subst a
      exact ⟨10, by decide, by norm_num [digit]⟩
    · exact ⟨a + 5, by omega, by simpa using three_pow_sub_one_digit a (by omega)⟩
  by_cases hb1 : b = 1
  · subst b
    have ha : 2 ≤ a := by omega
    by_cases ha3 : a = 3
    · subst a
      exact ⟨10, by decide, by norm_num [digit]⟩
    by_cases heven : a % 2 = 0
    · exact ⟨a + 1, by omega, by simpa using three_pow_sub_three_even_digit a ha heven⟩
    · have hodd : a % 2 = 1 := by omega
      have ha5 : 5 ≤ a := by omega
      exact ⟨a + 5, by omega, by simpa using three_pow_sub_three_odd_digit a ha5 hodd⟩
  have hb : 2 ≤ b := by omega
  have hlt : b < a := by omega
  by_cases ha1 : a = b + 1
  · subst a
    have he : (3 : ℕ) ^ (b + 1) - 3 ^ b = 2 * 3 ^ b := by rw [pow_succ]; omega
    exact ⟨b + 2, by omega, by rw [he]; exact two_times_three_pow_digit b (by omega)⟩
  by_cases ha2 : a = b + 2
  · subst a
    have he : (3 : ℕ) ^ (b + 2) - 3 ^ b = 8 * 3 ^ b := by
      rw [pow_add]
      norm_num
      omega
    by_cases hb2 : b = 2
    · subst b
      exact ⟨11, by decide, by norm_num [digit]⟩
    · exact ⟨b + 4, by omega, by rw [he]; exact eight_times_three_pow_digit b (by omega)⟩
  have hd : 3 ≤ a - b := by omega
  have ha : a = b + (a - b) := by omega
  exact ⟨b + 3, by omega, by simpa only [← ha] using block_interior_digit b (a - b) hb hd⟩

/-- Complete classification of `k=3^a-3^b`. The global Erdős problem is not asserted. -/
theorem single_block_classification (a b : ℕ) (hab : b ≤ a) :
    (Nat.digits 3 (2 ^ (3 ^ a - 3 ^ b)) ⊆ [0, 1]) ↔
      a = b ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) := by
  constructor
  · intro hg
    by_contra hn
    obtain ⟨j, _, hj⟩ := single_block_digit_certificate a b hab hn
    have hf := hg (two_mem_digits_of_digit_eq_two hj)
    simp at hf
  · rintro (hab | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · subst a
      simp only [Nat.sub_self, pow_zero]
      decide
    · subst a; subst b; decide
    · subst a; subst b; decide

/-- First-order binomial identity in a ring with a square-zero increment. -/
lemma square_zero_one_add_pow {R : Type*} [CommRing R] (x : R) (t : ℕ) (hx : x ^ 2 = 0) :
    (1 + x) ^ t = 1 + (t : R) * x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    linear_combination (t : R) * hx

/-- Exact linearized moving window, uniformly in the integer mantissa `t`. -/
theorem moving_window_linearization (w r t : ℕ) (hr : w ≤ r) :
    2 ^ (2 * t * 3 ^ r) ≡ 1 + 3 ^ (r + 1) * (t * u 1 w)
      [MOD 3 ^ (r + w + 2)] := by
  have hfirst : 2 ^ (2 * t * 3 ^ r) ≡ 1 + 3 ^ (r + 1) * (t * u 1 r)
      [MOD 3 ^ (r + w + 2)] := by
    let R := ZMod (3 ^ (r + w + 2))
    have hs : (2 : R) ^ (2 * 3 ^ r) = 1 + (3 : R) ^ (r + 1) * (u 1 r : R) := by
      have h := congrArg (fun n : ℕ => (n : R)) (u_spec 1 r)
      push_cast at h
      rw [Nat.cast_mul (α := R) (3 ^ (r + 1)) (u 1 r), Nat.cast_pow, Nat.cast_ofNat] at h
      simpa only [pow_mul, show (2 : R) ^ 2 = 4 by ring] using h
    have hx : ((3 : R) ^ (r + 1) * (u 1 r : R)) ^ 2 = 0 := by
      rw [mul_pow, ← pow_mul,
        three_pow_zmod_zero (by omega : r + w + 2 ≤ (r + 1) * 2), zero_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [show 2 * t * 3 ^ r = (2 * 3 ^ r) * t by ring, pow_mul, hs,
      square_zero_one_add_pow _ t hx]
    ring
  have hu : u 1 r ≡ u 1 w [MOD 3 ^ (w + 1)] := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    exact u_stable 1 (w + 1) w s (by omega)
  have hlift := ((hu.mul_left t).mul_left' (3 ^ (r + 1))).add_left 1
  have hm : (3 : ℕ) ^ (r + 1) * 3 ^ (w + 1) = 3 ^ (r + w + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hm] at hlift
  exact hfirst.trans hlift

lemma u_one_mod_three (r : ℕ) : u 1 r % 3 = 1 := by
  have h := u_stable 1 1 0 r (by decide)
  simpa [Nat.ModEq, u] using h

/-- A global limitation of bounded-width, moving-depth carry searches.
For every width `w+1` there is a single nonzero unit mantissa `t`, such that
ALL scales `r ≥ w` have residue `1+3^(r+1)` through depth `r+w+2`.
This is not a counterexample to finiteness: higher digits are unrestricted. -/
theorem arbitrarily_wide_clean_windows (w : ℕ) :
    ∃ t : ℕ, 0 < t ∧ t < 3 ^ (w + 1) ∧ t % 3 = 1 ∧
      ∀ r : ℕ, w ≤ r →
        2 ^ (2 * t * 3 ^ r) % 3 ^ (r + w + 2) = 1 + 3 ^ (r + 1) := by
  have hc3 : Nat.Coprime (u 1 w) 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    rw [u_one_mod_three] at hz
    omega
  have hc : Nat.Coprime (u 1 w) (3 ^ (w + 1)) := hc3.pow_right _
  let t : ℕ := ((u 1 w : ZMod (3 ^ (w + 1)))⁻¹).val
  have hp : 0 < (3 : ℕ) ^ (w + 1) := pow_pos (by decide) _
  have : NeZero ((3 : ℕ) ^ (w + 1)) := ⟨by omega⟩
  have htlt : t < 3 ^ (w + 1) := ZMod.val_lt _
  have htinv : t * u 1 w ≡ 1 [MOD 3 ^ (w + 1)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact ZMod.val_inv_mul hc
  have htmod : t % 3 = 1 := by
    have h := htinv.of_dvd (dvd_pow_self 3 (by omega : w + 1 ≠ 0))
    simpa [Nat.ModEq, Nat.mul_mod, u_one_mod_three] using h
  refine ⟨t, by omega, htlt, htmod, ?_⟩
  intro r hr
  have h := moving_window_linearization w r t hr
  have hlast := (htinv.mul_left' (3 ^ (r + 1))).add_left 1
  have hm : (3 : ℕ) ^ (r + 1) * 3 ^ (w + 1) = 3 ^ (r + w + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hm, mul_one] at hlast
  have hfinal := h.trans hlast
  have hS : 1 < (3 : ℕ) ^ (r + 1) := Nat.one_lt_pow (by omega) (by decide)
  have hC : 3 ≤ (3 : ℕ) ^ (w + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ w + 1 by omega)
  have hlt : 1 + (3 : ℕ) ^ (r + 1) < 3 ^ (r + w + 2) := by
    rw [← hm]
    nlinarith
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hfinal

lemma clean_window_residue_digits (r : ℕ) :
    Nat.digits 3 (1 + 3 ^ (r + 1)) = 1 :: (List.replicate r 0 ++ [1]) := by
  rw [pow_succ']
  rw [Nat.digits_add 3 (by decide) 1 (3 ^ r) (by decide) (Or.inl (by decide))]
  have h := Nat.digits_base_pow_mul (b := 3) (k := r) (m := 1) (by decide) (by decide)
  simpa using h

end Erdos406.Arithmetic

