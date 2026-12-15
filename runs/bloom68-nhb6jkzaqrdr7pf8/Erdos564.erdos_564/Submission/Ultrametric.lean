import FormalConjecturesUtil

/-!
# Ultrametric and Bitwise Properties on `ℕ`
-/

namespace Erdos564

/-- Most significant 1-bit of a natural number (`0` for `0`). -/
noncomputable def msb (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else (Nat.exists_most_significant_bit h).choose

lemma msb_zero : msb 0 = 0 := dif_pos rfl

lemma testBit_msb {n : ℕ} (h : n ≠ 0) : n.testBit (msb n) = true := by
   simp only [msb, dif_neg h]
   exact (Nat.exists_most_significant_bit h).choose_spec.1

lemma testBit_eq_false_of_msb_lt {n j : ℕ} (h : n ≠ 0) (hj : msb n < j) :
    n.testBit j = false := by
  simp only [msb, dif_neg h] at hj
  exact (Nat.exists_most_significant_bit h).choose_spec.2 j hj

lemma le_msb_of_testBit {n j : ℕ} (hj : n.testBit j = true) : j ≤ msb n := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hj
  by_contra! hlt
  have hfalse := testBit_eq_false_of_msb_lt hn hlt
  rw [hj] at hfalse
  contradiction

lemma msb_eq_iff {n i : ℕ} (h : n ≠ 0) :
    msb n = i ↔ n.testBit i = true ∧ ∀ j, i < j → n.testBit j = false := by
  constructor
  · rintro rfl
    exact ⟨testBit_msb h, fun j hj => testBit_eq_false_of_msb_lt h hj⟩
  · rintro ⟨hi, hhi⟩
    have h1 : i ≤ msb n := le_msb_of_testBit hi
    have h2 : msb n ≤ i := by
      by_contra! hlt
      have hfalse := hhi (msb n) hlt
      rw [testBit_msb h] at hfalse
      contradiction
    omega

lemma msb_lt_of_lt_two_pow {n M : ℕ} (h : n ≠ 0) (hM : n < 2 ^ M) : msb n < M := by
  by_contra! hle
  have hpow : 2 ^ M ≤ 2 ^ (msb n) := Nat.pow_le_pow_right (by decide) hle
  have hlt : n < 2 ^ (msb n) := hM.trans_le hpow
  have hfalse : n.testBit (msb n) = false := Nat.testBit_eq_false_of_lt hlt
  rw [testBit_msb h] at hfalse
  contradiction

/-- Highest differing bit position of `u` and `v`. -/
noncomputable def delta (u v : ℕ) : ℕ := msb (u ^^^ v)

lemma delta_comm (u v : ℕ) : delta u v = delta v u := by
  simp only [delta, Nat.xor_comm]

lemma xor_ne_zero_of_lt {u v : ℕ} (huv : u < v) : u ^^^ v ≠ 0 :=
  Nat.xor_ne_zero_iff.mpr (ne_of_lt huv)

lemma testBit_eq_of_delta_lt {u v j : ℕ} (huv : u ≠ v) (hj : delta u v < j) :
    u.testBit j = v.testBit j := by
  have hxor : u ^^^ v ≠ 0 := Nat.xor_ne_zero_iff.mpr huv
  have hfalse := testBit_eq_false_of_msb_lt hxor hj
  rw [Nat.testBit_xor] at hfalse
  cases hu : u.testBit j <;> cases hv : v.testBit j <;> simp_all

lemma testBit_delta_of_lt {u v : ℕ} (huv : u < v) :
    u.testBit (delta u v) = false ∧ v.testBit (delta u v) = true := by
  have hxor : u ^^^ v ≠ 0 := xor_ne_zero_of_lt huv
  have htb : (u ^^^ v).testBit (delta u v) = true := testBit_msb hxor
  rw [Nat.testBit_xor] at htb
  cases hu : u.testBit (delta u v) <;> cases hv : v.testBit (delta u v)
  · rw [hu, hv] at htb; contradiction
  · exact ⟨rfl, rfl⟩
  · exfalso
    have hvu : v < u := Nat.lt_of_testBit (delta u v) hv hu fun j hj =>
      (testBit_eq_of_delta_lt (ne_of_lt huv) hj).symm
    exact lt_asymm huv hvu
  · rw [hu, hv] at htb; contradiction

lemma delta_ne_of_lt {u v w : ℕ} (huv : u < v) (hvw : v < w) :
    delta u v ≠ delta v w := by
  intro heq
  have h1 := (testBit_delta_of_lt huv).2
  have h2 := (testBit_delta_of_lt hvw).1
  rw [← heq, h1] at h2
  contradiction

lemma delta_outer_of_lt {u v w : ℕ} (huv : u < v) (hvw : v < w) :
    delta u w = max (delta u v) (delta v w) := by
  have huw : u < w := huv.trans hvw
  rw [delta, msb_eq_iff (xor_ne_zero_of_lt huw)]
  have hne : delta u v ≠ delta v w := delta_ne_of_lt huv hvw
  constructor
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right (le_of_lt hlt), Nat.testBit_xor]
      have h_uv : u.testBit (delta v w) = v.testBit (delta v w) :=
        testBit_eq_of_delta_lt (ne_of_lt huv) hlt
      have h_vw := testBit_delta_of_lt hvw
      rw [h_uv, h_vw.1, h_vw.2]
      rfl
    · rw [max_eq_left (le_of_lt hgt), Nat.testBit_xor]
      have h_vw : v.testBit (delta u v) = w.testBit (delta u v) :=
        testBit_eq_of_delta_lt (ne_of_lt hvw) hgt
      have h_uv := testBit_delta_of_lt huv
      rw [← h_vw, h_uv.1, h_uv.2]
      rfl
  · intro j hj
    have hj1 : delta u v < j := (le_max_left _ _).trans_lt hj
    have hj2 : delta v w < j := (le_max_right _ _).trans_lt hj
    rw [Nat.testBit_xor, testBit_eq_of_delta_lt (ne_of_lt huv) hj1,
      testBit_eq_of_delta_lt (ne_of_lt hvw) hj2, Bool.xor_self]

/-- Dominant XOR vector `ζ⁺(u, v, w)` for `u < v < w`. -/
noncomputable def zetaPlus (u v w : ℕ) : ℕ :=
  if delta u v < delta v w then max (u ^^^ w) (v ^^^ w) else max (u ^^^ v) (u ^^^ w)

lemma zetaPlus_eq_of_EqualStep {u1 u2 w1 w2 : ℕ}
    (hu : u1 < u2) (huw : u2 < w1) (hw : w1 < w2)
    (hd1 : delta u1 u2 ≤ delta u2 w1) (hd2 : delta w1 w2 ≤ delta u2 w1) :
    ∃ u_star w_star, (u_star = u1 ∨ u_star = u2) ∧ (w_star = w1 ∨ w_star = w2) ∧
      delta u1 u2 < delta u2 w_star ∧ delta w1 w2 < delta u_star w1 ∧
      zetaPlus u1 u2 w_star = u_star ^^^ w_star ∧
      zetaPlus u_star w1 w2 = u_star ^^^ w_star := by
  have hd1_lt : delta u1 u2 < delta u2 w1 :=
    lt_of_le_of_ne hd1 (delta_ne_of_lt hu huw)
  have hd2_lt : delta w1 w2 < delta u2 w1 :=
    lt_of_le_of_ne hd2 (delta_ne_of_lt huw hw).symm
  have h_u2w2 : delta u2 w2 = delta u2 w1 := by
    rw [delta_outer_of_lt huw hw, max_eq_left (le_of_lt hd2_lt)]
  have h_u1w1 : delta u1 w1 = delta u2 w1 := by
    rw [delta_outer_of_lt hu huw, max_eq_right (le_of_lt hd1_lt)]
  let r1 := max (u1 ^^^ w1) (u2 ^^^ w1)
  let r2 := max (u1 ^^^ w2) (u2 ^^^ w2)
  by_cases hr : r1 ≤ r2
  · by_cases hcol : (u1 ^^^ w2) ≤ (u2 ^^^ w2)
    · refine ⟨u2, w2, Or.inr rfl, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · rw [h_u2w2]; exact hd1_lt
      · exact hd2_lt
      · have hlt : delta u1 u2 < delta u2 w2 := by rw [h_u2w2]; exact hd1_lt
        rw [zetaPlus, if_pos hlt, max_eq_right hcol]
      · have hgt : ¬ (delta u2 w1 < delta w1 w2) := not_lt_of_gt hd2_lt
        have hrow : u2 ^^^ w1 ≤ u2 ^^^ w2 :=
          (le_max_right (u1 ^^^ w1) (u2 ^^^ w1)).trans (hr.trans (max_eq_right hcol).le)
        rw [zetaPlus, if_neg hgt, max_eq_right hrow]
    · have hcol' : u2 ^^^ w2 < u1 ^^^ w2 := not_le.mp hcol
      refine ⟨u1, w2, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · rw [h_u2w2]; exact hd1_lt
      · rw [h_u1w1]; exact hd2_lt
      · have hlt : delta u1 u2 < delta u2 w2 := by rw [h_u2w2]; exact hd1_lt
        rw [zetaPlus, if_pos hlt, max_eq_left (le_of_lt hcol')]
      · have hgt : ¬ (delta u1 w1 < delta w1 w2) := by rw [h_u1w1]; exact not_lt_of_gt hd2_lt
        have hrow : u1 ^^^ w1 ≤ u1 ^^^ w2 :=
          (le_max_left (u1 ^^^ w1) (u2 ^^^ w1)).trans (hr.trans (max_eq_left (le_of_lt hcol')).le)
        rw [zetaPlus, if_neg hgt, max_eq_right hrow]
  · have hr' : r2 < r1 := not_le.mp hr
    by_cases hcol : (u1 ^^^ w1) ≤ (u2 ^^^ w1)
    · refine ⟨u2, w1, Or.inr rfl, Or.inl rfl, hd1_lt, hd2_lt, ?_, ?_⟩
      · rw [zetaPlus, if_pos hd1_lt, max_eq_right hcol]
      · have hgt : ¬ (delta u2 w1 < delta w1 w2) := not_lt_of_gt hd2_lt
        have hrow : u2 ^^^ w2 ≤ u2 ^^^ w1 :=
          (le_max_right (u1 ^^^ w2) (u2 ^^^ w2)).trans ((le_of_lt hr').trans (max_eq_right hcol).le)
        rw [zetaPlus, if_neg hgt, max_eq_left hrow]
    · have hcol' : u2 ^^^ w1 < u1 ^^^ w1 := not_le.mp hcol
      refine ⟨u1, w1, Or.inl rfl, Or.inl rfl, hd1_lt, ?_, ?_, ?_⟩
      · rw [h_u1w1]; exact hd2_lt
      · rw [zetaPlus, if_pos hd1_lt, max_eq_left (le_of_lt hcol')]
      · have hgt : ¬ (delta u1 w1 < delta w1 w2) := by rw [h_u1w1]; exact not_lt_of_gt hd2_lt
        have hrow : u1 ^^^ w2 ≤ u1 ^^^ w1 :=
          (le_max_left (u1 ^^^ w2) (u2 ^^^ w2)).trans ((le_of_lt hr').trans (max_eq_left (le_of_lt hcol')).le)
        rw [zetaPlus, if_neg hgt, max_eq_left hrow]

lemma delta_lt_mid_of_eq {u1 u2 w1 w2 : ℕ}
    (hu : u1 < u2) (huw : u2 < w1) (hw : w1 < w2)
    (heq : delta u1 u2 = delta w1 w2) :
    delta u1 u2 ≤ delta u2 w1 ∧ delta w1 w2 ≤ delta u2 w1 := by
  suffices h : delta u1 u2 ≤ delta u2 w1 by exact ⟨h, heq ▸ h⟩
  by_contra! hlt
  have h1 : delta u1 w1 = delta u1 u2 := by
    rw [delta_outer_of_lt hu huw, max_eq_left (le_of_lt hlt)]
  exact delta_ne_of_lt (hu.trans huw) hw (h1.trans heq)

end Erdos564
