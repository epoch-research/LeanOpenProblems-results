import Submission.HalfCylinder
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Erdos376

/-! ## 1D Contraction Lemma across Base-`b` Windows -/

/-- If `|x| < 1/2` and `|x - m| < 1/(2b)` for an integer `m` with `b ≥ 1`, then `m = 0`
and `|x| < 1/(2b)`. -/
theorem int_eq_zero_of_abs_lt_half {b : ℕ} (hb : 1 ≤ b) {x : ℝ} {m : ℤ}
    (hx : |x| < 1 / 2) (hxm : |x - (m : ℝ)| < 1 / (2 * (b : ℝ))) :
    m = 0 ∧ |x| < 1 / (2 * (b : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have h1b : 1 / (2 * (b : ℝ)) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 2 * (b : ℝ) := by
      have : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
      linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  have hm_abs : |(m : ℝ)| < 1 := by
    have h1 : |(m : ℝ)| = |x - (x - (m : ℝ))| := by ring_nf
    rw [h1]
    calc |x - (x - (m : ℝ))|
        ≤ |x| + |x - (m : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := by linarith
      _ = 1 := by ring
  have hm0 : m = 0 := by
    rcases eq_or_ne m 0 with rfl | hne
    · rfl
    · exfalso
      have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
      have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h1
      linarith
  refine ⟨hm0, ?_⟩
  simpa [hm0] using hxm

/-- Single step of the 1D Contraction Lemma: if `|δ| < 1 / (2 * b^j)` and
`|(b^j * δ) - m| < 1 / (2 * b)` for `m : ℤ`, then `|δ| < 1 / (2 * b^(j+1))`. -/
theorem contraction_step {b : ℕ} (hb : 2 ≤ b) {j : ℕ} {δ : ℝ} {m : ℤ}
    (hδ : |δ| < 1 / (2 * (b : ℝ) ^ j))
    (hm : |(b : ℝ) ^ j * δ - (m : ℝ)| < 1 / (2 * (b : ℝ))) :
    |δ| < 1 / (2 * (b : ℝ) ^ (j + 1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hbj_pos : (0 : ℝ) < (b : ℝ) ^ j := by positivity
  have hx : |(b : ℝ) ^ j * δ| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hbj_pos]
    have hmul := mul_lt_mul_of_pos_left hδ hbj_pos
    have hsimp : (b : ℝ) ^ j * (1 / (2 * (b : ℝ) ^ j)) = 1 / 2 := by
      field_simp
    linarith
  obtain ⟨_, hlt⟩ := int_eq_zero_of_abs_lt_half (by omega) hx hm
  rw [abs_mul, abs_of_pos hbj_pos] at hlt
  have hdiv : |δ| < (1 / (2 * (b : ℝ))) / (b : ℝ) ^ j :=
    (lt_div_iff₀' hbj_pos).mpr hlt
  have hpow : (1 / (2 * (b : ℝ))) / (b : ℝ) ^ j = 1 / (2 * (b : ℝ) ^ (j + 1)) := by
    rw [pow_succ]
    field_simp
  linarith

/-- **1D Window Contraction Lemma**: If `|b^k0 * ξ - m0| < 1 / (2 * b)` and for every
`j ∈ [k0, k1)` there is an integer `c` with `|b^j * ξ - c| < 1 / (2 * b)`, then
`|ξ - m0 / b^k0| < 1 / (2 * b^k1)`. -/
theorem contraction_window {b : ℕ} (hb : 2 ≤ b) {k0 k1 : ℕ} (hk : k0 ≤ k1)
    {ξ : ℝ} {m0 : ℤ}
    (h0 : |(b : ℝ) ^ k0 * ξ - (m0 : ℝ)| < 1 / (2 * (b : ℝ)))
    (hwin : ∀ j, k0 ≤ j → j < k1 → ∃ c : ℤ, |(b : ℝ) ^ j * ξ - (c : ℝ)| < 1 / (2 * (b : ℝ))) :
    |ξ - (m0 : ℝ) / (b : ℝ) ^ k0| < 1 / (2 * (b : ℝ) ^ k1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  set δ := ξ - (m0 : ℝ) / (b : ℝ) ^ k0 with hδ_def
  have hbase : |δ| < 1 / (2 * (b : ℝ) ^ (k0 + 1)) := by
    have hbk0 : (0 : ℝ) < (b : ℝ) ^ k0 := by positivity
    have heq : (b : ℝ) ^ k0 * δ = (b : ℝ) ^ k0 * ξ - (m0 : ℝ) := by
      rw [hδ_def]; field_simp
    have hlt : |(b : ℝ) ^ k0 * δ| < 1 / (2 * (b : ℝ)) := by rwa [heq]
    rw [abs_mul, abs_of_pos hbk0] at hlt
    have hdiv : |δ| < (1 / (2 * (b : ℝ))) / (b : ℝ) ^ k0 :=
      (lt_div_iff₀' hbk0).mpr hlt
    have hpow : (1 / (2 * (b : ℝ))) / (b : ℝ) ^ k0 = 1 / (2 * (b : ℝ) ^ (k0 + 1)) := by
      rw [pow_succ]; field_simp
    linarith
  rcases eq_or_lt_of_le hk with rfl | hlt_k
  · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
      have : 1 ≤ b := by omega
      exact Nat.one_le_cast.mpr this
    have hle : 1 / (2 * (b : ℝ) ^ (k0 + 1)) ≤ 1 / (2 * (b : ℝ) ^ k0) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_succ]
      nlinarith [pow_pos hb_pos k0]
    exact lt_of_lt_of_le hbase hle
  · have hind : ∀ s, k0 + 1 ≤ s → s ≤ k1 → |δ| < 1 / (2 * (b : ℝ) ^ s) := by
      intro s hs1 hs2
      induction s with
      | zero => omega
      | succ s ih =>
          rcases eq_or_lt_of_le hs1 with heq | hgt
          · rw [← heq]; exact hbase
          · have hih := ih (by omega) (by omega)
            obtain ⟨c, hc⟩ := hwin s (by omega) (by omega)
            have hsplit : (b : ℝ) ^ s = (b : ℝ) ^ k0 * (b : ℝ) ^ (s - k0) := by
              rw [← pow_add]; congr 1; omega
            have hrem : (b : ℝ) ^ s * ξ - (c : ℝ) =
                (b : ℝ) ^ s * δ - ↑(c - m0 * (b : ℤ) ^ (s - k0)) := by
              rw [hδ_def, mul_sub, hsplit]
              have hbk0_ne : (b : ℝ) ^ k0 ≠ 0 := by positivity
              have hdiv_mul : (b : ℝ) ^ k0 * (b : ℝ) ^ (s - k0) * ((m0 : ℝ) / (b : ℝ) ^ k0) =
                  (m0 : ℝ) * (b : ℝ) ^ (s - k0) := by
                field_simp
              push_cast
              linarith
            rw [hrem] at hc
            exact contraction_step hb hih hc
    exact hind k1 hlt_k (le_refl k1)

/-! ## Pairwise Coprime Divisibility & Theorem B-3 (Scale-Tripling Repulsion) -/

theorem dvd_of_three_coprime_sum_eq_zero {A B C : ℕ}
    (hAB : Nat.Coprime A B) (hAC : Nat.Coprime A C)
    {m1 m2 m3 r : ℤ}
    (hsum : m1 * (B : ℤ) * (C : ℤ) + m2 * (A : ℤ) * (C : ℤ) + m3 * (A : ℤ) * (B : ℤ) =
      r * (A : ℤ) * (B : ℤ) * (C : ℤ)) :
    (A : ℤ) ∣ m1 := by
  have hdvd : (A : ℤ) ∣ m1 * ((B * C : ℕ) : ℤ) := by
    refine ⟨r * (B : ℤ) * (C : ℤ) - m2 * (C : ℤ) - m3 * (B : ℤ), ?_⟩
    push_cast
    linarith
  have hcop : Nat.Coprime A (B * C) := hAB.mul_right hAC
  have hnat : A ∣ m1.natAbs * (B * C) := by
    have h1 : A ∣ (m1 * ((B * C : ℕ) : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hdiv : A ∣ m1.natAbs := hcop.dvd_of_dvd_mul_right hnat
  exact Int.natCast_dvd.mpr hdiv

theorem eq_zero_of_dvd_and_two_mul_abs_lt {A : ℕ} {m : ℤ}
    (hdvd : (A : ℤ) ∣ m) (hlt : 2 * |m| < (A : ℤ)) : m = 0 := by
  obtain ⟨k, rfl⟩ := hdvd
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exfalso
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have hA0 : (0 : ℤ) ≤ (A : ℤ) := Nat.cast_nonneg A
    rw [abs_mul, abs_of_nonneg hA0] at hlt
    nlinarith

/-- **Theorem B-3 (Universal 3-Base Scale-Tripling Repulsion)**:
If `ξ3 + ξ5 + ξ7 = r` (`r : ℤ`), `2 * 3^k0 * 5^l0 * 7^m0 ≤ min(3^k1, min(5^l1, 7^m1))`,
and `ξb` has clean digits in `[kb0, kb1)` for all `b ∈ {3, 5, 7}`, then
`m3 = 0 ∧ m5 = 0 ∧ m7 = 0` and `|ξb| < 1 / (2 * b^kb1)` for all `b ∈ {3, 5, 7}`. -/
theorem scale_tripling_repulsion
    {k0 l0 m0 k1 l1 m1 : ℕ} (hk : k0 ≤ k1) (hl : l0 ≤ l1) (hm : m0 ≤ m1)
    (hscale3 : 2 * 3 ^ k0 * 5 ^ l0 * 7 ^ m0 ≤ 3 ^ k1)
    (hscale5 : 2 * 3 ^ k0 * 5 ^ l0 * 7 ^ m0 ≤ 5 ^ l1)
    (hscale7 : 2 * 3 ^ k0 * 5 ^ l0 * 7 ^ m0 ≤ 7 ^ m1)
    {ξ3 ξ5 ξ7 : ℝ} {m3 m5 m7 r : ℤ}
    (hsum : ξ3 + ξ5 + ξ7 = (r : ℝ))
    (hm3_bound : 2 * |m3| < (3 : ℤ) ^ k0)
    (hm5_bound : 2 * |m5| < (5 : ℤ) ^ l0)
    (hm7_bound : 2 * |m7| < (7 : ℤ) ^ m0)
    (h0_3 : |(3 : ℝ) ^ k0 * ξ3 - (m3 : ℝ)| < 1 / 6)
    (h0_5 : |(5 : ℝ) ^ l0 * ξ5 - (m5 : ℝ)| < 1 / 10)
    (h0_7 : |(7 : ℝ) ^ m0 * ξ7 - (m7 : ℝ)| < 1 / 14)
    (hwin3 : ∀ j, k0 ≤ j → j < k1 → ∃ c : ℤ, |(3 : ℝ) ^ j * ξ3 - (c : ℝ)| < 1 / 6)
    (hwin5 : ∀ j, l0 ≤ j → j < l1 → ∃ c : ℤ, |(5 : ℝ) ^ j * ξ5 - (c : ℝ)| < 1 / 10)
    (hwin7 : ∀ j, m0 ≤ j → j < m1 → ∃ c : ℤ, |(7 : ℝ) ^ j * ξ7 - (c : ℝ)| < 1 / 14) :
    m3 = 0 ∧ m5 = 0 ∧ m7 = 0 ∧
      |ξ3| < 1 / (2 * (3 : ℝ) ^ k1) ∧
      |ξ5| < 1 / (2 * (5 : ℝ) ^ l1) ∧
      |ξ7| < 1 / (2 * (7 : ℝ) ^ m1) := by
  have hc3 : |ξ3 - (m3 : ℝ) / (3 : ℝ) ^ k0| < 1 / (2 * (3 : ℝ) ^ k1) := by
    apply contraction_window (b := 3) (by decide) hk
    · simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 3 = 6)] using h0_3
    · intro j hj1 hj2
      simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 3 = 6)] using hwin3 j hj1 hj2
  have hc5 : |ξ5 - (m5 : ℝ) / (5 : ℝ) ^ l0| < 1 / (2 * (5 : ℝ) ^ l1) := by
    apply contraction_window (b := 5) (by decide) hl
    · simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 5 = 10)] using h0_5
    · intro j hj1 hj2
      simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 5 = 10)] using hwin5 j hj1 hj2
  have hc7 : |ξ7 - (m7 : ℝ) / (7 : ℝ) ^ m0| < 1 / (2 * (7 : ℝ) ^ m1) := by
    apply contraction_window (b := 7) (by decide) hm
    · simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 7 = 14)] using h0_7
    · intro j hj1 hj2
      simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 7 = 14)] using hwin7 j hj1 hj2
  set A := 3 ^ k0 with hA_def
  set B := 5 ^ l0 with hB_def
  set C := 7 ^ m0 with hC_def
  have hABC_pos : (0 : ℝ) < (A : ℝ) * (B : ℝ) * (C : ℝ) := by positivity
  have h3_le : 1 / (2 * (3 : ℝ) ^ k1) ≤ 1 / (4 * (A : ℝ) * (B : ℝ) * (C : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hcast : (2 * A * B * C : ℝ) ≤ (3 : ℝ) ^ k1 := by exact_mod_cast hscale3
    linarith
  have h5_le : 1 / (2 * (5 : ℝ) ^ l1) ≤ 1 / (4 * (A : ℝ) * (B : ℝ) * (C : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hcast : (2 * A * B * C : ℝ) ≤ (5 : ℝ) ^ l1 := by exact_mod_cast hscale5
    linarith
  have h7_le : 1 / (2 * (7 : ℝ) ^ m1) ≤ 1 / (4 * (A : ℝ) * (B : ℝ) * (C : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hcast : (2 * A * B * C : ℝ) ≤ (7 : ℝ) ^ m1 := by exact_mod_cast hscale7
    linarith
  have hdiff_lt :
      |(m3 : ℝ) / (A : ℝ) + (m5 : ℝ) / (B : ℝ) + (m7 : ℝ) / (C : ℝ) - (r : ℝ)| <
        1 / ((A : ℝ) * (B : ℝ) * (C : ℝ)) := by
    have hid :
        (m3 : ℝ) / (A : ℝ) + (m5 : ℝ) / (B : ℝ) + (m7 : ℝ) / (C : ℝ) - (r : ℝ) =
          -((ξ3 - (m3 : ℝ) / (A : ℝ)) + (ξ5 - (m5 : ℝ) / (B : ℝ)) + (ξ7 - (m7 : ℝ) / (C : ℝ))) := by
      linarith [hsum]
    rw [hid, abs_neg]
    have htri :
        |(ξ3 - (m3 : ℝ) / (A : ℝ)) + (ξ5 - (m5 : ℝ) / (B : ℝ)) + (ξ7 - (m7 : ℝ) / (C : ℝ))| ≤
          |ξ3 - (m3 : ℝ) / (A : ℝ)| + |ξ5 - (m5 : ℝ) / (B : ℝ)| + |ξ7 - (m7 : ℝ) / (C : ℝ)| := by
      calc |(ξ3 - (m3 : ℝ) / (A : ℝ)) + (ξ5 - (m5 : ℝ) / (B : ℝ)) + (ξ7 - (m7 : ℝ) / (C : ℝ))|
          ≤ |(ξ3 - (m3 : ℝ) / (A : ℝ)) + (ξ5 - (m5 : ℝ) / (B : ℝ))| + |ξ7 - (m7 : ℝ) / (C : ℝ)| :=
            abs_add_le _ _
        _ ≤ |ξ3 - (m3 : ℝ) / (A : ℝ)| + |ξ5 - (m5 : ℝ) / (B : ℝ)| + |ξ7 - (m7 : ℝ) / (C : ℝ)| := by
            gcongr; exact abs_add_le _ _
    have hc3' : |ξ3 - (m3 : ℝ) / (A : ℝ)| < 1 / (2 * (3 : ℝ) ^ k1) := by simpa [hA_def] using hc3
    have hc5' : |ξ5 - (m5 : ℝ) / (B : ℝ)| < 1 / (2 * (5 : ℝ) ^ l1) := by simpa [hB_def] using hc5
    have hc7' : |ξ7 - (m7 : ℝ) / (C : ℝ)| < 1 / (2 * (7 : ℝ) ^ m1) := by simpa [hC_def] using hc7
    have hsum3 :
        |ξ3 - (m3 : ℝ) / (A : ℝ)| + |ξ5 - (m5 : ℝ) / (B : ℝ)| + |ξ7 - (m7 : ℝ) / (C : ℝ)| <
          3 * (1 / (4 * (A : ℝ) * (B : ℝ) * (C : ℝ))) := by
      linarith
    have h34 : 3 * (1 / (4 * (A : ℝ) * (B : ℝ) * (C : ℝ))) < 1 / ((A : ℝ) * (B : ℝ) * (C : ℝ)) := by
      have hpos : (0 : ℝ) < 1 / ((A : ℝ) * (B : ℝ) * (C : ℝ)) := by positivity
      have heq : 3 * (1 / (4 * (A : ℝ) * (B : ℝ) * (C : ℝ))) =
          (3 / 4) * (1 / ((A : ℝ) * (B : ℝ) * (C : ℝ))) := by ring
      linarith
    linarith
  have hint_eq :
      m3 * (B : ℤ) * (C : ℤ) + m5 * (A : ℤ) * (C : ℤ) + m7 * (A : ℤ) * (B : ℤ) =
        r * (A : ℤ) * (B : ℤ) * (C : ℤ) := by
    set N : ℤ := m3 * (B : ℤ) * (C : ℤ) + m5 * (A : ℤ) * (C : ℤ) + m7 * (A : ℤ) * (B : ℤ) -
        r * (A : ℤ) * (B : ℤ) * (C : ℤ)
    have hA_ne : (A : ℝ) ≠ 0 := by positivity
    have hB_ne : (B : ℝ) ≠ 0 := by positivity
    have hC_ne : (C : ℝ) ≠ 0 := by positivity
    have hN_real :
        (N : ℝ) = ((A : ℝ) * (B : ℝ) * (C : ℝ)) *
          ((m3 : ℝ) / (A : ℝ) + (m5 : ℝ) / (B : ℝ) + (m7 : ℝ) / (C : ℝ) - (r : ℝ)) := by
      push_cast [N]
      field_simp
    have hN_abs : |(N : ℝ)| < 1 := by
      rw [hN_real, abs_mul, abs_of_pos hABC_pos]
      have hmul := mul_lt_mul_of_pos_left hdiff_lt hABC_pos
      have h1 : (A : ℝ) * (B : ℝ) * (C : ℝ) * (1 / ((A : ℝ) * (B : ℝ) * (C : ℝ))) = 1 := by
        field_simp
      linarith
    have hN0 : N = 0 := by
      rcases eq_or_ne N 0 with h0 | hne
      · exact h0
      · exfalso
        have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hne
        have h2 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast h1
        linarith
    omega
  have hcop35 : Nat.Coprime A B := (Nat.Coprime.pow k0 l0 (by decide : Nat.Coprime 3 5))
  have hcop37 : Nat.Coprime A C := (Nat.Coprime.pow k0 m0 (by decide : Nat.Coprime 3 7))
  have hcop57 : Nat.Coprime B C := (Nat.Coprime.pow l0 m0 (by decide : Nat.Coprime 5 7))
  have hdvd3 : (A : ℤ) ∣ m3 := dvd_of_three_coprime_sum_eq_zero hcop35 hcop37 hint_eq
  have hdvd5 : (B : ℤ) ∣ m5 := by
    apply dvd_of_three_coprime_sum_eq_zero hcop35.symm hcop57 (m2 := m3) (m3 := m7) (r := r)
    linarith
  have hdvd7 : (C : ℤ) ∣ m7 := by
    apply dvd_of_three_coprime_sum_eq_zero hcop37.symm hcop57.symm (m2 := m3) (m3 := m5) (r := r)
    linarith
  have hm3_0 : m3 = 0 := eq_zero_of_dvd_and_two_mul_abs_lt hdvd3 (by simpa [hA_def] using hm3_bound)
  have hm5_0 : m5 = 0 := eq_zero_of_dvd_and_two_mul_abs_lt hdvd5 (by simpa [hB_def] using hm5_bound)
  have hm7_0 : m7 = 0 := eq_zero_of_dvd_and_two_mul_abs_lt hdvd7 (by simpa [hC_def] using hm7_bound)
  refine ⟨hm3_0, hm5_0, hm7_0, ?_, ?_, ?_⟩
  · simpa [hm3_0] using hc3
  · simpa [hm5_0] using hc5
  · simpa [hm7_0] using hc7

/-- Automatic parity bound: if `b ≥ 3` is odd, `|ξ| ≤ 1/2`, and `|b^k0 * ξ - m| < 1 / (2 * b)`,
then `2 * |m| < b ^ k0`. -/
theorem two_mul_abs_lt_odd_pow {b k0 : ℕ} (hb3 : 3 ≤ b) (hbodd : Odd b)
    {ξ : ℝ} (hξ : |ξ| ≤ 1 / 2) {m : ℤ}
    (hm : |(b : ℝ) ^ k0 * ξ - (m : ℝ)| < 1 / (2 * (b : ℝ))) :
    2 * |m| < (b : ℤ) ^ k0 := by
  have hb_real : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have h1 : (|(m : ℝ)| : ℝ) ≤ (b : ℝ) ^ k0 * |ξ| + |(b : ℝ) ^ k0 * ξ - (m : ℝ)| := by
    calc |(m : ℝ)| = |(b : ℝ) ^ k0 * ξ - ((b : ℝ) ^ k0 * ξ - (m : ℝ))| := by ring_nf
      _ ≤ |(b : ℝ) ^ k0 * ξ| + |(b : ℝ) ^ k0 * ξ - (m : ℝ)| := abs_sub _ _
      _ = (b : ℝ) ^ k0 * |ξ| + |(b : ℝ) ^ k0 * ξ - (m : ℝ)| := by
          rw [abs_mul, abs_of_pos (by positivity)]
  have h1b : 1 / (2 * (b : ℝ)) ≤ 1 / 6 := by
    apply one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hbk_pos : (0 : ℝ) ≤ (b : ℝ) ^ k0 := by positivity
  have h2 : ((2 * |m| : ℤ) : ℝ) < ((b : ℤ) ^ k0 : ℝ) + 1 := by
    have hm_cast : (|(m : ℝ)| : ℝ) = ((|m| : ℤ) : ℝ) := (Int.cast_abs).symm
    push_cast
    nlinarith
  have hle : 2 * |m| ≤ (b : ℤ) ^ k0 := by
    have : (2 * |m| : ℤ) < (b : ℤ) ^ k0 + 1 := by exact_mod_cast h2
    omega
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hpow_odd : Odd (b ^ k0) := Odd.pow hbodd
    obtain ⟨c, hc⟩ := hpow_odd
    have hcast : (2 * |m| : ℤ) = 2 * (c : ℤ) + 1 := by
      rw [heq]
      exact_mod_cast hc
    omega

/-- **Universal Window Repulsion Corollary**:
If `ξ3, ξ5, ξ7 ∈ [-1/2, 1/2]` satisfy `ξ3 + ξ5 + ξ7 = r` (`r : ℤ`), `k0 < k1`, `l0 < l1`, `m0 < m1`,
`2 * 3^k0 * 5^l0 * 7^m0 ≤ min(3^k1, 5^l1, 7^m1)`, and `¬ (|ξ3| < 1/(2*3^k1) ∧ |ξ5| < 1/(2*5^l1) ∧ |ξ7| < 1/(2*7^m1))`,
then `(ξ3, ξ5, ξ7)` cannot have clean digits across `[k0, k1) × [l0, l1) × [m0, m1)`. -/
theorem window_repulsion_of_not_small
    {k0 l0 m0 k1 l1 m1 : ℕ} (hk : k0 < k1) (hl : l0 < l1) (hm : m0 < m1)
    (hscale3 : 2 * 3 ^ k0 * 5 ^ l0 * 7 ^ m0 ≤ 3 ^ k1)
    (hscale5 : 2 * 3 ^ k0 * 5 ^ l0 * 7 ^ m0 ≤ 5 ^ l1)
    (hscale7 : 2 * 3 ^ k0 * 5 ^ l0 * 7 ^ m0 ≤ 7 ^ m1)
    {ξ3 ξ5 ξ7 : ℝ} (hξ3 : |ξ3| ≤ 1 / 2) (hξ5 : |ξ5| ≤ 1 / 2) (hξ7 : |ξ7| ≤ 1 / 2)
    {r : ℤ} (hsum : ξ3 + ξ5 + ξ7 = (r : ℝ))
    (hnot : ¬ (|ξ3| < 1 / (2 * (3 : ℝ) ^ k1) ∧
               |ξ5| < 1 / (2 * (5 : ℝ) ^ l1) ∧
               |ξ7| < 1 / (2 * (7 : ℝ) ^ m1)))
    (hwin3 : ∀ j, k0 ≤ j → j < k1 → ∃ c : ℤ, |(3 : ℝ) ^ j * ξ3 - (c : ℝ)| < 1 / 6)
    (hwin5 : ∀ j, l0 ≤ j → j < l1 → ∃ c : ℤ, |(5 : ℝ) ^ j * ξ5 - (c : ℝ)| < 1 / 10)
    (hwin7 : ∀ j, m0 ≤ j → j < m1 → ∃ c : ℤ, |(7 : ℝ) ^ j * ξ7 - (c : ℝ)| < 1 / 14) :
    False := by
  obtain ⟨m3, hm3⟩ := hwin3 k0 (le_refl k0) hk
  obtain ⟨m5, hm5⟩ := hwin5 l0 (le_refl l0) hl
  obtain ⟨m7, hm7⟩ := hwin7 m0 (le_refl m0) hm
  have hm3_b : 2 * |m3| < (3 : ℤ) ^ k0 :=
    two_mul_abs_lt_odd_pow (b := 3) (by decide) (by decide) hξ3
      (by simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 3 = 6)] using hm3)
  have hm5_b : 2 * |m5| < (5 : ℤ) ^ l0 :=
    two_mul_abs_lt_odd_pow (b := 5) (by decide) (by decide) hξ5
      (by simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 5 = 10)] using hm5)
  have hm7_b : 2 * |m7| < (7 : ℤ) ^ m0 :=
    two_mul_abs_lt_odd_pow (b := 7) (by decide) (by decide) hξ7
      (by simpa only [Nat.cast_ofNat, (by norm_num : (2 : ℝ) * 7 = 14)] using hm7)
  have hrep := scale_tripling_repulsion (le_of_lt hk) (le_of_lt hl) (le_of_lt hm)
    hscale3 hscale5 hscale7 hsum hm3_b hm5_b hm7_b hm3 hm5 hm7
    hwin3 hwin5 hwin7
  exact hnot ⟨hrep.2.2.2.1, hrep.2.2.2.2.1, hrep.2.2.2.2.2⟩

/-! ## 1-to-1 Matching Lemma & Double-Window Annihilation -/

/-- **Divisibility Form of 1-to-1 Matching Lemma**: If `Q ≤ 3^b` and `Nat.Coprime 3 Q`, then for any
fixed shift `η : ℝ` and starting index `j0 : ℕ`, if `a` and `a'` both have clean base-3 digits on
`[j0, j0 + b)` for `ξ = a / Q + η` and `ξ' = a' / Q + η`, then `(Q : ℤ) ∣ (a - a')`. -/
theorem matching_dvd_of_clean_window
    {Q b j0 : ℕ} (hQ_pos : 0 < Q) (hQb : Q ≤ 3 ^ b) (hcop : Nat.Coprime 3 Q)
    {a a' : ℤ} {η : ℝ}
    (hwin : ∀ j, j0 ≤ j → j < j0 + b →
      ∃ c : ℤ, |(3 : ℝ) ^ j * ((a : ℝ) / (Q : ℝ) + η) - (c : ℝ)| < 1 / 6)
    (hwin' : ∀ j, j0 ≤ j → j < j0 + b →
      ∃ c : ℤ, |(3 : ℝ) ^ j * ((a' : ℝ) / (Q : ℝ) + η) - (c : ℝ)| < 1 / 6) :
    (Q : ℤ) ∣ (a - a') := by
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
  · simp only [pow_zero] at hQb
    have hQ1 : Q = 1 := by omega
    subst hQ1
    exact one_dvd _
  · obtain ⟨m, hm⟩ := hwin j0 (le_refl j0) (by omega)
    obtain ⟨m', hm'⟩ := hwin' j0 (le_refl j0) (by omega)
    have hc : |(3 : ℝ) ^ j0 * ((a : ℝ) / (Q : ℝ) + η) - (m : ℝ)| < 1 / (2 * (3 : ℝ) ^ b) := by
      have h := contraction_window (b := 3) (by decide) (k0 := 0) (k1 := b) (by omega)
        (ξ := (3 : ℝ) ^ j0 * ((a : ℝ) / (Q : ℝ) + η)) (m0 := m)
        (by simpa [pow_zero, one_mul, (by norm_num : (2 : ℝ) * 3 = 6)] using hm)
        (fun j _ hj2 => by
          obtain ⟨c, hc⟩ := hwin (j0 + j) (by omega) (by omega)
          refine ⟨c, ?_⟩
          have hp : ((3 : ℕ) : ℝ) ^ j * ((3 : ℝ) ^ j0 * ((a : ℝ) / (Q : ℝ) + η)) =
              (3 : ℝ) ^ (j0 + j) * ((a : ℝ) / (Q : ℝ) + η) := by
            push_cast; rw [pow_add]; ring
          rw [hp]
          simpa [(by norm_num : (2 : ℝ) * 3 = 6)] using hc)
      simpa [pow_zero, div_one] using h
    have hc' : |(3 : ℝ) ^ j0 * ((a' : ℝ) / (Q : ℝ) + η) - (m' : ℝ)| < 1 / (2 * (3 : ℝ) ^ b) := by
      have h := contraction_window (b := 3) (by decide) (k0 := 0) (k1 := b) (by omega)
        (ξ := (3 : ℝ) ^ j0 * ((a' : ℝ) / (Q : ℝ) + η)) (m0 := m')
        (by simpa [pow_zero, one_mul, (by norm_num : (2 : ℝ) * 3 = 6)] using hm')
        (fun j _ hj2 => by
          obtain ⟨c, hc⟩ := hwin' (j0 + j) (by omega) (by omega)
          refine ⟨c, ?_⟩
          have hp : ((3 : ℕ) : ℝ) ^ j * ((3 : ℝ) ^ j0 * ((a' : ℝ) / (Q : ℝ) + η)) =
              (3 : ℝ) ^ (j0 + j) * ((a' : ℝ) / (Q : ℝ) + η) := by
            push_cast; rw [pow_add]; ring
          rw [hp]
          simpa [(by norm_num : (2 : ℝ) * 3 = 6)] using hc)
      simpa [pow_zero, div_one] using h
    have hQ_real : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQb_real : (Q : ℝ) ≤ (3 : ℝ) ^ b := by exact_mod_cast hQb
    have h1Q : 1 / (3 : ℝ) ^ b ≤ 1 / (Q : ℝ) :=
      one_div_le_one_div_of_le hQ_real hQb_real
    have hsub_lt : |(3 : ℝ) ^ j0 * ((a - a' : ℤ) : ℝ) / (Q : ℝ) - ((m - m' : ℤ) : ℝ)| < 1 / (Q : ℝ) := by
      have hid : (3 : ℝ) ^ j0 * ((a - a' : ℤ) : ℝ) / (Q : ℝ) - ((m - m' : ℤ) : ℝ) =
          ((3 : ℝ) ^ j0 * ((a : ℝ) / (Q : ℝ) + η) - (m : ℝ)) -
            ((3 : ℝ) ^ j0 * ((a' : ℝ) / (Q : ℝ) + η) - (m' : ℝ)) := by
        push_cast; ring
      rw [hid]
      calc |((3 : ℝ) ^ j0 * ((a : ℝ) / (Q : ℝ) + η) - (m : ℝ)) -
              ((3 : ℝ) ^ j0 * ((a' : ℝ) / (Q : ℝ) + η) - (m' : ℝ))|
          ≤ |(3 : ℝ) ^ j0 * ((a : ℝ) / (Q : ℝ) + η) - (m : ℝ)| +
              |(3 : ℝ) ^ j0 * ((a' : ℝ) / (Q : ℝ) + η) - (m' : ℝ)| := abs_sub _ _
        _ < 1 / (2 * (3 : ℝ) ^ b) + 1 / (2 * (3 : ℝ) ^ b) := by linarith
        _ = 1 / (3 : ℝ) ^ b := by ring
        _ ≤ 1 / (Q : ℝ) := h1Q
    set N : ℤ := (3 : ℤ) ^ j0 * (a - a') - (m - m') * (Q : ℤ)
    have hN_real : (N : ℝ) = (Q : ℝ) *
        ((3 : ℝ) ^ j0 * ((a - a' : ℤ) : ℝ) / (Q : ℝ) - ((m - m' : ℤ) : ℝ)) := by
      have hQ_ne : (Q : ℝ) ≠ 0 := by positivity
      push_cast [N]
      field_simp
    have hN_abs : |(N : ℝ)| < 1 := by
      rw [hN_real, abs_mul, abs_of_pos hQ_real]
      have hmul := mul_lt_mul_of_pos_left hsub_lt hQ_real
      have h1 : (Q : ℝ) * (1 / (Q : ℝ)) = 1 := by field_simp
      linarith
    have hN0 : N = 0 := by
      rcases eq_or_ne N 0 with h0 | hne
      · exact h0
      · exfalso
        have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hne
        have h2 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast h1
        linarith
    have hdvd : (Q : ℤ) ∣ (a - a') * ((3 ^ j0 : ℕ) : ℤ) := by
      refine ⟨m - m', ?_⟩
      push_cast
      linarith [hN0]
    have hcop_pow : Nat.Coprime Q (3 ^ j0) := hcop.symm.pow_right j0
    have hnat : Q ∣ (a - a').natAbs * 3 ^ j0 := by
      have h1 : Q ∣ ((a - a') * ((3 ^ j0 : ℕ) : ℤ)).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact Int.natCast_dvd.mpr (hcop_pow.dvd_of_dvd_mul_right hnat)

/-- **1-to-1 Matching Lemma**: If `Q ≤ 3^b` and `Nat.Coprime 3 Q`, then for any fixed shift `η : ℝ`
and starting index `j0 : ℕ`, at most one residue `a` (`|a - a'| < Q`) can have clean base-3
digits on `[j0, j0 + b)` for `ξ = a / Q + η`. -/
theorem matching_unique_of_clean_window
    {Q b j0 : ℕ} (hQ_pos : 0 < Q) (hQb : Q ≤ 3 ^ b) (hcop : Nat.Coprime 3 Q)
    {a a' : ℤ} (hdiff : |a - a'| < (Q : ℤ)) {η : ℝ}
    (hwin : ∀ j, j0 ≤ j → j < j0 + b →
      ∃ c : ℤ, |(3 : ℝ) ^ j * ((a : ℝ) / (Q : ℝ) + η) - (c : ℝ)| < 1 / 6)
    (hwin' : ∀ j, j0 ≤ j → j < j0 + b →
      ∃ c : ℤ, |(3 : ℝ) ^ j * ((a' : ℝ) / (Q : ℝ) + η) - (c : ℝ)| < 1 / 6) :
    a = a' := by
  obtain ⟨k, hk⟩ := matching_dvd_of_clean_window hQ_pos hQb hcop hwin hwin'
  rcases eq_or_ne k 0 with rfl | hk0
  · omega
  · exfalso
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have hQ0 : (0 : ℤ) ≤ (Q : ℤ) := Nat.cast_nonneg Q
    rw [hk, abs_mul, abs_of_nonneg hQ0] at hdiff
    nlinarith

/-- **Combined Moduli Window Repulsion**:
If `5^l * 7^m ≤ 3^b`, `a5 < 5^l`, `a7 < 7^m`, and `a5 ≠ 0 ∨ a7 ≠ 0`, then on EVERY base-3 window
`[j0, j0 + b)` of length `b`, `ξ = a5 / 5^l + a7 / 7^m` cannot have clean base-3 digits. -/
theorem not_clean_window_of_coprime_moduli
    {l m b j0 a5 a7 : ℕ} (hscale : 5 ^ l * 7 ^ m ≤ 3 ^ b)
    (ha5 : a5 < 5 ^ l) (ha7 : a7 < 7 ^ m) (hne : a5 ≠ 0 ∨ a7 ≠ 0)
    (hwin : ∀ j, j0 ≤ j → j < j0 + b →
      ∃ c : ℤ, |(3 : ℝ) ^ j * ((a5 : ℝ) / (5 : ℝ) ^ l + (a7 : ℝ) / (7 : ℝ) ^ m) - (c : ℝ)| < 1 / 6) :
    False := by
  set Q := 5 ^ l * 7 ^ m
  set a : ℤ := (a5 : ℤ) * (7 : ℤ) ^ m + (a7 : ℤ) * (5 : ℤ) ^ l
  have hQ_pos : 0 < Q := by positivity
  have hcop35 : Nat.Coprime 3 (5 ^ l) := (by decide : Nat.Coprime 3 5).pow_right l
  have hcop37 : Nat.Coprime 3 (7 ^ m) := (by decide : Nat.Coprime 3 7).pow_right m
  have hcop : Nat.Coprime 3 Q := hcop35.mul_right hcop37
  have hwin_a : ∀ j, j0 ≤ j → j < j0 + b →
      ∃ c : ℤ, |(3 : ℝ) ^ j * ((a : ℝ) / (Q : ℝ) + 0) - (c : ℝ)| < 1 / 6 := by
    intro j hj1 hj2
    obtain ⟨c, hc⟩ := hwin j hj1 hj2
    refine ⟨c, ?_⟩
    have heq : (a : ℝ) / (Q : ℝ) + 0 = (a5 : ℝ) / (5 : ℝ) ^ l + (a7 : ℝ) / (7 : ℝ) ^ m := by
      push_cast [a, Q]
      have h5 : (5 : ℝ) ^ l ≠ 0 := by positivity
      have h7 : (7 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    exact hc
  have hwin_0 : ∀ j, j0 ≤ j → j < j0 + b →
      ∃ c : ℤ, |(3 : ℝ) ^ j * (((0 : ℤ) : ℝ) / (Q : ℝ) + 0) - (c : ℝ)| < 1 / 6 := by
    intro j _ _
    refine ⟨0, ?_⟩
    simp
  have hdvd : (Q : ℤ) ∣ (a - 0) :=
    matching_dvd_of_clean_window hQ_pos hscale hcop hwin_a hwin_0
  rw [sub_zero] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hcop57 : Nat.Coprime (5 ^ l) (7 ^ m) := Nat.Coprime.pow l m (by decide : Nat.Coprime 5 7)
  have hdvd5 : (5 ^ l : ℤ) ∣ (a5 : ℤ) * ((7 ^ m : ℕ) : ℤ) := by
    refine ⟨k * (7 : ℤ) ^ m - (a7 : ℤ), ?_⟩
    push_cast [a, Q] at hk ⊢
    linarith
  have hdvd7 : (7 ^ m : ℤ) ∣ (a7 : ℤ) * ((5 ^ l : ℕ) : ℤ) := by
    refine ⟨k * (5 : ℤ) ^ l - (a5 : ℤ), ?_⟩
    push_cast [a, Q] at hk ⊢
    linarith
  have hnat5 : 5 ^ l ∣ a5 * 7 ^ m := Int.natCast_dvd_natCast.mp (by push_cast; exact hdvd5)
  have hnat7 : 7 ^ m ∣ a7 * 5 ^ l := Int.natCast_dvd_natCast.mp (by push_cast; exact hdvd7)
  have ha5_0 : a5 = 0 := Nat.eq_zero_of_dvd_of_lt (hcop57.dvd_of_dvd_mul_right hnat5) ha5
  have ha7_0 : a7 = 0 := Nat.eq_zero_of_dvd_of_lt (hcop57.symm.dvd_of_dvd_mul_right hnat7) ha7
  rcases hne with h5 | h7
  · exact h5 ha5_0
  · exact h7 ha7_0

/-- **Multi-Window Pigeonhole Matching Lemma**:
Across `2 * M` disjoint windows `[j0 + i * b, j0 + (i + 1) * b)` (`i < 2 * M`) of length `b`,
if `Q ≤ 3^b` and `Nat.Coprime 3 Q`, then at most one residue `a` (`|a - a'| < Q`) can fail on
fewer than `M` windows. Every other residue `a' ≠ a` fails on at least `M` windows! -/
theorem multi_window_matching_unique
    {Q b j0 M : ℕ} (hQ_pos : 0 < Q) (hQb : Q ≤ 3 ^ b) (hcop : Nat.Coprime 3 Q)
    {a a' : ℤ} (hdiff : |a - a'| < (Q : ℤ)) {η : ℝ}
    {P : ℤ → ℕ → Prop} [∀ x i, Decidable (P x i)]
    (hP : ∀ x i, P x i → ∀ j, j0 + i * b ≤ j → j < j0 + i * b + b →
      ∃ c : ℤ, |(3 : ℝ) ^ j * ((x : ℝ) / (Q : ℝ) + η) - (c : ℝ)| < 1 / 6)
    (ha : ((Finset.range (2 * M)).filter (fun i => ¬ P a i)).card < M)
    (ha' : ((Finset.range (2 * M)).filter (fun i => ¬ P a' i)).card < M) :
    a = a' := by
  by_contra hne
  set Sa := (Finset.range (2 * M)).filter (fun i => P a i)
  set Sa' := (Finset.range (2 * M)).filter (fun i => P a' i)
  have hdisj : Disjoint Sa Sa' := by
    rw [Finset.disjoint_filter]
    intro i _ hpa hpa'
    have heq := matching_unique_of_clean_window hQ_pos hQb hcop hdiff
      (hP a i hpa) (hP a' i hpa')
    exact hne heq
  have hsub : Sa ∪ Sa' ⊆ Finset.range (2 * M) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion : Sa.card + Sa'.card ≤ 2 * M := by
    calc Sa.card + Sa'.card
        = (Sa ∪ Sa').card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range (2 * M)).card := Finset.card_le_card hsub
      _ = 2 * M := Finset.card_range (2 * M)
  have hsum_a := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * M)) (p := fun i => P a i)
  have hsum_a' := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * M)) (p := fun i => P a' i)
  rw [Finset.card_range] at hsum_a hsum_a'
  change Sa.card + _ = 2 * M at hsum_a
  change Sa'.card + _ = 2 * M at hsum_a'
  omega

end Erdos376
