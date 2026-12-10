import Submission.CoreAPI

/-! # Dyadic rejection probabilities and integer potentials -/

namespace E1

variable {H : ℕ}

/-- The numerator at an interior state is odd at its full denominator.  We include
`n` in the induction: the reject state has numerator one at denominator one. -/
private theorem potential_numerators (G : Graph H) : ∀ i ≤ G.n,
    ∃ k : ℕ, Odd k ∧ k ≤ 2 ^ (G.n - i) ∧ (k : ℚ) = 2 ^ (G.n - i) * G.q i := by
  intro i
  induction i using (measure (fun j : ℕ => G.n - j)).wf.induction with
  | h i ih =>
    intro hi
    by_cases hlast : i = G.n
    · subst i
      exact ⟨1, odd_one, by simp, by simp [G.q_rej]⟩
    have hlt : i < G.n := by omega
    obtain ⟨hlt_alt, hle_alt⟩ := G.h_alt i hlt
    have next_lt : G.n - (i + 1) < G.n - i := by omega
    obtain ⟨b, hbodd, hble, hbq⟩ := ih (i + 1) next_lt (by omega)
    -- At the primary successor's denominator, the alternative contributes an even number.
    have alt_num : ∃ a : ℕ, Even a ∧ a ≤ 2 ^ (G.n - (i + 1)) ∧
        (a : ℚ) = 2 ^ (G.n - (i + 1)) * G.q (G.alt i) := by
      by_cases hint : G.alt i ≤ G.n
      · have lt_i : G.n - G.alt i < G.n - i := by omega
        obtain ⟨s, _, hsle, hsq⟩ := ih (G.alt i) lt_i hint
        let e := G.alt i - (i + 1)
        have hpos : e ≠ 0 := by dsimp [e]; omega
        have he : e + (G.n - G.alt i) = G.n - (i + 1) := by dsimp [e]; omega
        refine ⟨2 ^ e * s, (even_two.pow_of_ne_zero hpos).mul_right _, ?_, ?_⟩
        · calc
            2 ^ e * s ≤ 2 ^ e * 2 ^ (G.n - G.alt i) := Nat.mul_le_mul_left _ hsle
            _ = _ := by rw [← pow_add, he]
        · push_cast
          rw [hsq, ← mul_assoc, ← pow_add, he]
      · have hacc : G.alt i = G.n + 1 := by omega
        exact ⟨0, Even.zero, Nat.zero_le _, by simp [hacc, G.q_acc]⟩
    obtain ⟨a, haeven, hale, haq⟩ := alt_num
    have he : G.n - i = G.n - (i + 1) + 1 := by omega
    refine ⟨b + a, haeven.odd_add hbodd, ?_, ?_⟩
    · rw [he, pow_succ]
      omega
    · push_cast
      rw [hbq, haq, ← mul_add, ← G.recur i hlt, he, pow_succ, mul_assoc]

/-- Integer potentials with distinct interior levels, obtained by clearing the dyadic
probabilities' denominators and changing the root to the positive half-denominator. -/
noncomputable def system_of_graph (G : Graph H) : System G := by
  classical
  let p (i : ℕ) : ℕ := if hi : i ≤ G.n then (potential_numerators G i hi).choose else 0
  have hp (i : ℕ) (hi : i ≤ G.n) : Odd (p i) ∧ p i ≤ 2 ^ (G.n - i) ∧
      (p i : ℚ) = 2 ^ (G.n - i) * G.q i := by
    simpa only [p, dif_pos hi] using (potential_numerators G i hi).choose_spec
  let D := 2 ^ G.n + p 0
  let c (i : ℕ) : ℤ := if i = 0 then 2 ^ (G.n - 1) else -(2 ^ (i - 1) * (p i : ℤ))
  have hc0 : c 0 = 2 ^ (G.n - 1) := by simp [c]
  have hc0q : (c 0 : ℚ) = 2 ^ (G.n - 1) := by rw [hc0]; push_cast; rfl
  have hacc : c (G.n + 1) = 0 := by simp [c, p]
  have hrejectNum : p G.n = 1 := by
    exact_mod_cast (show (p G.n : ℚ) = 1 by simpa [G.q_rej] using (hp G.n le_rfl).2.2)
  have hrootNum : (p 0 : ℚ) = 2 ^ G.n * G.q 0 := by simpa using (hp 0 (Nat.zero_le _)).2.2
  have hpow : (2 : ℚ) ^ G.n = 2 ^ (G.n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel G.hn]
  have hDq : (D : ℚ) = 2 * 2 ^ (G.n - 1) * (1 + G.q 0) := by
    simp only [D, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hrootNum, hpow]
    ring
  -- Off the root, the potential is the same rational multiple of `q` at every state.
  have hcq (i : ℕ) (hi : 0 < i) (hle : i ≤ G.n + 1) :
      (c i : ℚ) = -(2 ^ (G.n - 1)) * G.q i := by
    by_cases hn : i ≤ G.n
    · have he : i - 1 + (G.n - i) = G.n - 1 := by omega
      simp only [c, if_neg hi.ne']
      push_cast
      rw [(hp i hn).2.2, ← mul_assoc, ← pow_add, he, neg_mul]
    · have he : i = G.n + 1 := by omega
      subst i
      simp [hacc, G.q_acc]
  refine {
    D := D
    pos := by dsimp [D]; positivity
    gain := ?_
    c := c
    root_ne := by rw [hc0]; positivity
    reject := by simp [c, G.hn.ne', hrejectNum]
    accept := hacc
    size := ?_
    defect := ?_
    root_dvd := ?_
    level := ?_ }
  · have h := mul_le_mul_of_nonneg_left G.q0 (by positivity : (0 : ℚ) ≤ 2 ^ G.n)
    rw [← hrootNum] at h
    have hh : 4 * p 0 ≤ 3 * 2 ^ G.n := by
      exact_mod_cast (show 4 * (p 0 : ℚ) ≤ 3 * 2 ^ G.n by linarith)
    dsimp [D]
    rw [pow_succ]
    omega
  · intro i hi
    have hD : 2 ^ G.n ≤ D := Nat.le_add_right _ _
    by_cases hz : i = 0
    · subst i
      rw [hc0, abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le G.n 1)).trans hD
    · have hpi : p i ≤ 2 ^ (G.n - i) := by
        by_cases hn : i ≤ G.n
        · exact (hp i hn).2.1
        · simp [p, hn]
      have hb : 2 ^ (i - 1) * p i ≤ D := calc
        _ ≤ 2 ^ (i - 1) * 2 ^ (G.n - i) := Nat.mul_le_mul_left _ hpi
        _ = 2 ^ (i - 1 + (G.n - i)) := (pow_add ..).symm
        _ ≤ 2 ^ G.n := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ D := hD
      simp only [c, if_neg hz, abs_neg, abs_of_nonneg (by positivity :
        0 ≤ (2 : ℤ) ^ (i - 1) * (p i : ℤ))]
      exact_mod_cast hb
  · intro i hi
    obtain ⟨hs, hsa⟩ := G.h_alt i hi
    have hnext := hcq (i + 1) (by omega) (by omega)
    have hside := hcq (G.alt i) (by omega) hsa
    have hr := G.recur i hi
    by_cases hz : i = 0
    · subst i
      rw [if_pos rfl]
      apply Rat.intCast_inj.mp
      push_cast
      rw [hc0q, hnext, hside, hDq]
      linear_combination -(2 : ℚ) ^ (G.n - 1) * hr
    · rw [if_neg hz]
      apply Rat.intCast_inj.mp
      push_cast
      rw [hcq i (by omega) (by omega), hnext, hside]
      linear_combination -(2 : ℚ) ^ (G.n - 1) * hr
  · intro i hi
    rw [hc0]
    exact pow_dvd_pow _ (by omega)
  · intro i hi hpos
    refine ⟨-(p i : ℤ), (hp i hi.le).1.natCast.neg, ?_⟩
    simp [c, hpos.ne']

end E1
