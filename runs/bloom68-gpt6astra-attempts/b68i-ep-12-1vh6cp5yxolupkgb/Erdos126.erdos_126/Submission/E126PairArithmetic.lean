import FormalConjecturesUtil

/-! The 2-adic correction and elementary height comparison at the natural-coordinate level. -/
namespace E126Architecture

def flat (c : ℕ) : ℕ := c / Nat.gcd 2 c

lemma flat_dvd (c : ℕ) : flat c ∣ c := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 2 c)

lemma flat_factorization {c : ℕ} (hc : c ≠ 0) (p : ℕ) :
    (flat c).factorization p = c.factorization p -
      if p = 2 then min 1 (c.factorization p) else 0 := by
  rw [flat, Nat.factorization_div (Nat.gcd_dvd_right 2 c),
    Nat.factorization_gcd (by decide) hc]
  by_cases hp : p = 2
  · subst p
    simp [Nat.prime_two.factorization]
  · simp [Nat.prime_two.factorization, hp]

lemma flat_factorization_odd {c p : ℕ} (hc : c ≠ 0) (hp : p ≠ 2) :
    (flat c).factorization p = c.factorization p := by simp [flat_factorization hc, hp]

lemma flat_factorization_two_threshold {c h : ℕ} (hc : c ≠ 0) (hh : 0 < h) :
    h ≤ (flat c).factorization 2 ↔ h + 1 ≤ c.factorization 2 := by
  rw [flat_factorization hc]
  simp only [ite_true]
  omega

/-- One uniform proof, without an odd/even split or a square root. -/
lemma flat_sum_height_bounds {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    max u v ≤ flat (u + v)^2 ∧ flat (u + v) ≤ 2 * max u v := by
  let c := u + v
  let g := Nat.gcd 2 c
  let f := flat c
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left c (by decide)
  have hgle : g ≤ 2 := Nat.gcd_le_left c (by decide)
  have hmul : f * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right 2 c)
  have hcg : c ≤ 2 * f := by nlinarith
  have hcmax : max u v + 1 ≤ c := by dsimp [c]; rcases le_total u v with h | h <;> simp [max_eq_right h, max_eq_left h] <;> omega
  have hfpos : 0 < f := by dsimp [c] at hcg; omega
  have hmax : max u v ≤ f^2 := by
    by_cases hf : f = 1
    · simp only [hf, one_pow] at *
      omega
    · have hf2 : 2 ≤ f := by omega
      nlinarith
  have hfc : f ≤ c := Nat.div_le_self _ _
  have hcm : c ≤ 2 * max u v := by
    have := le_max_left u v
    have := le_max_right u v
    dsimp [c]
    omega
  exact ⟨hmax, hfc.trans hcm⟩

end E126Architecture
