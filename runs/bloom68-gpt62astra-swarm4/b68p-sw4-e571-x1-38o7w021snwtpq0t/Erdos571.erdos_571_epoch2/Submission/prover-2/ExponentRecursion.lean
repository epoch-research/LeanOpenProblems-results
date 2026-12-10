import Submission.RealScheme

namespace Erdos571.Rooted

/-- The lift acts on the exponent minus one by `x ↦ 1 / (k + 1 - x)`. -/
theorem lift_exponent (a b k : ℕ) (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) :
    2 - ((a + (k - 1) * b : ℕ) : ℝ) / (a + k * b : ℕ) =
      1 + 1 / ((k : ℝ) + 1 - (1 - (a : ℝ) / b)) := by
  have hb : 0 < b := ha.trans_le hab
  push_cast [Nat.cast_sub hk]
  rw [show (k : ℝ) + 1 - (1 - (a : ℝ) / b) = k + (a : ℝ) / b by ring]
  field_simp
  ring

variable (hzero : Scheme 1 1)
    (hstep : ∀ (a b k : ℕ), 0 < a → a ≤ b → 0 < k → Scheme a b →
      Scheme (a + (k - 1) * b) (a + k * b))
include hzero hstep

/-- Every pair `0 < m ≤ n` is a common positive multiple of a scheme pair.
When `m < n`, divide `m - 1` by `t = n - m` to write `m = r + j*t` with
`1 ≤ r ≤ t`. A lift with `k = j + 1` takes `(r,t)` to `(m,n)`, and commutes
with common scaling. The recursive denominator `t` is strictly smaller than `n`. -/
private theorem scheme_scaled (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ a b d : ℕ, 0 < a ∧ a ≤ b ∧ 0 < d ∧ m = d * a ∧ n = d * b ∧ Scheme a b := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    rcases eq_or_lt_of_le hmn with heq | hlt
    · exact ⟨1, 1, m, by decide, le_rfl, hm, by simp, by simpa using heq.symm, hzero⟩
    · let t := n - m
      let j := (m - 1) / t
      let r := (m - 1) % t + 1
      have ht : 0 < t := Nat.sub_pos_of_lt hlt
      have htn : t < n := Nat.sub_lt (hm.trans_le hmn) hm
      have hr : r ≤ t := Nat.mod_lt _ ht
      have hm' : m = r + j * t := by
        have hdiv := Nat.mod_add_div' (m - 1) t
        dsimp [r, j]
        omega
      obtain ⟨a, b, d, ha, hab, hd, hra, htb, hs⟩ := ih t htn r (Nat.zero_lt_succ _) hr
      refine ⟨a + j * b, a + (j + 1) * b, d, Nat.add_pos_left ha _,
        Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_succ j)) a, hd, ?_, ?_, ?_⟩
      · rw [hm', hra, htb]
        ring
      · calc
          n = m + t := by dsimp [t]; omega
          _ = d * (a + (j + 1) * b) := by rw [hm', hra, htb]; ring
      · simpa using hstep a b (j + 1) ha hab (Nat.zero_lt_succ _) hs

/-- Every rational exponent in `[1,2)` is realized, given the base and lift schemes. -/
theorem rational_scheme (α : ℚ) (hα : 1 ≤ α) (h2 : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ (α : ℝ) = 2 - (a : ℝ) / b ∧ Scheme a b := by
  let x := 2 - α
  have hp : 0 < x.num := Rat.num_pos.mpr (sub_pos.mpr h2)
  have hpq : x.num ≤ x.den := Rat.num_le_denom_iff.mpr (by dsimp [x]; linarith)
  obtain ⟨a, b, d, ha, hab, hd, hm, hn, hs⟩ :=
    scheme_scaled hzero hstep x.num.toNat x.den (by omega) (by omega)
  refine ⟨a, b, ha, hab, ?_, hs⟩
  have hm' : x.num = (d * a : ℕ) := by rw [← hm, Int.toNat_of_nonneg hp.le]
  have hx : (x : ℝ) = (a : ℝ) / b := by
    rw [Rat.cast_def, hm', hn]
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hd.ne')
  have hx' : (2 : ℝ) - α = (a : ℝ) / b := by simpa [x] using hx
  linarith

end Erdos571.Rooted
