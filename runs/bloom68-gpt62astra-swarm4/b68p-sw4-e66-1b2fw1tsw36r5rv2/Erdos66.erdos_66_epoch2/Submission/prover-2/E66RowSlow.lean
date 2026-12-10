import Submission.E66Slow

/-! # Paying the absolute bad-row budget before choosing any physical prime

At shape index `i`, `d = 2^i`. The inner bill is a tag *exponent*, not a tag
width. The diagonal `i` in the finite bill pays every fixed exponential loss
and every fixed multiple of the degree exponent eventually. The `+4` in the
shape lookahead is the same one used by the cohort's private grid.
-/
noncomputable section
namespace E66RowTags
open Filter

def rowBadRate (d s : ℕ) : ℝ := 2048*d/(2:ℝ)^(s/4)

private def bill (i : ℕ) : ℝ := (2:ℝ)^(i*(2^i)) * (2048*(2:ℝ)^i) * Real.exp (i*(32:ℝ)^(2^i : ℕ))

/-- Four times the bit length needed for this shape's current diagonal test. -/
def innerNeed (i : ℕ) : ℕ := 4*(⌈bill i⌉₊.log2+1)

theorem rate_of_paid {i s A : ℕ} {K : ℝ} (hs : innerNeed i ≤ s) (ha : A ≤ i) (hk : K ≤ i) :
    (2:ℝ)^(A*(2^i)) * rowBadRate (2^i) s ≤ Real.exp (-K*(32:ℝ)^(2^i : ℕ)) := by
  let d : ℕ := 2^i
  have hn : ⌈bill i⌉₊.log2+1 ≤ s/4 := by unfold innerNeed at hs; omega
  have H : bill i ≤ (2:ℝ)^(s/4) := (Nat.le_ceil _).trans (by
    exact_mod_cast (Nat.lt_log2_self (n:=⌈bill i⌉₊)).le.trans (Nat.pow_le_pow_right (n:=2) (by decide) hn))
  have hpow : (2:ℝ)^(A*d) ≤ 2^(i*d) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ha)
  have he : Real.exp (K*(32:ℝ)^d) ≤ Real.exp (i*(32:ℝ)^d) := Real.exp_le_exp.mpr (by gcongr)
  change (2:ℝ)^(A*d) * (2048*d/2^(s/4)) ≤ _
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity)]
  apply le_trans _ H
  change _ ≤ (2:ℝ)^(i*d)*(2048*2^i)*Real.exp (i*(32:ℝ)^d)
  have hd : (d:ℝ) = (2:ℝ)^i := by simp [d]
  rw [hd]; gcongr

/-- Quantifiers in the desired order: choose the inner clock once, then test
with arbitrary `A,K`. Neither depends on the tag, target, layout or dyad. -/
theorem eventually_rate (J : E66Slow.Clock 4) (paid : ∀ᶠ s : ℕ in atTop, innerNeed (J (s+4)) ≤ s)
    (A : ℕ) (K : ℝ) : ∀ᶠ s : ℕ in atTop, let d := 2^(J (s+4))
      (2:ℝ)^(A*d) * rowBadRate d s ≤ Real.exp (-K*(32:ℝ)^d) := by
  obtain ⟨K',hK'⟩ := exists_nat_ge K
  filter_upwards [paid,J.grows.eventually_ge_atTop (max A K')] with s hs hi
  have hb := hi.trans (J.mono (Nat.le_add_right s 4))
  exact rate_of_paid hs ((le_max_left ..).trans hb) (hK'.trans (by exact_mod_cast (le_max_right ..).trans hb))
end E66RowTags
