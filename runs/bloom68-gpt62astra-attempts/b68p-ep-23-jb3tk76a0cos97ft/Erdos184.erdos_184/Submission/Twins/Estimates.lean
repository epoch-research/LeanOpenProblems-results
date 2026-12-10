import Submission.DRC.Bounds

/-! Integer budgets for the exceptional paths. All comparisons of large
powers are reduced to comparisons of their exponents. -/

namespace EG.Twins
open DRC (pow_mono_exp pow_pos_nat)

lemma exception_le_segments {m n : ℕ} (hm : 0 < m) (hn : m^1000000 ≤ n) :
    m^1215000 ≤ n * m^250000 := calc
  _ ≤ m^(1000000+250000) := pow_mono_exp hm (by decide)
  _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ hn

lemma unmatched_budget {m r : ℕ} (hm : 1024 ≤ m) (hr : r ≤ m^7100) :
    ((m^250000+1)*m^333333 * (r*r)) * m^250000 ≤ m^1000000 := by
  have hpos := pow_pos_nat (m := m) (by omega) 250000
  calc
    _ ≤ ((2*m^250000)*m^333333 * (m^7100*m^7100)) * m^250000 := by
      gcongr; omega
    _ = 2*m^(250000+333333+(7100+7100)+250000) := by simp only [pow_add]; ac_rfl
    _ ≤ m*m^(250000+333333+(7100+7100)+250000) := Nat.mul_le_mul_right _ (by omega)
    _ = m^((250000+333333+(7100+7100)+250000)+1) := (pow_succ' ..).symm
    _ ≤ _ := pow_mono_exp (by omega) (by decide)

private lemma absorb {x y : ℕ} (hx : x ≤ y) (hy : 0 < y) :
    x + 1 + (256+5*y) + (256+5*y) ≤ 524*y := by omega

/-- Even charging all four new link edges to one incident primary edge leaves
ample slack for choosing a midpoint, with one extra vertex excluded. -/
lemma midpoint_budget {m r : ℕ} (hm : 1024 ≤ m) (hr : r ≤ m^7100) :
    r*513 + 1 + (256+5*m^333333) + (256+5*m^333333) < m^950000 := by
  have hp : r*513 ≤ m^333333 := calc
    _ ≤ m^7100 * m := Nat.mul_le_mul hr (by omega)
    _ = m^(7100+1) := (pow_succ ..).symm
    _ ≤ _ := pow_mono_exp (by omega) (by decide)
  have hpos := pow_pos_nat (m := m) (by omega) 333333
  calc
    _ ≤ 524*m^333333 := absorb hp hpos
    _ ≤ m*m^333333 := Nat.mul_le_mul_right _ (by omega)
    _ = m^(333333+1) := (pow_succ' ..).symm
    _ < _ := pow_lt_pow_right₀ (show 1 < m by omega) (by decide)

end EG.Twins
