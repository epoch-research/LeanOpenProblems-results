import FormalConjecturesUtil

/-! # The numerical parameter for cleaning a cut-dense core

Four successive integer square roots give the maximal `a` with `a ^ 16 ≤ n`.
For this parameter the logarithmic cost of every residual of size `m ≤ n/a`
is at most `n`, even including the factor `2` in the cost bound.
-/

namespace EG184

/-- The floor of the sixteenth root, using only integer square roots. -/
def coreParamRoot (n : ℕ) : ℕ := n.sqrt.sqrt.sqrt.sqrt

theorem le_coreParamRoot_iff {b n : ℕ} : b ≤ coreParamRoot n ↔ b ^ 16 ≤ n := by
  simp only [coreParamRoot, Nat.le_sqrt', ← Nat.pow_mul]

/-- The exact floor inequalities, valid even at `n = 0`. -/
theorem coreParamRoot_bounds (n : ℕ) :
    coreParamRoot n ^ 16 ≤ n ∧ n < (coreParamRoot n + 1) ^ 16 :=
  ⟨le_coreParamRoot_iff.mp le_rfl,
    lt_of_not_ge fun h => Nat.not_succ_le_self _ (le_coreParamRoot_iff.mpr h)⟩

/-- Above the fixed threshold, the gap to the next sixteenth power is
covered by one additional factor of `a`. -/
theorem coreParamRoot_upper {n : ℕ} (hbase : (10 ^ 8) ^ 16 ≤ n) :
    n ≤ coreParamRoot n ^ 17 := by
  let a := coreParamRoot n
  have ha : 10 ^ 8 ≤ a := le_coreParamRoot_iff.mpr hbase
  have hc : 2 ^ 16 ≤ a := (by decide : (2 : ℕ) ^ 16 ≤ 10 ^ 8).trans ha
  calc
    n ≤ (a + 1) ^ 16 := (coreParamRoot_bounds n).2.le
    _ ≤ (2 * a) ^ 16 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 16 * a ^ 16 := Nat.mul_pow ..
    _ ≤ a * a ^ 16 := Nat.mul_le_mul_right _ hc
    _ = a ^ 17 := (pow_succ' a 16).symm

/-- For `n ≤ a^17`, even twice the bit length of `n` fits in `a`.
Indeed `q = ⌊√a⌋` satisfies `a < (q+1)^2 ≤ 2^(2q)` and `68*q ≤ q² ≤ a`. -/
theorem core_param_log_bound {a n : ℕ} (ha : 10 ^ 8 ≤ a) (hn : n ≤ a ^ 17) :
    2 * (Nat.log2 n + 1) ≤ a := by
  let q := a.sqrt
  have hq : 68 ≤ q := Nat.le_sqrt'.mpr ((by decide : (68 : ℕ) ^ 2 ≤ 10 ^ 8).trans ha)
  obtain rfl | hn0 := eq_or_ne n 0
  · simp only [Nat.log2_zero]; omega
  have hp : a < (2 ^ q) ^ 2 := (Nat.lt_succ_sqrt' a).trans_le
    (Nat.pow_le_pow_left Nat.lt_two_pow_self 2)
  have hnexp : n < 2 ^ ((q * 2) * 17) := calc
    _ ≤ a ^ 17 := hn
    _ < ((2 ^ q) ^ 2) ^ 17 := Nat.pow_lt_pow_left hp (by decide)
    _ = _ := by rw [Nat.pow_mul, Nat.pow_mul]
  have hlog := (Nat.log2_lt hn0).mpr hnexp
  calc
    2 * (Nat.log2 n + 1) ≤ 68 * q := by omega
    _ ≤ q * q := Nat.mul_le_mul_right q hq
    _ ≤ a := Nat.sqrt_le a

/-- Uniform residual bound. No positivity, lower bound, or maximality
assumption on `m` is needed. -/
theorem core_param_residual_le {a n m : ℕ} (ha : 10 ^ 8 ≤ a) (hhi : n ≤ a ^ 17)
    (hm : m ≤ n / a) : 2 * m * (Nat.log2 m + 1) ≤ n := by
  have hl := core_param_log_bound ha ((hm.trans (Nat.div_le_self n a)).trans hhi)
  calc
    2 * m * (Nat.log2 m + 1) = m * (2 * (Nat.log2 m + 1)) := by ac_rfl
    _ ≤ (n / a) * a := Nat.mul_le_mul hm hl
    _ ≤ n := Nat.div_mul_le_self n a

/-- One choice of parameter works for *every* possible residual size. -/
theorem exists_core_param_residual {n t : ℕ} (hbase : (10 ^ 8) ^ 16 ≤ n) (ht16 : t ^ 16 ≤ n) :
    ∃ a : ℕ, 10 ^ 8 ≤ a ∧ t ≤ a ∧ a ^ 16 ≤ n ∧ n ≤ a ^ 17 ∧
      ∀ m ≤ n / a, 2 * m * (Nat.log2 m + 1) ≤ n := by
  have ha := le_coreParamRoot_iff.mpr hbase
  have hhi := coreParamRoot_upper hbase
  exact ⟨coreParamRoot n, ha, le_coreParamRoot_iff.mpr ht16, (coreParamRoot_bounds n).1,
    hhi, fun _ hm => core_param_residual_le ha hhi hm⟩

/-- Endpoint version with the `4*n` budget used in the cleaner. -/
theorem exists_core_param {n t : ℕ} (_ht : 1 ≤ t) (hbase : (10 ^ 8) ^ 16 ≤ n)
    (ht16 : t ^ 16 ≤ n) : ∃ a : ℕ, 10 ^ 8 ≤ a ∧ t ≤ a ∧ a ^ 16 ≤ n ∧ n ≤ a ^ 17 ∧
      2 * (n / a) * (Nat.log2 (n / a) + 1) ≤ 4 * n := by
  obtain ⟨a, ha, hta, hlo, hhi, hcost⟩ := exists_core_param_residual hbase ht16
  exact ⟨a, ha, hta, hlo, hhi, (hcost _ le_rfl).trans (by omega)⟩

end EG184
