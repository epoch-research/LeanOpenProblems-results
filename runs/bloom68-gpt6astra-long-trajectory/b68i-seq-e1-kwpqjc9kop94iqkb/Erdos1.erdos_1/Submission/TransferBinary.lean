import Submission.Basic

/-! Binary expansion of a whole-box-independent integer row, with its exact
length and the factor one-half in the normalized maximum. -/

open scoped BigOperators

namespace Erdos1Disproof

theorem row_of_coefficient_box {d k : ℕ} (hk : 0 < k)
    (q : ℕ) (hq : 0 < q) (b : Fin (d + 1) → ℤ)
    (hb : ∀ i, 0 < b i ∧ b i ≤ (q : ℤ))
    (hbox : ∀ c : Fin (d + 1) → ℤ,
      (∀ i, |c i| ≤ (2 : ℤ) ^ k - 1) →
      (∑ i, c i * b i) = 0 → c = 0)
    (B : ℝ) (hsize : (q : ℝ) < 2 * B * (2 : ℝ) ^ (d * k)) :
    ∃ n N : ℕ, 0 < n ∧ N ≠ 0 ∧ ∃ a : Fin n → ℤ,
      (∀ i, 0 < a i ∧ a i ≤ (N : ℤ)) ∧ IndependentRow a ∧
      (N : ℝ) < B * (2 : ℝ) ^ n := by
  let e : Fin ((d + 1) * k) ≃ Fin (d + 1) × Fin k := finProdFinEquiv.symm
  let a : Fin ((d + 1) * k) → ℤ :=
    fun i => (2 : ℤ) ^ ((e i).2 : ℕ) * b (e i).1
  let N := 2 ^ (k - 1) * q
  have hN : 0 < N := Nat.mul_pos (pow_pos (by decide) _) hq
  refine ⟨(d + 1) * k, N, Nat.mul_pos (Nat.succ_pos _) hk,
    ne_of_gt hN, a, ?_, ?_, ?_⟩
  · intro i
    have hp : (2 : ℤ) ^ ((e i).2 : ℕ) ≤ 2 ^ (k - 1) := by
      apply pow_le_pow_right₀ (by norm_num)
      have := (e i).2.isLt
      omega
    constructor
    · exact mul_pos (pow_pos (by norm_num) _) (hb _).1
    · have hh := mul_le_mul hp (hb (e i).1).2 (le_of_lt (hb _).1)
        (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)
      simpa only [a, N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh
  · intro c hc hz
    let f : Fin (d + 1) × Fin k → ℤ := fun p => c (e.symm p)
    have hf : Ternary f := fun p => hc (e.symm p)
    have hz' : (∑ p, f p * ((2 : ℤ) ^ (p.2 : ℕ) * b p.1)) = 0 := by
      have hs := Fintype.sum_equiv e (fun i => c i * a i)
        (fun p => f p * ((2 : ℤ) ^ (p.2 : ℕ) * b p.1)) (by
          intro i
          simp only [f, a, Equiv.symm_apply_apply])
      exact hs.symm.trans hz
    have hzero := binary_expansion_no_relation k b hbox f hf hz'
    funext i
    have hi := congrFun hzero (e i)
    simpa only [f, Equiv.symm_apply_apply, Pi.zero_apply] using hi
  · have hp : (2 : ℝ) ^ (k - 1) * 2 * 2 ^ (d * k) =
        2 ^ ((d + 1) * k) := by
      rw [← pow_succ, Nat.sub_add_cancel hk, ← pow_add]
      congr 1
      ring
    have hh := mul_lt_mul_of_pos_left hsize
      (pow_pos (by norm_num : (0 : ℝ) < 2) (k - 1))
    have hright : (2 : ℝ) ^ (k - 1) * (2 * B * 2 ^ (d * k)) =
        B * 2 ^ ((d + 1) * k) := by
      rw [← hp]
      ring
    rw [hright] at hh
    simpa only [N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh

end Erdos1Disproof
