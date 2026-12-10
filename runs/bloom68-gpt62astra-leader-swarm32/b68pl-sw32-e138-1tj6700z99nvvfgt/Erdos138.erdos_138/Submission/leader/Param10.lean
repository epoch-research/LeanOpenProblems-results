import FormalConjecturesUtil
/-! # The large-bias bound for the generic word family -/
namespace E138
private lemma generic_dyadic (L k : ℕ) (hk : 16 ≤ k) :
    let N : ℕ := 2^(L*k)
    let s : ℕ := 2^(128*(L+1))
    2*(((N+1)^2:ℕ):ℝ)*(1/(s:ℝ))^(k/16) < 1/2 := by
  dsimp
  have hdiv : 1 ≤ k/16 := by omega
  have hk' : k ≤ 32*(k/16) := by omega
  have hpow : 4 + (L*k)*2 < (128*(L+1))*(k/16) := by
    nlinarith [Nat.mul_le_mul_left L hk']
  have h2 : 1 ≤ (2:ℕ)^(L*k) := Nat.one_le_pow _ _ (by decide)
  have hnorm : (4:ℕ)*(2^(L*k)+1)^2 < (2^(128*(L+1)))^(k/16) := by
    calc
      (4:ℕ)*(2^(L*k)+1)^2 ≤ 4*(2*2^(L*k))^2 := by gcongr; omega
      _ = 2^(4 + (L*k)*2) := by rw [pow_add, pow_mul]; ring
      _ < (2^(128*(L+1)))^(k/16) := by
        rw [←pow_mul]
        exact Nat.pow_lt_pow_right (by decide) hpow
  rw [one_div_pow]
  have hx : (0:ℝ) < ((2:ℕ)^(128*(L+1)):ℕ)^(k/16) := by positivity
  push_cast at hx ⊢
  rw [←div_eq_mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast (show 2 * (2^(L*k)+1)^2 * 2 < 1 * (2^(128*(L+1)))^(k/16) by nlinarith only [hnorm])
theorem param10_generic (B m L : ℕ) (hB : 0 < B) (hm : 0 < m) :
    ∀ᶠ t : ℕ in Filter.atTop,
      let k := B*(m*t)
      let N : ℕ := 2^(L*k)
      let s : ℕ := 2^(128*(L+1))
      2*(((N+1)^2:ℕ):ℝ)*(1/(s:ℝ))^(k/16) < 1/2 := by
  filter_upwards [Filter.eventually_ge_atTop (16:ℕ)] with t ht
  have h1 := Nat.le_mul_of_pos_left t hm
  have h2 := Nat.le_mul_of_pos_left (m*t) hB
  exact generic_dyadic L _ ((ht.trans h1).trans h2)
end E138
