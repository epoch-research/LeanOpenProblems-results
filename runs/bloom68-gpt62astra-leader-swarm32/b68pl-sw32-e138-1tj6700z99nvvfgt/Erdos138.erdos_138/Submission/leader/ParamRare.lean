import FormalConjecturesUtil
/-! # Eventual smallness of the exceptional-pattern term in the sparse splice -/
namespace E138
open Filter Finset

/-- Elementary Bernoulli bound, for the reciprocal integer bias. -/
private lemma sparse_block_halves (s : ℕ) (hs : 2 ≤ s) :
    (1 - 1/(s:ℝ)) ^ s ≤ 1/2 := by
  have h1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hpos : 0 < (s : ℝ) := by linarith
  have h0 : 0 ≤ (1 - 1/(s:ℝ)) := sub_nonneg.mpr ((div_le_one hpos).mpr h1)
  have hpow := one_add_mul_le_pow (show -2 ≤ (1 / (s:ℝ)) by linarith [show 0 ≤ 1/(s:ℝ) by positivity]) s
  have hsne := hpos.ne'
  have hden : (2:ℝ) ≤ (1 + 1/(s:ℝ)) ^ s := by simpa only [one_div, mul_inv_cancel₀ hsne, one_add_one_eq_two] using hpow
  have hp : 0 < (1 + 1 / (s : ℝ)) := by positivity
  have hinv : 1 - 1/(s : ℝ) ≤ 1 / (1+1/(s:ℝ)) := by
    rw [le_div_iff₀ hp]; nlinarith [sq_nonneg (1/(s:ℝ))]
  refine (pow_le_pow_left₀ h0 hinv s).trans ?_
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- Fixed polynomial factors and the growth of the auxiliary table alphabet are absorbed by
geometric decay with the chosen scales. -/
theorem rare_term_eventual (L s C : ℕ) (hs : 2 ≤ s) :
    let B := 128*s*(L+1); let m := (B+1)^3
    ∀ᶠ t : ℕ in atTop,
      let k := B*m*t; let Q := m.factorial * (2^(3*(L+1)*t) + m) + 1
      2 * ((((k+1)^C * Q^(3*m+8*(B+1)^2) : ℕ)) : ℝ) * (1-1/(s:ℝ))^(k/2) < 1/2 := by
  dsimp only
  let B := 128 * s * (L+1)
  let m := (B+1)^3
  let E := 3*m+8*(B+1)^2
  let A := 3*(L+1)*E
  let M := m.factorial*(m+1)+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hslack : 2*s*(A+1) ≤ B*m := by
    have hEm : E ≤ 11*m := by
      dsimp [E,m]; nlinarith [show 0 ≤ (B:ℤ)^3 by positivity]
    have hAm : A ≤ 33*(L+1)*m := calc
      A ≤ 3*(L+1)*(11*m) := Nat.mul_le_mul_left _ hEm
      _ = _ := by ring
    dsimp [B]
    nlinarith [Nat.mul_le_mul_left (2*s) hAm, Nat.mul_le_mul_left s (show 1 ≤ (L+1)*m from (show 0 < (L+1)*m by positivity))]
  let W : ℝ := 2 * ((B*m+1 : ℕ) : ℝ)^C * (M:ℝ)^E
  have hl : Tendsto (fun t : ℕ ↦ W*((t:ℝ)^C * ((1/2 : ℝ)^t))) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one C (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul W
  filter_upwards [hl.eventually_lt_const (by norm_num : (0:ℝ)<1/2), eventually_gt_atTop (0:ℕ)] with t ht htpos
  let k := B*m*t
  let a := 2 ^ (3*(L+1)*t)
  let Q := m.factorial*(a+m)+1
  change 2 * (((k+1)^C * Q^E : ℕ) : ℝ) * (1-1/(s:ℝ))^(k/2) < 1/2
  have hq : Q ≤ M*a := by
    have ha : 1 ≤ a := pow_pos (by decide : 0<(2:ℕ)) _
    dsimp [Q,M]
    nlinarith [Nat.mul_le_mul_left (m.factorial*m) ha]
  have hka : k+1 ≤ (B*m+1)*t := by dsimp [k]; nlinarith
  have hraw : (k+1)^C * Q^E ≤ (((B*m+1)*t)^C * M^E) * 2^(A*t) := calc
    (k+1)^C * Q^E ≤ ((B*m+1)*t)^C * (M*a)^E := Nat.mul_le_mul (Nat.pow_le_pow_left hka _) (Nat.pow_le_pow_left hq _)
    _ = _ := by simp only [a,A,mul_pow,←pow_mul]; ring_nf
  have hbase : 0 ≤ 1 - 1/(s:ℝ) := by
    have h1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    exact sub_nonneg.mpr ((div_le_one (by positivity)).2 h1)
  have hdec : (1 - 1/(s:ℝ)) ^ (k/2) ≤ (1/2 : ℝ) ^ ((A+1)*t) := calc
    _ ≤ _ := pow_le_pow_of_le_one hbase (by linarith [show 0 ≤ 1/(s:ℝ) by positivity])
      (show s*((A+1)*t) ≤ k/2 by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
        dsimp [k]
        nlinarith [Nat.mul_le_mul_right t hslack])
    _ = ((1 - 1 / (s : ℝ))^s) ^ ((A+1)*t) := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hbase s) (sparse_block_halves _ hs) _
  refine lt_of_le_of_lt ?_ ht
  change _ ≤ W * ((t:ℝ)^C * (1/2 :ℝ)^t)
  have hcast : (((k+1)^C * Q^E : ℕ) : ℝ) ≤ ((((B*m+1)*t)^C * M^E : ℕ) : ℝ) * 2^(A*t) := by exact_mod_cast hraw
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hcast (by norm_num)) hdec (pow_nonneg hbase _) (by positivity)).trans_eq ?_
  rw [show (A+1)*t=A*t+t by ring, pow_add (1/2:ℝ) (A*t) t]
  have he : (2:ℝ)^(A*t) * (1/2)^(A*t)=1 := by rw [← mul_pow]; norm_num
  calc _ = (W * ((t:ℝ)^C*(1/2:ℝ)^t)) * ((2:ℝ)^(A*t)*(1/2:ℝ)^(A*t)) := by
             simp only [W, Nat.cast_mul, Nat.cast_pow, mul_pow]; ring
       _ = _ := by rw [he,mul_one]
end E138
