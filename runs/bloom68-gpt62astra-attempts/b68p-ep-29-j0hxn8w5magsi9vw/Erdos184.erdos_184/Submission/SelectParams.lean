import Submission.Rich

/-! Integer scales, stopping rule and rounding estimates for the dense selector. -/

namespace EG184

/-- The (positive) dyadic rank used in the density test. -/
def selectorEll (n : ℕ) : ℕ := n.log2 + 1

/-- Maximum permitted one-stage growth at the stopping time. -/
def selectorK : ℕ := 32 ^ 128

/-- `R₀ = ℓ^64`, `Rⱼ₊₁ = Rⱼ^32`. -/
def selectorScale (n j : ℕ) : ℕ := (selectorEll n) ^ (64 * 32 ^ j)

@[simp] theorem selectorScale_zero (n : ℕ) : selectorScale n 0 = (selectorEll n)^64 := by
  simp [selectorScale]

theorem selectorScale_succ (n j : ℕ) : selectorScale n (j+1) = (selectorScale n j)^32 := by
  simp only [selectorScale, pow_succ (32 : ℕ), ← pow_mul, Nat.mul_assoc]

theorem selectorScale_pos (n j : ℕ) : 0 < selectorScale n j :=
  Nat.pow_pos (Nat.succ_pos _)

theorem selectorScale_mono (n : ℕ) : Monotone (selectorScale n) :=
  fun _ _ h => Nat.pow_le_pow_right (Nat.succ_pos _)
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) h))

/-- A bounded sequence of sizes has a cheap step. Before the first cheap step,
all the multiplicative growth can be charged to the final size. -/
theorem exists_growth_gap {K n : ℕ} (hK : 1 ≤ K) (s : ℕ → ℕ) (hb : ∀ j, s j ≤ n) :
    ∃ j, s (j+1) ≤ K * s j ∧ K^j * s 0 ≤ s j := by
  classical
  have hex : ∃ j, s (j+1) ≤ K * s j := by
    by_contra! h
    have hg (j : ℕ) : j ≤ s j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hmul : s j ≤ K * s j := by simpa only [one_mul] using Nat.mul_le_mul_right (s j) hK
        exact Nat.succ_le_of_lt (ih.trans_lt (hmul.trans_lt (h j)))
    have := (hg (n+1)).trans (hb (n+1))
    omega
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  suffices ∀ i ≤ Nat.find hex, K^i * s 0 ≤ s i from this _ le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hprev := ih (Nat.le_of_succ_le hi)
    have hlt := not_le.mp (Nat.find_min hex (Nat.lt_of_succ_le hi))
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left K hprev).trans hlt.le

private theorem log_factor_small (m : ℕ) (hm : 64 ≤ m) :
    (640000 * (m+1))^2 < 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ (2 : ℕ)]
    have h : (m+1+1)^2 ≤ 2*(m+1)^2 := by nlinarith
    calc
      (640000 * (m+1+1))^2 = 640000^2 * (m+1+1)^2 := mul_pow ..
      _ ≤ 640000^2 * (2 * (m+1)^2) := Nat.mul_le_mul_left _ h
      _ = (640000 * (m+1))^2 * 2 := by ring
      _ < 2^m * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)

set_option exponentiation.threshold 10000 in
/-- Only the stopping index needs this estimate. Its growth bound gives
`(32^j)^4 ≤ ℓ`; the log-factor estimate absorbs `64 * 10000 * (log₂ ℓ + 1)`.
No real logarithm, root or asymptotic hypothesis occurs in the conclusion. -/
theorem selectorScale_budget {n j : ℕ} (hlarge : 2^64 ≤ selectorEll n)
    (hj : selectorK^j ≤ (selectorEll n)^32) : (selectorScale n j)^10000 ≤ n := by
  let L := selectorEll n
  let q := 32 ^ j
  have hL : 0 < L := Nat.succ_pos _
  have hn : n ≠ 0 := by rintro rfl; norm_num [selectorEll] at hlarge
  have hm : 64 ≤ L.log2 := (Nat.le_log2 hL.ne').mpr hlarge
  have hq : q^4 ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 32 ≠ 0)).mp
    convert hj using 1
    simp only [q, selectorK, ← pow_mul]
    congr 1
    omega
  have hq2 : q^2 ≤ L := (Nat.pow_le_pow_right (by positivity : 0 < q) (by decide : 2 ≤ 4)).trans hq
  have hc : (640000 * (L.log2+1))^2 < L := (log_factor_small _ hm).trans_le (Nat.log2_self_le hL.ne')
  have hprod : (640000 * (L.log2+1)) * q < L := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, pow_two L]
    exact Nat.mul_lt_mul_of_lt_of_le hc hq2 (by positivity)
  have he : (L.log2+1) * (64 * q * 10000) ≤ n.log2 := by
    have h : (L.log2+1) * (64 * q * 10000) < n.log2 + 1 := by
      change _ < L
      convert hprod using 1; ring
    omega
  calc
    (selectorScale n j)^10000 = L^(64*q*10000) := (pow_mul L (64*q) 10000).symm
    _ ≤ (2^(L.log2+1))^(64*q*10000) := Nat.pow_le_pow_left Nat.lt_log2_self.le _
    _ = 2^((L.log2+1)*(64*q*10000)) := (pow_mul ..).symm
    _ ≤ 2^n.log2 := Nat.pow_le_pow_right (by decide) he
    _ ≤ n := Nat.log2_self_le hn

/-- A single explicit lower bound on the ambient order suffices. -/
theorem selector_large_of_le {n k : ℕ} (hn : 2^k ≤ n) : k ≤ selectorEll n := by
  have hp : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  exact ((Nat.le_log2 hp.ne').mpr hn).trans (Nat.le_succ _)

/-- Losing at most a factor of two when rounding down a positive quotient. -/
theorem le_twice_div_mul {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) : n ≤ 2 * (n / b) * b := by
  have h1 := Nat.div_pos hbn hb
  have h2 := Nat.lt_mul_div_succ n hb
  have h3 : n/b + 1 ≤ 2 * (n/b) := by omega
  exact h2.le.trans ((Nat.mul_le_mul_left b h3).trans_eq (Nat.mul_comm ..))

/-- With integer richness `2d`, `d = ⌊n/(2R)⌋`, the scaled rich-order cut
implies expansion at `⌊n/(16R²)⌋`. -/
theorem selector_round_cut {n R z e : ℕ} (hR : 0 < R) (hRn : 2*R ≤ n)
    (h : (n / (2*R))^2 * z ≤ n * e) : n / (16*R^2) * z ≤ e := by
  let d := n / (2*R)
  have hn : 0 < n := (by positivity : 0 < 2*R).trans_le hRn
  have hd : n^2 ≤ (16*R^2) * d^2 := calc
    _ ≤ (2*d*(2*R))^2 := Nat.pow_le_pow_left (le_twice_div_mul (by positivity) hRn) 2
    _ = _ := by ring
  have hq : n * (n/(16*R^2)) ≤ d^2 := by
    apply Nat.le_of_mul_le_mul_right (c := 16*R^2) _ (by positivity)
    calc
      _ = n * (n/(16*R^2) * (16*R^2)) := Nat.mul_assoc ..
      _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
      _ ≤ _ := by simpa only [pow_two n, Nat.mul_comm (16*R^2)] using hd
  apply Nat.le_of_mul_le_mul_left (c := n) _ hn
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right z hq).trans h

set_option exponentiation.threshold 10000 in
/-- Integer version of the exponent slack for the retained graph. -/
theorem selector_retained_power {R n : ℕ} (hR : 64 ≤ R) (hn : R^10000 ≤ n) :
    n^19 ≤ (n / (32*R^64))^20 := by
  have hr : 0 < R := by omega
  have hbig : (64*R^64)^20 ≤ n := calc
    _ ≤ (R^65)^20 := Nat.pow_le_pow_left (by rw [pow_succ R 64, mul_comm]; gcongr) 20
    _ = R^(65*20) := (pow_mul ..).symm
    _ ≤ R^10000 := Nat.pow_le_pow_right (i := 65*20) (j := 10000) hr (by decide)
    _ ≤ n := hn
  have hb : 0 < 32*R^64 := by positivity
  have hbn : 32*R^64 ≤ n := calc
    _ ≤ 64*R^64 := Nat.mul_le_mul_right _ (by decide)
    _ = (64*R^64)^1 := (pow_one _).symm
    _ ≤ (64*R^64)^20 := Nat.pow_le_pow_right (by positivity) (by decide)
    _ ≤ n := hbig
  let t := n / (32*R^64)
  have ht : n ≤ 64*R^64*t := (le_twice_div_mul hb hbn).trans_eq (by dsimp [t]; ring)
  apply Nat.le_of_mul_le_mul_right (c := n) _ (hb.trans_le hbn)
  calc
    n^19 * n = n^20 := (pow_succ ..).symm
    _ ≤ (64*R^64*t)^20 := Nat.pow_le_pow_left ht _
    _ = (64*R^64)^20 * t^20 := mul_pow ..
    _ ≤ n * t^20 := Nat.mul_le_mul_right _ hbig
    _ = _ := Nat.mul_comm ..

end EG184
