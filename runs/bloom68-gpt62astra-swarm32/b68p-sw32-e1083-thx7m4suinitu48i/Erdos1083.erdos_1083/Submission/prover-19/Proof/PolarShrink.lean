import FormalConjecturesUtil

/-!
# Two-pass numerical contraction (f196, §3)

`eventually_twoPass_shrink` turns three *natural-number* schedule inequalities into
simultaneous bounds on the two child populations and the total recursive weight.
There is one scale ratio for all leaves, even if the parent budgets are underfilled.

The ratio is an integer polylog padding divided by `B^L`. Since `a,b ≥ 1`, one
copy of the padding suffices for either coordinate. In the weight bound the critical
powers cancel, leaving `padding^(a+b-1+ε+1) / (B^L)^ε`, which tends to zero.
No partition, schedule existence, edge-loss estimate or geometric hypothesis is asserted.
-/

namespace Polar24

set_option autoImplicit false

open Filter Topology

noncomputable section

/-- Integer majorant for `K * (1 + log B)^ℓ` when `B = 2^k`. -/
def shrinkPad (K : ℝ) (ℓ k : ℕ) : ℕ := (⌈K⌉₊ + 1) * (k + 1) ^ ℓ

/-- The explicit common dyadic ratio, expressed in `ℝ` to multiply a real scale. -/
def cRat (K : ℝ) (ℓ L k : ℕ) : ℝ := (shrinkPad K ℓ k : ℝ) / ((2 : ℝ) ^ k) ^ L

private theorem one_le_pad (K : ℝ) (ℓ k : ℕ) : 1 ≤ (shrinkPad K ℓ k : ℝ) := by
  have h : 0 < shrinkPad K ℓ k := by unfold shrinkPad; positivity
  exact_mod_cast (show 1 ≤ shrinkPad K ℓ k from h)

private theorem polylog_le_pad (K : ℝ) (ℓ k : ℕ) :
    K * (1 + Real.log ((2 : ℝ) ^ k)) ^ ℓ ≤ (shrinkPad K ℓ k : ℝ) := by
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : 0 ≤ 1 + Real.log ((2 : ℝ) ^ k) := by
    linarith [Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k))]
  have hk : 1 + Real.log ((2 : ℝ) ^ k) ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [Real.log_pow, Nat.cast_add_one]
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k)]
  have hK : K ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by rw [Nat.cast_add_one]; linarith [Nat.le_ceil K]
  simp only [shrinkPad, Nat.cast_mul, Nat.cast_pow]
  exact mul_le_mul hK (pow_le_pow_left₀ hlog hk ℓ) (pow_nonneg hlog _) (Nat.cast_nonneg _)

/-- Any fixed real power of the padding is negligible compared to `q^k`, `q > 1`.
Round the exponent up, not the scale down. -/
private theorem eventually_pad_div_lt (K s : ℝ) (ℓ : ℕ) {q c : ℝ} (hq : 1 < q) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, (shrinkPad K ℓ k : ℝ) ^ s / q ^ k < c := by
  let m := ⌈s⌉₊
  let A : ℝ := (⌈K⌉₊ + 1 : ℕ)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have ht : Tendsto (fun k : ℕ ↦ (A ^ m * q) * (((k + 1 : ℕ) : ℝ) ^ (ℓ * m) / q ^ (k + 1)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (((tendsto_pow_const_div_const_pow_of_one_lt (ℓ * m) hq).comp
        (tendsto_add_atTop_nat 1)).const_mul (A ^ m * q))
  filter_upwards [ht.eventually_lt_const hc] with k hk
  have hm : (shrinkPad K ℓ k : ℝ) ^ s ≤ (shrinkPad K ℓ k : ℝ) ^ m := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (one_le_pad K ℓ k) (Nat.le_ceil s)
  calc
    _ ≤ (shrinkPad K ℓ k : ℝ) ^ m / q ^ k := div_le_div_of_nonneg_right hm (pow_nonneg hq₀.le k)
    _ = (A ^ m * q) * (((k + 1 : ℕ) : ℝ) ^ (ℓ * m) / q ^ (k + 1)) := by
      simp only [shrinkPad, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, pow_succ, A]
      field_simp [hq₀.ne']
    _ < c := hk

private theorem degree_product (B : ℝ) (u v h j : ℕ) :
    (B ^ u) ^ h * (B ^ v) ^ j = B ^ (h * u + j * v) := by
  rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm u h, Nat.mul_comm v j]

/-- Rescale an underfilled coordinate. Its input need not equal its parent cap. -/
private theorem shrink_coordinate {n : ℕ} {A P E d x R : ℝ} (hn : 0 < n)
    (hA : 0 < A) (hP : 1 ≤ P) (hE : 0 ≤ E) (hEP : E ≤ P) (hR : 0 ≤ R)
    (hx : x ≤ R ^ n) (hd : A ^ n ≤ d) : E * x / d ≤ (P / A * R) ^ n := by
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hAn := pow_pos hA n
  calc
    _ ≤ P ^ n * R ^ n / d := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hx hE).trans (mul_le_mul_of_nonneg_right
        (hEP.trans (le_self_pow₀ hP hn.ne')) (pow_nonneg hR n))) (hAn.le.trans hd)
    _ ≤ P ^ n * R ^ n / A ^ n :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hP₀ _) (pow_nonneg hR _)) hAn hd
    _ = _ := by rw [mul_pow, div_pow]; ring

private theorem critical_cancellation {A P : ℝ} (hA : 0 < A) (hP : 0 < P) (m : ℕ) (ε : ℝ) :
    (P * A ^ m) * (P / A) ^ ((m : ℝ) + ε) = P ^ (((m : ℝ) + ε) + 1) / A ^ ε := by
  rw [Real.div_rpow hP.le hA.le, Real.rpow_add hA, Real.rpow_natCast, Real.rpow_add_one hP.ne']
  field_simp [hA.ne', (Real.rpow_pos_of_pos hA ε).ne']

universe w

/-- Uniform two-pass contraction. `B` is the real cast of the **integer** base `2^k`;
`D₁,D₂` are exact natural powers, as are all coordinate caps. Only the weight uses
`Real.rpow`. The same `K * (1 + log B)^ℓ` envelope is allowed in *all three* estimates.

The threshold precedes the choice of `R`, the parent populations `x,y`, and the entire
indexed family of leaves. For bounds already stated with `R^a,R^b` in the numerators,
take `x = R^a` and `y = R^b`. Neither `u` nor `v` has to be positive. The hypotheses
`a,b > 0` already imply `2 ≤ a+b`; positivity of `h,j,cX,cY` is not needed here.
There are deliberately no assumptions on omitted edges or on proper-total subproblems. -/
theorem eventually_twoPass_shrink {a b h j cX cY u v L : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hXden : a * L ≤ h * u + cY * v) (hYden : b * L ≤ cX * u + j * v)
    (hfan : h * u + j * v ≤ (a + b - 1) * L)
    (K : ℝ) (ℓ : ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      let B : ℝ := (2 ^ k : ℕ)
      let D₁ := B ^ u
      let D₂ := B ^ v
      let E := K * (1 + Real.log B) ^ ℓ
      let r := cRat K ℓ L k
      let s := ((a + b - 1 : ℕ) : ℝ) + ε
      0 < r ∧ r < 1 / 2 ∧
      ∀ {R x y : ℝ}, 1 ≤ R → x ≤ R ^ a → y ≤ R ^ b →
        ∀ {ι : Type w} (leaves : Finset ι) (X Y : ι → ℝ),
          (leaves.card : ℝ) ≤ E * (D₁ ^ h * D₂ ^ j) →
          (∀ i ∈ leaves, X i ≤ E * x / (D₁ ^ h * D₂ ^ cY)) →
          (∀ i ∈ leaves, Y i ≤ E * y / (D₁ ^ cX * D₂ ^ j)) →
          (∀ i ∈ leaves, X i ≤ (r * R) ^ a ∧ Y i ≤ (r * R) ^ b) ∧
            (leaves.card : ℝ) * (r * R) ^ s ≤ c * R ^ s := by
  let m := a + b - 1
  let s := (m : ℝ) + ε
  let q := (2 : ℝ) ^ L
  have hq : 1 < q := one_lt_pow₀ (by norm_num) hL.ne'
  filter_upwards [eventually_pad_div_lt K 1 ℓ hq (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_pad_div_lt K (s + 1) ℓ (Real.one_lt_rpow hq hε) hc] with k hk hs
  let B := (2 : ℝ) ^ k
  let A := B ^ L
  let P : ℝ := shrinkPad K ℓ k
  let E := K * (1 + Real.log B) ^ ℓ
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hA : 0 < A := pow_pos (zero_lt_one.trans_le hB) _
  have hP : 1 ≤ P := one_le_pad K ℓ k
  have hP₀ := zero_lt_one.trans_le hP
  have hr := div_pos hP₀ hA
  have hqk : q ^ k = A := pow_right_comm 2 L k
  have hqε : (q ^ ε) ^ k = A ^ ε := by rw [Real.rpow_pow_comm (by positivity : 0 ≤ q), hqk]
  have hhalf : P / A < 1 / 2 := by simpa only [Real.rpow_one, hqk] using hk
  have hmass : (P * A ^ m) * (P / A) ^ s ≤ c := by
    rw [critical_cancellation hA hP₀ m ε]
    simpa only [hqε] using hs.le
  have hEP : E ≤ P := polylog_le_pad K ℓ k
  have hden (n i j' : ℕ) (hd : n * L ≤ i * u + j' * v) :
      A ^ n ≤ (B ^ u) ^ i * (B ^ v) ^ j' := by
    rw [degree_product]
    simpa only [A, ← pow_mul, Nat.mul_comm L n] using
      (pow_le_pow_right₀ hB hd)
  have hfan' : (B ^ u) ^ h * (B ^ v) ^ j ≤ A ^ m := by
    rw [degree_product]
    simpa only [A, ← pow_mul, Nat.mul_comm L m] using
      (pow_le_pow_right₀ hB hfan)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨hr, hhalf, ?_⟩
  intro R x y hR hx hy ι leaves X Y hN hX hY
  have hR₀ := zero_le_one.trans hR
  have hD : 0 < (B ^ u) ^ h * (B ^ v) ^ j := by dsimp [B]; positivity
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg leaves.card).trans hN) hD
  have hN' : (leaves.card : ℝ) ≤ P * A ^ m := hN.trans (mul_le_mul hEP hfan' hD.le hP₀.le)
  constructor
  · intro i hi
    exact ⟨(hX i hi).trans (shrink_coordinate ha hA hP hE hEP hR₀ hx (hden _ _ _ hXden)),
      (hY i hi).trans (shrink_coordinate hb hA hP hE hEP hR₀ hy (hden _ _ _ hYden))⟩
  · change (leaves.card : ℝ) * (P / A * R) ^ s ≤ c * R ^ s
    rw [Real.mul_rpow hr.le hR₀, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hN' (Real.rpow_nonneg hr.le _)).trans hmass)
      (Real.rpow_nonneg hR₀ _)

end

end Polar24
