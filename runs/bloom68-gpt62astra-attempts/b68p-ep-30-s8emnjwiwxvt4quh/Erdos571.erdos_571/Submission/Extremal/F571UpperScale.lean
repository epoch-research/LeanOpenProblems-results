import Mathlib

/-! # Integer choice of extension count on the `2-a/b` scale -/
namespace Family571

/-- At each positive host order choose an integer `k` large enough to win the
ordered-root pigeonhole count, but with `2 n (k+b) = O(n^(2-a/b))`. -/
theorem upper_scale {n a b r t : ℕ} (hn : 1 ≤ n) (hb : 0 < b) (ht : 0 < t)
    (hr : 0 < r) (he : b+1 = r+a) : ∃ k : ℕ, n^(r-1)*t ≤ k^b ∧
    (2 * (n * (k+b)) : ℕ) ≤ (2 * (t+b+1) : ℝ) * (n : ℝ)^(2 - (a : ℝ)/b) := by
  let s : ℝ := ((r-1 : ℕ) : ℝ)/b
  let x := (n:ℝ)^s
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hbb : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hx : 1 ≤ x := Real.one_le_rpow hnn (by dsimp [s]; positivity)
  let k := ⌈(t:ℝ)*x⌉₊
  have hlo : (t:ℝ)*x ≤ k := Nat.le_ceil _
  have hhi : (k:ℝ) ≤ t*x+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (t:ℝ)*x)).le
  have hpow : x^b = (n:ℝ)^(r-1) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),div_mul_cancel₀ _ hbb,Real.rpow_natCast]
  have ht' : (t:ℝ) ≤ (t:ℝ)^b := le_self_pow₀ (by exact_mod_cast ht : (1:ℝ) ≤ t) hb.ne'
  have hexp : s+1 = 2 - (a:ℝ)/b := by
    have H : (r-1 : ℕ) + a = b := by omega
    have HH : ((r-1 : ℕ):ℝ) + a = b := by exact_mod_cast H
    dsimp [s]; field_simp; linarith
  refine ⟨k,?_,?_⟩
  · have hle : (n:ℝ)^(r-1)*(t:ℝ) ≤ (k:ℝ)^b := calc
      _ = x^b*t := by rw [hpow]
      _ ≤ x^b*t^b := by gcongr
      _ = (t*x)^b := by rw [mul_pow,mul_comm]
      _ ≤ _ := by gcongr
    exact_mod_cast hle
  · have hk : (k:ℝ)+b ≤ (t+b+1)*x := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) (sub_nonneg.mpr hx)]
    have hxp : (n:ℝ)^(2-(a:ℝ)/b) = x*n := by rw [← hexp, Real.rpow_add (by positivity : 0 < (n:ℝ)),Real.rpow_one]
    push_cast
    rw [hxp]
    calc
      _ ≤ 2 * ((n:ℝ)*((t+b+1)*x)) := by gcongr
      _ = _ := by ring

end Family571
