import Submission.Fibres

/-!
# The first two terms at infinity

Write `pole = h*i + d*k`. We compare `rise i x 1 * rise k y 1` on the curve
`rise h y 1 = rise d (x+i) 1`. Substituting `x = 1/t^h`, `y = v/t^d` and multiplying
by `t^pole` gives `out`. If two poles agree, we compare the first correction term of
`out^h`. A divided difference eliminates the diagonal when `d = h`. All the identities
are polynomial, so we need neither power series nor valuations.
-/

namespace Erdos478
noncomputable section
variable {K : Type*} [Field K] {t v : K} {d h i j k l : ℕ}

/-- Order of the pole in the parameter `t`. -/
def pole (d h i k : ℕ) : ℕ := h*i + d*k

/-- Scaled output. -/
def out (d h i k : ℕ) (t v : K) : K :=
  rise i 1 (t^h) * rise k v (t^d)

/-- `(out - v^k)/t^h`. -/
def outDiff (d h i k : ℕ) (t v : K) : K :=
  dr i 1 0 (t^h) * rise k v (t^d) + t^(d-h) * dr k v 0 (t^d)

/-- `(v^h - 1)/t^h` on the curve. -/
def rootDiff (d h i : ℕ) (t v : K) : K :=
  dr d 1 (i:K) (t^h) - t^(d-h) * dr h v 0 (t^d)

/-- `(out^h - 1)/t^h` on the curve. -/
def outputCoeff (d h i k : ℕ) (t v : K) : K :=
  rootDiff d h i t v * dq k (v^h) 1 0 +
  outDiff d h i k t v * dq h (out d h i k t v) (v^k) 0

/-- Vanishes on the curve away from the diagonal. -/
def correction (d h i : ℕ) (t v : K) : K :=
  if d = h then dq h v (1 + (i:K) * t^h) (t^h) else 0

/-- A normalized first order coefficient, quadratic in `k` on the special fibre. -/
def normCoeff (d h i k : ℕ) (t v : K) : K :=
  (pole d h i k : K) * ((pole d h i k : K) + h) - 2 * h * outputCoeff d h i k t v +
    (d:K)^2 * k * ((k:K)-h) * correction d h i t v

/-- Factor at a branch of the special fibre. -/
def branchFactor (d h : ℕ) (v : K) : K :=
  1 - (0:K)^(d-h) * v⁻¹ + (0:K)^(d-h) * dq h v 1 0

lemma rise_dr_zero (n : ℕ) (v a : K) : rise n v a = v^n + a * dr n v 0 a := by
  simpa using rise_dr n v 0 a

lemma out_eq (hd : h ≤ d) (i k : ℕ) (t v : K) :
    out d h i k t v = v^k + t^h * outDiff d h i k t v := by
  have he : t^h * t^(d-h) = t^d := by rw [← pow_add, Nat.add_sub_of_le hd]
  unfold out outDiff
  have h₁ := rise_dr_zero i (1:K) (t^h)
  rw [one_pow] at h₁
  linear_combination rise k v (t^d) * h₁ + rise_dr_zero k v (t^d) - dr k v 0 (t^d) * he

lemma v_pow_eq (hd : h ≤ d) (hf : fibre d h i t v) :
    v^h = 1 + t^h * rootDiff d h i t v := by
  have he : t^h * t^(d-h) = t^d := by rw [← pow_add, Nat.add_sub_of_le hd]
  unfold fibre at hf
  have h₁ := rise_dr d (1:K) (i:K) (t^h)
  rw [one_pow] at h₁
  unfold rootDiff
  linear_combination hf + h₁ - rise_dr_zero h v (t^d) + dr h v 0 (t^d) * he

lemma out_pow_eq (hd : h ≤ d) (hf : fibre d h i t v) (k : ℕ) :
    (out d h i k t v)^h = 1 + t^h * outputCoeff d h i k t v := by
  have h₁ := pow_sub h (out d h i k t v) (v^k)
  have h₂ := pow_sub k (v^h) (1:K)
  rw [one_pow, ← pow_mul, Nat.mul_comm h, pow_mul] at h₂
  unfold outputCoeff
  linear_combination h₁ + h₂ + dq h (out d h i k t v) (v^k) 0 * out_eq hd i k t v +
    dq k (v^h) 1 0 * v_pow_eq hd hf

lemma correction_zero (hf : fibre d h i t v) (hne : d = h → v ≠ 1 + (i:K)*t^h) :
    correction d h i t v = 0 := by
  unfold correction
  split
  · next h' =>
      subst d
      exact (mul_eq_zero.mp ((rise_sub h v (1+(i:K)*t^h) (t^h)).symm.trans
        (sub_eq_zero.mpr hf))).resolve_left (sub_ne_zero.mpr (hne rfl))
  · rfl

lemma normCoeff_eq {w : K} (hd : h ≤ d) (ht : t ≠ 0)
    (hf : fibre d h i t v) (hf' : fibre d h j t w)
    (hne : d = h → v ≠ 1 + (i:K)*t^h) (hne' : d = h → w ≠ 1 + (j:K)*t^h)
    (hs : pole d h i k = pole d h j l) (hu : out d h i k t v = out d h j l t w) :
    normCoeff d h i k t v = normCoeff d h j l t w := by
  have he := out_pow_eq hd hf k
  rw [hu, out_pow_eq hd hf' l] at he
  have hcc := mul_left_cancel₀ (pow_ne_zero h ht) (add_left_cancel he)
  simp only [normCoeff, correction_zero hf hne, correction_zero hf' hne', hs, hcc,
    mul_zero, add_zero]

lemma out_zero (hh : 0 < h) (hd : h ≤ d) (i k : ℕ) (v : K) : out d h i k 0 v = v^k := by
  simp [out, zero_pow hh.ne', zero_pow (hh.trans_le hd).ne']

lemma outDiff_lead (hh : 0 < h) (hd : h ≤ d) (i k : ℕ) (v : K) :
    2 * outDiff d h i k 0 v * v =
      ((i:K)*(i+1)*v + (0:K)^(d-h)*k*(k+1)) * v^k := by
  simp only [outDiff, zero_pow hh.ne', zero_pow (hh.trans_le hd).ne', rise_zero_step]
  linear_combination v^k * v * dr_one i (0:K) + (0:K)^(d-h) * dr_lead k v 0

lemma rootDiff_lead (hh : 0 < h) (hd : h ≤ d) (i : ℕ) (hv : v^h = 1) :
    2 * rootDiff d h i 0 v * v =
      (d:K)*(2*i+d+1)*v - (0:K)^(d-h)*h*(h+1) := by
  simp only [rootDiff, zero_pow hh.ne', zero_pow (hh.trans_le hd).ne']
  have he := dr_lead h v 0
  rw [hv] at he
  linear_combination v * dr_one d (i:K) - (0:K)^(d-h) * he

lemma outputCoeff_lead (hh : 0 < h) (hd : h ≤ d) (i k : ℕ) (hv : v^h = 1) :
    2 * outputCoeff d h i k 0 v * v =
      ((h:K)*i*(i+1)+(k:K)*d*(2*i+d+1))*v + (0:K)^(d-h)*h*k*((k:K)-h) := by
  rw [outputCoeff, hv, dq_one, out_zero hh hd]
  have he := dq_mul h (v^k)
  rw [← pow_mul, Nat.mul_comm k, pow_mul, hv, one_pow, mul_one] at he
  linear_combination (k:K) * rootDiff_lead hh hd i hv +
    dq h (v^k) (v^k) 0 * outDiff_lead hh hd i k v +
    ((i:K)*(i+1)*v + (0:K)^(d-h)*k*(k+1)) * he

lemma correction_lead (hh : 0 < h) (hd : h ≤ d) (i : ℕ) (v : K) :
    correction d h i 0 v = (0:K)^(d-h) * dq h v 1 0 := by
  rcases hd.eq_or_lt with rfl | hd'
  · simp [correction, zero_pow hh.ne']
  · simp [correction, hd'.ne', zero_pow (Nat.sub_pos_of_lt hd').ne']

lemma branch_ne_zero (hh : 0 < h) (hv : v^h = 1) : v ≠ 0 := by
  rintro rfl
  simp [zero_pow hh.ne'] at hv

lemma branchFactor_ne_zero (_hh : 0 < h) (hd : h ≤ d) (hc : (h:K) ≠ 0) (hv : v^h = 1) :
    branchFactor d h v ≠ 0 := by
  rcases hd.eq_or_lt with rfl | hd'
  · by_cases hv' : v = 1
    · simp [branchFactor, hv', hc]
    · have he := pow_sub h v (1:K)
      rw [hv, one_pow, sub_self] at he
      have hq := (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hv')
      simp [branchFactor, hq, sub_eq_zero, eq_comm (a := (1:K)), hv']
  · simp [branchFactor, zero_pow (Nat.sub_pos_of_lt hd').ne']

lemma normCoeff_lead (hh : 0 < h) (hd : h ≤ d) (i k : ℕ) (hv : v^h = 1) :
    normCoeff d h i k 0 v = (d:K)^2 * k * ((k:K)-h) * branchFactor d h v := by
  apply mul_right_cancel₀ (branch_ne_zero hh hv)
  rw [normCoeff, correction_lead hh hd]
  unfold pole branchFactor
  push_cast
  have he := outputCoeff_lead hh hd i k hv
  have hvi := inv_mul_cancel₀ (branch_ne_zero hh hv)
  rcases hd.eq_or_lt with rfl | hd'
  · simp only [Nat.sub_self, pow_zero] at he ⊢
    linear_combination -(h:K) * he + (h:K)^2 * k * ((k:K)-h) * hvi
  · simp only [zero_pow (Nat.sub_pos_of_lt hd').ne'] at he ⊢
    linear_combination -(h:K) * he

end
end Erdos478
