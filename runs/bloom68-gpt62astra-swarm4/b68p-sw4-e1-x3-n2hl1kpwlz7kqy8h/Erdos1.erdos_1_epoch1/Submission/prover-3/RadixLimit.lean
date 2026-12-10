import Submission.LargeRadix

namespace Erdos1.RadixLimit
open Filter Matrix Finset
open scoped Topology

variable {s : ℕ}

def magnitude (D : Matrix (Fin (s+1)) (Fin s) ℤ) (i : Fin (s+1)) : ℕ :=
  ((D.submatrix i.succAbove id).det).natAbs

theorem det_limit (X Q : Matrix (Fin s) (Fin s) ℤ) (K : ℤ) :
    Tendsto (fun n : ℕ =>
      (((((2:ℤ)^n + K) • X + Q).det.natAbs : ℕ) : ℝ) / ((2:ℝ)^(n+1))^s)
      atTop (𝓝 ((X.det.natAbs : ℝ) / 2^s)) := by
  let xR : Matrix (Fin s) (Fin s) ℝ := X.map Int.cast
  let qR : Matrix (Fin s) (Fin s) ℝ := Q.map Int.cast
  let D (u : ℝ) := ((1 + (K:ℝ)*u)/2) • xR + (u/2) • qR
  have hcont : Continuous (fun u : ℝ => |(D u).det|) := by
    dsimp [D]
    fun_prop
  have h0 : Tendsto (fun n : ℕ => ((2:ℝ)⁻¹)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc := hcont.continuousAt.tendsto.comp h0
  have heq (n : ℕ) : D ((2:ℝ)⁻¹ ^ n) =
      (((2:ℝ)^(n+1))⁻¹) • ((((2:ℤ)^n + K) • X + Q).map Int.cast : Matrix (Fin s) (Fin s) ℝ) := by
    ext i j
    change ((1 + (K:ℝ)*((2:ℝ)⁻¹)^n)/2) * (X i j:ℝ) + (((2:ℝ)⁻¹)^n/2) * (Q i j:ℝ) =
      ((2:ℝ)^(n+1))⁻¹ * (↑(((2:ℤ)^n+K) * X i j + Q i j) : ℝ)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_succ, inv_pow]
    field_simp
  have hratio (n : ℕ) : |(D ((2:ℝ)⁻¹ ^ n)).det| =
      (((((2:ℤ)^n + K) • X + Q).det.natAbs : ℕ) : ℝ) / ((2:ℝ)^(n+1))^s := by
    rw [heq, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det,
      Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ (((2:ℝ)^(n+1))⁻¹)^s), inv_pow, div_eq_mul_inv, mul_comm]
  have hval : |(D 0).det| = (X.det.natAbs : ℝ) / 2 ^ s := by
    simp only [D, mul_zero, add_zero, zero_div, zero_smul, Matrix.det_smul,
      Fintype.card_fin, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / 2)^s),
      xR, ← Int.cast_det, Nat.cast_natAbs, Int.cast_abs]
    rw [div_pow, one_pow]; ring
  simpa only [Function.comp_def, hratio, hval] using hc

theorem magnitude_limit (X Q : Matrix (Fin (s+1)) (Fin s) ℤ) (K : ℤ) (i : Fin (s+1)) :
    Tendsto (fun n : ℕ =>
      (magnitude (((2:ℤ)^n + K) • X + Q) i : ℝ) / ((2:ℝ)^(n+1))^s)
      atTop (𝓝 ((magnitude X i : ℝ) / 2^s)) :=
  det_limit (X.submatrix i.succAbove id) (Q.submatrix i.succAbove id) K

theorem eventual_upper (X Q : Matrix (Fin (s+1)) (Fin s) ℤ) (K : ℤ) (R : ℕ)
    (h : ∀ i, R * magnitude X i < 2^s) : ∀ᶠ n : ℕ in atTop, ∀ i,
      R * magnitude (((2:ℤ)^n + K) • X + Q) i ≤ (2 ^ (n+1))^s := by
  apply eventually_all.mpr
  intro i
  have hl := (magnitude_limit X Q K i).const_mul (R:ℝ)
  have hh : (R : ℝ) * ((magnitude X i : ℝ) / 2^s) < 1 := by
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    exact_mod_cast h i
  filter_upwards [hl.eventually_lt_const hh] with n hn
  rw [← mul_div_assoc, div_lt_one (by positivity)] at hn
  exact_mod_cast hn.le

private theorem boxFree_pos {d L : ℕ} {b : Fin d → ℕ} (h : LargeRadix.BoxFree L b)
    (hL : 1 < L) (i : Fin d) : 1 ≤ b i := by
  by_contra! hbad
  have hi : b i = 0 := by omega
  let v : Fin d → ℤ := fun j => if j = i then 1 else 0
  have hv (j : Fin d) : |v j| < (L : ℤ) := by
    by_cases hj : j = i <;> simp [v, hj] <;> omega
  have hzero : (∑ j, v j * (b j : ℤ)) = 0 := by simp [v, ite_mul, hi]
  have hz := h v hv hzero i
  simp [v] at hz

theorem disproof_of_minor_data
    (h : ∀ R : ℕ, ∃ (s : ℕ) (X Q : Matrix (Fin (s+1)) (Fin s) ℤ) (K : ℤ),
      (∀ i, R * magnitude X i < 2^s) ∧
      ∀ᶠ n : ℕ in atTop,
        LargeRadix.BoxFree (2 ^ (n+1)) (magnitude (((2:ℤ)^n + K) • X + Q))) :
    ¬ LargeRadix.Conjecture := by
  apply LargeRadix.disproof_of_unbounded_radix
  intro R
  obtain ⟨s,X,Q,K,hsmall,hfree⟩ := h R
  obtain ⟨n,hb,hf⟩ := ((eventual_upper X Q K R hsmall).and hfree).exists
  let b := magnitude (((2:ℤ)^n + K) • X + Q)
  obtain ⟨i,_,hi⟩ := univ.exists_max_image b univ_nonempty
  refine ⟨s+1,n+1,b i,b,by omega,by omega,?_,hf,?_⟩
  · intro j
    refine ⟨boxFree_pos hf ?_ j, hi j (mem_univ _)⟩
    exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.succ_ne_zero _)
  · simpa only [Nat.add_sub_cancel] using hb i

end Erdos1.RadixLimit
