import Submission.E773.WigCore

/-! Alias-free, finite gap Parseval. The root support is the signed punctured
interval, with no value supplied at zero and with zero extension at its ends. -/

noncomputable section
namespace E773.Wig
open Finset

/-- The unnormalized trigonometric polynomial of an integer window. -/
def spec (S : Finset ℤ) (f : Wave) (t : ℝ) : ℂ := ∑ x ∈ S, f x * e (t*(x:ℝ))

private lemma spec_sq (S : Finset ℤ) (f : Wave) (t : ℝ) :
    ((‖spec S f t‖^2 : ℝ) : ℂ) =
    ∑ y ∈ S, ∑ x ∈ S, (f x * star (f y)) * e (t*((x-y:ℤ):ℝ)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [spec, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [Int.cast_sub, mul_sub, sub_eq_add_neg, phase_add]
  simp only [map_mul, ← Complex.star_def, ← phase_neg]
  ring

/-- Parseval on an alias-free finite grid for a trigonometric polynomial with
signed integer frequencies in `S`. -/
theorem grid_parseval {S : Finset ℤ} (f : Wave) {D : ℕ} (hD : D ≠ 0)
    (hS : ∀ x ∈ S, ∀ y ∈ S, |x - y| < (D:ℤ)) :
    (∑ j ∈ range D, ‖spec S f ((j:ℝ)/D)‖^2) / (D:ℝ) = ∑ z ∈ S, ‖f z‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [spec_sq]
  let F (j : ℕ) (y x : ℤ) := (f x * star (f y)) * e (((j:ℝ)/D)*((x-y:ℤ):ℝ))
  change (∑ j ∈ range D, ∑ y ∈ S, ∑ x ∈ S, F j y x) / (D:ℂ) = _
  have hres (y : ℤ) (hy : y ∈ S) :
      (∑ x ∈ S, (∑ j ∈ range D, F j y x) / (D:ℂ)) = ((‖f y‖ ^ 2 : ℝ) : ℂ) := by
    have hx (x : ℤ) (hx : x ∈ S) :
        (∑ j ∈ range D, F j y x) / (D:ℂ) = if x = y then (f y)*star (f y) else 0 := by
      dsimp only [F]
      rw [← Finset.mul_sum, mul_div_assoc, grid_orth hD _ (hS x hx y hy)]
      by_cases he : x = y <;> simp [he, sub_eq_zero]
    simp only [sum_congr rfl hx]
    simp [hy, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm, Finset.sum_div, hres y hy]

private theorem root_diff_mem_gap {Y : ℕ} {x z : ℤ} (hx : x ∈ rootBox Y) (hz : z ∈ rootBox Y) :
    x-z ∈ intBox (2*rootN Y) := by
  have hx' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)
  have hz' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hz)
  simp only [intBox, mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
  omega

private lemma transfer_window {S H : Finset ℤ} (z : ℤ) (f : Wave)
    (hH : ∀ x ∈ S, x-z ∈ H) (hf : ∀ x ∉ S, f x = 0) :
    ∑ h ∈ H, f (z+h) = ∑ x ∈ S, f x := by
  classical
  calc
    _ = ∑ h ∈ S.image (·-z), f (z+h) := by
      symm
      apply sum_subset
      · intro h hh
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hh
        exact hH _ hx
      · intro h _ hh
        apply hf
        exact fun hc => hh <| mem_image.mpr ⟨z+h, hc, by omega⟩
    _ = ∑ x ∈ S, f (z+(x-z)) := sum_image (by intro a _ b _ he; dsimp at he; omega)
    _ = _ := by simp [add_comm z]

/-- Separating Fourier variables for a fixed-frequency gap column. The first
factor is the ordinary Fourier polynomial; the second has the root `mean`
normalization, including complex conjugation. -/
theorem spec_W {Y : ℕ} {v : Wave} (hv : Supported Y v) (b t : ℝ) :
    spec (intBox (2*rootN Y)) (fun h => W Y v h b) t =
    spec (rootBox Y) v t * star (corr Y v 0 (t-b)) := by
  classical
  let X := rootBox Y
  let H := intBox (2*rootN Y)
  let A (z : ℤ) := v z * e (t*(z:ℝ))
  let B (z : ℤ) := star (v z) * e ((b-t)*(z:ℝ))
  have hbase : star (corr Y v 0 (t-b)) = (∑ z ∈ X, B z)/(rootN Y:ℂ) := by
    simp only [corr, mean, chirp, zero_mul, zero_add, Complex.star_def, map_div₀, map_sum,
      map_mul, map_natCast, X, B]
    refine congrArg (· / (rootN Y:ℂ)) (sum_congr rfl fun z _ => ?_)
    rw [← Complex.star_def, ← phase_neg, show -((t-b)*(z:ℝ)) = (b-t)*(z:ℝ) by ring]
  have hrow (k : ℤ) : W Y v k b * e (t*(k:ℝ)) =
      (∑ z ∈ X, A (z+k)*B z)/(rootN Y:ℂ) := by
    unfold W mean
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro z _
    have heq : e (b*(z:ℝ))*e (t*(k:ℝ)) = e (t*((z+k:ℤ):ℝ))*e ((b-t)*(z:ℝ)) := by
      rw [← phase_add, ← phase_add, Int.cast_add]
      congr 1; ring
    dsimp only [A,B]
    linear_combination (norm := ring) (v (z+k)*star (v z))*heq
  rw [spec, hbase]
  simp_rw [hrow]
  rw [← Finset.sum_div, ← mul_div_assoc, sum_comm]
  congr 1
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← Finset.sum_mul]
  have hA : ∀ x ∉ X, A x = 0 := by intro x hx; simp [A,hv x hx]
  exact congrArg (· * B z) (transfer_window z A (fun _ hx => root_diff_mem_gap hx hz) hA)
/- The two no-alias bounds below concern different Fourier variables. A grid
of `4N+1` works for both the gap interval and the signed root interval. -/

private lemma abs_sub_lt_4N {Y : ℕ} {k h : ℤ}
    (hk : k ∈ intBox (2*rootN Y)) (hh : h ∈ intBox (2*rootN Y)) :
    |k-h| < ((4*rootN Y+1:ℕ):ℤ) := by
  simp only [intBox, Finset.mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at hk hh
  rw [abs_lt]; push_cast; omega

private lemma abs_root_sub_lt_4N {Y : ℕ} {x y : ℤ} (hx : x ∈ rootBox Y) (hy : y ∈ rootBox Y) :
    |x-y| < ((4*rootN Y+1:ℕ):ℤ) := by
  have h := root_diff_mem_gap hx hy
  simp only [intBox, Finset.mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [abs_lt]; push_cast; omega

/-- Gap Parseval, in finite quadrature and with exactly one copy of the
`rootN` mean normalization in the product on the right. -/
theorem gap_identity {Y : ℕ} {v : Wave} (hv : Supported Y v) (b : ℝ) :
    let D := 4*rootN Y+1
    ∑ h ∈ intBox (2*rootN Y), ‖W Y v h b‖^2 =
    (∑ j ∈ range D, ‖spec (rootBox Y) v ((j:ℝ)/D)‖^2 * ‖corr Y v 0 ((j:ℝ)/D-b)‖^2) / (D:ℝ) := by
  intro D
  have hp := grid_parseval (fun h => W Y v h b) (D:=D) (Nat.succ_ne_zero _)
    (fun x hx y hy => abs_sub_lt_4N hx hy)
  rw [← hp]
  simp only [spec_W hv, norm_mul, norm_star, mul_pow]

/-- If the ordinary linear Fourier transform has all root-normalized
coefficients at most `η`, then an entire fixed-frequency Wigner gap column
has squared mass at most `rootN * massSq * η²`. This uses no pointwise bound
on the wave. -/
theorem gap_parseval_le {Y : ℕ} {v : Wave} (hv : Supported Y v) (H : Finset ℤ)
    (hH : H ⊆ intBox (2*rootN Y)) (b η : ℝ) (hl : ∀ t : ℝ, ‖corr Y v 0 t‖ ≤ η) :
    ∑ h ∈ H, ‖W Y v h b‖^2 ≤ (rootN Y:ℝ) * massSq Y v * η^2 := by
  let D := 4*rootN Y + 1
  let B := rootBox Y
  have pp := grid_parseval v (D:=D) (Nat.succ_ne_zero _) (fun _ hx _ hy => abs_root_sub_lt_4N hx hy)
  have hmass : ∑ z ∈ B, ‖v z‖ ^ 2 = (rootN Y:ℝ) * massSq Y v := by
    by_cases h : rootN Y = 0
    · have hB : B = ∅ := by simp [B,rootBox,intBox,h]
      simp [hB,h]
    · unfold massSq
      field_simp [h]
      rfl
  calc
    _ ≤ ∑ h ∈ intBox (2*rootN Y), ‖W Y v h b‖^2 :=
      sum_le_sum_of_subset_of_nonneg hH (fun _ _ _ => sq_nonneg _)
    _ = (∑ j ∈ range D, ‖spec B v ((j:ℝ)/D)‖^2 * ‖corr Y v 0 ((j:ℝ)/D-b)‖^2) / (D:ℝ) :=
      gap_identity hv b
    _ ≤ (∑ j ∈ range D, ‖spec B v ((j:ℝ)/D)‖^2 * η^2) / (D:ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hl ((j:ℝ)/D-b)) 2) (sq_nonneg _)
    _ = (∑ j ∈ range D, ‖spec B v ((j:ℝ)/D)‖^2)/(D:ℝ)*η^2 := by rw [← Finset.sum_mul]; ring
    _ = _ := by rw [pp, hmass]

end E773.Wig
