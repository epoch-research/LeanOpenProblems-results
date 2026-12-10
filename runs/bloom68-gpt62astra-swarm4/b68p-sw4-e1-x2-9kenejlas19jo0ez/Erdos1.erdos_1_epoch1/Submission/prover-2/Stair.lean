import Mathlib

/-! # Integral staircase lift and its primitive normal

`stairQ H s` has the scaled matrix `sH` in the first `d` rows, zero in the
last row, and a unit perturbation in positions `(j+1,j)`. The construction
of the normal uses the leading principal submatrices of `H`.
-/

namespace E1D

open Filter Topology

/-- The scaled staircase matrix, with integral scale. -/
def stairQ {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (s : ℤ) :
    Matrix (Fin (d+1)) (Fin d) ℤ := fun i j ↦
  (if hi : i.val < d then s * H ⟨i.val, hi⟩ j else 0) +
    (if i.val = j.val + 1 then 1 else 0)

@[simp] theorem stairQ_castSucc {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (s : ℤ)
    (i j : Fin d) : stairQ H s i.castSucc j =
      s * H i j + (if i.val = j.val + 1 then 1 else 0) := by
  simp [stairQ, i.isLt]

@[simp] theorem stairQ_last {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (s : ℤ)
    (j : Fin d) : stairQ H s (Fin.last d) j = (if j.val + 1 = d then 1 else 0) := by
  simp [stairQ, eq_comm]

private def corner {n : ℕ} (H : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) :
    Matrix (Fin n) (Fin n) ℤ := H.submatrix Fin.castSucc Fin.castSucc

/-- The normal starts at `1`. Appending the last column of `H` keeps all old
coordinates and appends `-s` times their dot product with that column. -/
def stairC : {d : ℕ} → Matrix (Fin d) (Fin d) ℤ → ℤ → Fin (d+1) → ℤ
  | 0, _, _ => fun _ ↦ 1
  | n+1, H, s =>
    let c := stairC (d := n) (corner H) s
    Fin.lastCases (motive := fun _ ↦ ℤ) (-s * ∑ i, H i (Fin.last n) * c i) c

private theorem stairC_old {n : ℕ} (H : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (s : ℤ) (i : Fin (n+1)) : stairC H s i.castSucc = stairC (corner H) s i := by
  simp [stairC]

private theorem stairC_new {n : ℕ} (H : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (s : ℤ) : stairC H s (Fin.last (n+1)) =
      -s * ∑ i, H i (Fin.last n) * stairC (corner H) s i := by
  simp [stairC]

@[simp] theorem stairC_zero {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (s : ℤ) :
    stairC H s 0 = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    change stairC H s (0 : Fin (n+1)).castSucc = 1
    rw [stairC_old, ih]

private theorem stairQ_old {n : ℕ} (H : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hH : ∀ i j, j < i → H i j = 0) (s : ℤ) (i : Fin (n+1)) (j : Fin n) :
    stairQ H s i.castSucc j.castSucc = stairQ (corner H) s i j := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp [hH _ _ (Fin.castSucc_lt_last j), eq_comm]
  · rw [stairQ_castSucc, stairQ_castSucc]
    rfl

/-- Integral orthogonality of each column of the staircase to the normal. -/
theorem stair_column {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hH : ∀ i j, j < i → H i j = 0) (s : ℤ) (j : Fin d) :
    ∑ i, stairQ H s i j * stairC H s i = 0 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Fin.sum_univ_castSucc]
      simp only [stairQ_castSucc, stairQ_last, stairC_old, stairC_new, Fin.val_last,
        ite_true, one_mul]
      simp_rw [if_neg (Fin.isLt _).ne, add_zero, mul_assoc]
      rw [← Finset.mul_sum]
      ring
    · rw [Fin.sum_univ_castSucc]
      have hne : k.val + 1 ≠ n+1 := by have := k.isLt; omega
      simp only [stairQ_old H hH, stairC_old, stairQ_last, Fin.val_castSucc, if_neg hne,
        zero_mul, add_zero]
      exact ih (corner H) (fun i j hij ↦ hH _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)) k

/-- Deleting row zero gives an upper triangular matrix with unit diagonal. -/
theorem stair_tail_det {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hH : ∀ i j, j < i → H i j = 0) (s : ℤ) :
    ((stairQ H s).submatrix Fin.succ id).det = 1 := by
  let B := (stairQ H s).submatrix Fin.succ id
  have hb (i j : Fin d) (hij : j ≤ i) : B i j = if i = j then 1 else 0 := by
    have hz (h : i.val + 1 < d) : H ⟨i.val+1,h⟩ j = 0 :=
      hH _ _ (show j.val < i.val + 1 from Nat.lt_succ_of_le hij)
    simp [B, stairQ, Fin.ext_iff, hz]
  have htri : B.IsUpperTriangular := fun i j h ↦ by
    change j < i at h
    rw [hb i j (le_of_lt h), if_neg (ne_of_gt h)]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hb]

/-- Every integral column combination is orthogonal to the normal. -/
theorem stair_mulVec_orth {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hH : ∀ i j, j < i → H i j = 0) (s : ℤ) (z : Fin d → ℤ) :
    ∑ i, (stairQ H s).mulVec z i * stairC H s i = 0 := by
  change dotProduct ((stairQ H s).mulVec z) (stairC H s) = 0
  have hv : Matrix.vecMul (stairC H s) (stairQ H s) = 0 := by
    funext j
    simpa only [Matrix.vecMul, dotProduct, mul_comm, Pi.zero_apply] using stair_column H hH s j
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, hv, zero_dotProduct]

/-- Exact integral kernel saturation: there is no finite-index defect. -/
theorem stair_sat {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hH : ∀ i j, j < i → H i j = 0) (s : ℤ) (y : Fin (d+1) → ℤ) :
    (∑ i, y i * stairC H s i = 0) ↔ ∃ z : Fin d → ℤ, (stairQ H s).mulVec z = y := by
  constructor
  · intro hy
    let B := (stairQ H s).submatrix Fin.succ id
    have hu : IsUnit B.det := by rw [stair_tail_det H hH s]; exact isUnit_one
    obtain ⟨z, hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (B.isUnit_iff_isUnit_det.mpr hu)
      (fun i ↦ y i.succ)
    have htail (i : Fin d) : (stairQ H s).mulVec z i.succ = y i.succ := congrFun hz i
    have ho := stair_mulVec_orth H hH s z
    rw [Fin.sum_univ_succ] at ho hy
    simp only [stairC_zero, mul_one, htail] at ho hy
    refine ⟨z, funext (Fin.cases ?_ htail)⟩
    linarith only [ho, hy]
  · rintro ⟨z, rfl⟩
    exact stair_mulVec_orth H hH s z

-- The normalized limit vector is supported on the last coordinate.
private def stairLead {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (i : Fin (d+1)) : ℝ :=
  if i = Fin.last d then (-1 : ℝ)^d * ∏ j, (H j j : ℝ) else 0

private theorem stairC_limit {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (i : Fin (d+1)) :
    Tendsto (fun s : ℕ ↦ (stairC H s i : ℝ) / (s : ℝ)^d) atTop (𝓝 (stairLead H i)) := by
  induction d with
  | zero =>
    have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    simp [stairC, stairLead, hi]
  | succ n ih =>
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have hlim : -(∑ j, (H j (Fin.last n) : ℝ) * stairLead (corner H) j) =
          stairLead H (Fin.last (n+1)) := by
        rw [Fin.sum_univ_castSucc]
        simp [stairLead, Fin.prod_univ_castSucc (fun j ↦ (H j j : ℝ)), corner, pow_succ]
        ring
      have hsum := (tendsto_finsetSum Finset.univ (fun j _ ↦
        (ih (corner H) j).const_mul (H j (Fin.last n) : ℝ))).neg
      rw [hlim] at hsum
      apply hsum.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with s hs
      have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [stairC_new, pow_succ]
      push_cast
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      field_simp
    · have h := (ih (corner H) k).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [stairC_old, stairLead, Fin.castSucc_ne_last, if_false, mul_zero, zero_mul,
        pow_succ, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc] using h

/-- After scaling by `s^d` all the coordinates except the last one vanish in the limit. -/
theorem stairC_tendsto_castSucc {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) (i : Fin d) :
    Tendsto (fun s : ℕ ↦ (stairC H s i.castSucc : ℝ) / (s : ℝ)^d) atTop (𝓝 0) := by
  simpa [stairLead] using stairC_limit H i.castSucc

/-- The vanishing limit can also be indexed by an arbitrary nonlast coordinate. -/
theorem stairC_tendsto_of_ne_last {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (i : Fin (d+1)) (hi : i ≠ Fin.last d) :
    Tendsto (fun s : ℕ ↦ (stairC H s i : ℝ) / (s : ℝ)^d) atTop (𝓝 0) := by
  simpa [stairLead, hi] using stairC_limit H i

/-- The leading term of the last coordinate is the signed product of the diagonal. -/
theorem stairC_tendsto_last {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ) :
    Tendsto (fun s : ℕ ↦ (stairC H s (Fin.last d) : ℝ) / (s : ℝ)^d)
      atTop (𝓝 ((-1 : ℝ)^d * ∏ i, (H i i : ℝ))) := by
  simpa [stairLead] using stairC_limit H (Fin.last d)

/-- Uniform upper bounds for the *same* explicit normal when the diagonal is positive. -/
theorem stair_eventually_bounds {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hpos : ∀ i, 0 < H i i) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop,
      |(stairC H s (Fin.last d) : ℝ)| ≤ (1+ε) * (s : ℝ)^d * ∏ i, (H i i : ℝ) ∧
      ∀ i : Fin d, |(stairC H s i.castSucc : ℝ)| ≤ ε * (s : ℝ)^d * ∏ j, (H j j : ℝ) := by
  let D : ℝ := ∏ i, (H i i : ℝ)
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ by exact_mod_cast hpos i
  have hlead : |(-1 : ℝ)^d * D| = D := by simp [abs_mul, abs_pow, abs_of_pos hD]
  have hl := (stairC_tendsto_last H).abs
  rw [hlead] at hl
  have hl' := hl.eventually_lt_const (show D < (1+ε)*D by linarith [mul_pos hε hD])
  have ht : ∀ᶠ s : ℕ in atTop, ∀ i : Fin d,
      |(stairC H s i.castSucc : ℝ) / (s : ℝ)^d| < ε * D := by
    refine eventually_all.mpr fun i ↦ (stairC_tendsto_castSucc H i).abs.eventually_lt_const ?_
    simpa using mul_pos hε hD
  filter_upwards [eventually_gt_atTop (0 : ℕ), hl', ht] with s hs hlast htop
  have hp : 0 < (s : ℝ)^d := pow_pos (Nat.cast_pos.mpr hs) _
  have scale (x A : ℝ) (h : |x / (s : ℝ)^d| < A * D) : |x| ≤ A * (s : ℝ)^d * D := by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp] at h
    simpa only [mul_right_comm A] using h.le
  exact ⟨scale _ _ hlast, fun i ↦ scale _ _ (htop i)⟩

/-- A black box for the staircase lift: one threshold works for every coordinate;
all lattice statements use the unscaled integral normal. -/
theorem stair_exists_large {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hH : ∀ i j, j < i → H i j = 0) (hpos : ∀ i, 0 < H i i) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ℕ, ∀ s ≥ S, ∃ c : Fin (d+1) → ℤ, c 0 = 1 ∧
      (∀ y : Fin (d+1) → ℤ, (∑ i, y i * c i = 0) ↔ ∃ z : Fin d → ℤ, (stairQ H s).mulVec z = y) ∧
      |(c (Fin.last d) : ℝ)| ≤ (1+ε) * (s : ℝ)^d * ∏ i, (H i i : ℝ) ∧
      ∀ i : Fin d, |(c i.castSucc : ℝ)| ≤ ε * (s : ℝ)^d * ∏ j, (H j j : ℝ) := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp (stair_eventually_bounds H hpos ε hε)
  exact ⟨S, fun s hs ↦ ⟨stairC H s, stairC_zero H s, stair_sat H hH s, hS s hs⟩⟩

end E1D
