import Submission.Stair
import Submission.StairShort
import Submission.Digits

/-! # Choosing the staircase scale and bounding the scalar peak

Writing `t = 2^(r-1)`, we take the staircase scale to be exactly `t + K`.
Once `2*d*K ≤ t`, adding this fixed margin costs at most a factor of two in
the `d`th power. All estimates on the final scalar peak are in `ℕ`.
-/

namespace E1D

/-- A first-order power estimate with the denominator `t` cleared. -/
private theorem buffered_pow_aux (d K t : ℕ) (h : 2 * d * K ≤ t) :
    (t + K)^d * t ≤ (t + 2 * d * K) * t^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd := (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 2 (Nat.le_succ d))).trans h
    have hstep : (t + 2 * d * K) * (t + K) ≤ (t + 2 * (d + 1) * K) * t := by
      nlinarith only [Nat.mul_le_mul_right K hd]
    calc
      _ = ((t + K)^d * t) * (t + K) := by rw [pow_succ]; ac_rfl
      _ ≤ ((t + 2 * d * K) * t^d) * (t + K) := Nat.mul_le_mul_right _ (ih hd)
      _ = ((t + 2 * d * K) * (t + K)) * t^d := by ac_rfl
      _ ≤ ((t + 2 * (d + 1) * K) * t) * t^d := Nat.mul_le_mul_right _ hstep
      _ = _ := by rw [pow_succ]; ac_rfl

/-- One may choose `s = 2^(r-1)+K` exactly, above any prescribed threshold. -/
theorem exists_stair_scale_exact (d K S : ℕ) :
    ∃ r : ℕ, 0 < r ∧ S ≤ 2^(r-1) + K ∧
      (2^(r-1) + K)^d ≤ 2 * (2^(r-1))^d := by
  let n := max S (2 * d * K)
  let t := 2^n
  have ht : n ≤ t := Nat.lt_two_pow_self.le
  have hS : S ≤ t := (le_max_left ..).trans ht
  have hK : 2 * d * K ≤ t := (le_max_right ..).trans ht
  refine ⟨n + 1, Nat.succ_pos _, show S ≤ t + K by omega, ?_⟩
  change (t + K)^d ≤ 2 * t^d
  refine Nat.le_of_mul_le_mul_right (c := t) ?_ (by dsimp [t]; positivity)
  calc
    (t + K)^d * t ≤ (t + 2 * d * K) * t^d := buffered_pow_aux d K t hK
    _ ≤ (t + t) * t^d := Nat.mul_le_mul_right _ (Nat.add_le_add_left hK t)
    _ = 2 * t^d * t := by ring

/-- Natural-number scale selection, with the margin in the form needed by `stair_short`. -/
theorem exists_stair_scale (d K S : ℕ) :
    ∃ r s : ℕ, 0 < r ∧ S ≤ s ∧ 2^(r-1) + K ≤ s ∧ s^d ≤ 2 * (2^(r-1))^d := by
  obtain ⟨r, hr, hs, hp⟩ := exists_stair_scale_exact d K S
  exact ⟨r, 2^(r-1) + K, hr, hs, le_rfl, hp⟩

/-- Real-valued version of the same exact-margin estimate. -/
theorem exists_stair_scale_real (d K S : ℕ) :
    ∃ r : ℕ, 0 < r ∧ S ≤ 2^(r-1) + K ∧
      ((2^(r-1) + K : ℕ) : ℝ)^d ≤ 2 * ((2^(r-1) : ℕ) : ℝ)^d := by
  obtain ⟨r, hr, hs, hp⟩ := exists_stair_scale_exact d K S
  exact ⟨r, hr, hs, by exact_mod_cast hp⟩

/-- The dyadic peak `2^(r-1) * B`, for `B = 3*s^d*D`, has absolute constant six. -/
theorem stair_peak_le {d r s D : ℕ} (hr : 0 < r) (hp : s^d ≤ 2 * (2^(r-1))^d) :
    2^(r-1) * (3 * s^d * D) * 2^(d+1) ≤ 6 * D * 2^((d+1)*r) := by
  calc
    _ ≤ 2^(r-1) * (3 * (2 * (2^(r-1))^d) * D) * 2^(d+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)))
    _ = _ := by
      cases r with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_sub_one]
        rw [Nat.mul_comm (d + 1) (k + 1), Nat.succ_mul k (d + 1),
          pow_add (2 : ℕ) (k * (d + 1)), pow_mul, pow_succ (2^k)]
        ring

/-- Positivity of `s` follows, in particular, when `2^(r-1)+K ≤ s`. -/
theorem stair_peak_ne_zero {d r s D : ℕ} (hs : 0 < s) (hD : 0 < D) :
    2^(r-1) * (3 * s^d * D) ≠ 0 := by positivity

/-- The real bounds at `ε = 1` on the original normal give an integral box
bound on its shear. Positivity identifies the natural diagonal product with
the real product appearing in `stair_exists_large`. -/
theorem stairWeights_natAbs_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (hpos : ∀ i, 0 < H i i) (s : ℕ) (c : Fin (d+1) → ℤ)
    (hlast : |(c (Fin.last d) : ℝ)| ≤ (1+1) * (s : ℝ)^d * ∏ i, (H i i : ℝ))
    (htop : ∀ i : Fin d, |(c i.castSucc : ℝ)| ≤ 1 * (s : ℝ)^d * ∏ j, (H j j : ℝ))
    (i : Fin (d+1)) : (stairWeights c i).natAbs ≤ 3 * s^d * ∏ j, (H j j).natAbs := by
  have hdiag (j : Fin d) : |H j j| = H j j := abs_of_pos (hpos j)
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_prod, Nat.cast_natAbs,
    hdiag, Int.cast_abs]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [stairWeights_last]
    linarith only [hlast, abs_nonneg (c (Fin.last d) : ℝ)]
  · rw [stairWeights_castSucc, Int.cast_add]
    exact (abs_add_le ..).trans (by linarith only [hlast, htop j])

/-- A triangular matrix satisfying the no-short-vector condition yields a
scalar sum-distinct set. Its peak bound has no dimension-dependent constant. -/
theorem stair_matrix_to_DSS {d : ℕ} (H : Matrix (Fin d) (Fin d) ℤ)
    (htri : ∀ i j, j < i → H i j = 0) (hpos : ∀ i, 0 < H i i)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 → (∃ i, 2 ≤ |H.mulVec z i|) ∨ 2 ≤ |∑ i, H.mulVec z i|) :
    ∃ (r N : ℕ) (A : Finset ℕ), 0 < r ∧ N ≠ 0 ∧ A.card = (d+1) * r ∧
      A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) ↦ S.sum id).Injective ∧
      N * 2^(d+1) ≤ 6 * (∏ j, (H j j).natAbs) * 2^((d+1)*r) := by
  obtain ⟨K, hK⟩ := stair_short H htri hpos hmin
  obtain ⟨S, hS⟩ := stair_exists_large H htri hpos 1 zero_lt_one
  obtain ⟨r, s, hr, hs, hbuf, hp⟩ := exists_stair_scale d K S
  obtain ⟨c, _, hker, hlast, htop⟩ := hS s hs
  have hb := stairWeights_natAbs_le H hpos s c hlast htop
  have hshort := hK s (2^(r-1)) hbuf c hker
  have hdouble : 2 * 2^(r-1) = 2^r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [Nat.succ_sub_one, pow_succ' (2 : ℕ)]
  rw [hdouble] at hshort
  obtain ⟨A, hcard, hsub, hinj⟩ := box_to_DSS (Nat.succ_pos d) hr (stairWeights c) hb hshort
  refine ⟨r, _, A, hr, ?_, hcard, hsub, hinj, stair_peak_le hr hp⟩
  apply stair_peak_ne_zero
  · exact lt_of_lt_of_le (by positivity : 0 < 2^(r-1) + K) hbuf
  · exact Finset.prod_pos fun i _ ↦ Int.natAbs_pos.mpr (hpos i).ne'

end E1D
