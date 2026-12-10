import Submission.TorusGeomDefs

/-! # Relative labels distinguish all samples of a short wrapped progression -/

namespace Torus138

private theorem abs_affine_sub_le {a γ K s t : ℝ} (hs : s ∈ Set.Icc 0 K)
    (ht : t ∈ Set.Icc 0 K) : |(a + s * γ) - (a + t * γ)| ≤ K * |γ| := by
  rw [show (a + s * γ) - (a + t * γ) = (s - t) * γ by ring, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg γ)
  exact abs_le.mpr ⟨by linarith only [hs.1, ht.2], by linarith only [hs.2, ht.1]⟩

/-- If an affine segment starting in `[0,1)` wraps at time `r ∈ [0,K]`, the fractional
part at *every* time in `[0,K]` is within `K * |γ|` of `0` or `1`. -/
theorem affine_fract_near_endpoint_of_wrap {a γ K r t : ℝ} (ha : a ∈ Set.Ico 0 1)
    (hr : r ∈ Set.Icc 0 K) (hwrap : ⌊a + r * γ⌋ ≠ 0) (ht : t ∈ Set.Icc 0 K) :
    min (Int.fract (a + t * γ)) (1 - Int.fract (a + t * γ)) ≤ K * |γ| := by
  let f (v : ℝ) := a + v * γ
  have hcont : ContinuousOn f (Set.Icc 0 r) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hf0 : f 0 = a := by simp [f]
  -- Locate the crossed integer on the segment, including a hit exactly at time `r`.
  have hhit : ∃ z : ℤ, (z : ℝ) ∈ f '' Set.Icc 0 r := by
    by_cases hneg : f r < 0
    · refine ⟨0, intermediate_value_Icc' hr.1 hcont ?_⟩
      simpa only [Set.mem_Icc, Int.cast_zero, hf0] using And.intro hneg.le ha.1
    · have hone : 1 ≤ f r := le_of_not_gt fun h =>
        hwrap (Int.floor_eq_zero_iff.mpr ⟨le_of_not_gt hneg, h⟩)
      refine ⟨1, intermediate_value_Icc hr.1 hcont ?_⟩
      simpa only [Set.mem_Icc, Int.cast_one, hf0] using And.intro ha.2.le hone
  obtain ⟨z, c, hc, hz⟩ := hhit
  calc
    min _ _ = |f t - round (f t)| := (abs_sub_round_eq_min (f t)).symm
    _ ≤ |f t - (z : ℝ)| := round_le _ _
    _ = |f t - f c| := by rw [hz]
    _ ≤ K * |γ| := abs_affine_sub_le ht ⟨hc.1, hc.2.trans hr.2⟩

/-- The unwrapped and wrapped differences differ by an integer. If their absolute
values sum to less than one, that integer is zero. -/
private theorem fract_sub_eq_of_short {a b : ℝ} (h : |a - b| + |Int.fract a - Int.fract b| < 1) :
    Int.fract a - Int.fract b = a - b := by
  have hi : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| < 1 := calc
    _ = |(a - b) - (Int.fract a - Int.fract b)| := by
      rw [Int.cast_sub]
      congr 1
      simp only [Int.fract]
      ring
    _ ≤ _ := abs_sub _ _
    _ < 1 := h
  have hz : ⌊a⌋ - ⌊b⌋ = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hi)
  simp only [Int.fract, sub_eq_zero.mp hz]
  abel

/-- On a short progression that wraps in at least one coordinate, a label whose equal
values satisfy the two-sided relative endpoint estimate cannot repeat. -/
theorem wrapped_label_injective {D k : ℕ} {B : Type*} (y : Fin k → Fin D → ℝ)
    (y0 γ : Fin D → ℝ) (ℓ : Fin k → B) (hy0 : ∀ i, 0 ≤ y0 i) (hy1 : ∀ i, y0 i < 1)
    (hγ : ∀ i, (k : ℝ) * |γ i| < 1 / 4)
    (ha : ∀ t i, y t i = Int.fract (y0 i + (t.val : ℝ) * γ i))
    (hwrap : ∃ (i : Fin D) (r : Fin k), ⌊y0 i + (r.val : ℝ) * γ i⌋ ≠ 0)
    (hrel : ∀ s t, ℓ s = ℓ t → ∀ i,
      |y s i - y t i| ≤ min (y s i) (1 - y s i) / (2 * (k : ℝ))) : Function.Injective ℓ := by
  obtain ⟨i, r, hw⟩ := hwrap
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt r.isLt)
  have hk : (0 : ℝ) < k := zero_lt_one.trans_le hk1
  have htI (v : Fin k) : (v.val : ℝ) ∈ Set.Icc 0 (k : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast v.isLt.le⟩
  have hpos : 0 < |γ i| := abs_pos.mpr fun h => hw (by
    rw [h, mul_zero, add_zero]
    exact Int.floor_eq_zero_iff.mpr ⟨hy0 i, hy1 i⟩)
  intro s t hst
  have hnear : min (y s i) (1 - y s i) ≤ (k : ℝ) * |γ i| := by
    rw [ha]
    exact affine_fract_near_endpoint_of_wrap ⟨hy0 i, hy1 i⟩ (htI r) hw (htI s)
  have hhalf : |y s i - y t i| ≤ |γ i| / 2 := calc
    _ ≤ _ := hrel s t hst i
    _ ≤ (k : ℝ) * |γ i| / (2 * (k : ℝ)) := div_le_div_of_nonneg_right hnear (by positivity)
    _ = _ := by rw [mul_comm (k : ℝ) |γ i|, mul_div_mul_right _ _ hk.ne']
  have hsmall := hhalf.trans_lt (half_lt_self hpos)
  let x (v : Fin k) := y0 i + (v.val : ℝ) * γ i
  have hx (v : Fin k) : y v i = Int.fract (x v) := ha v i
  have hunwrap : |x s - x t| < 1 / 4 := (abs_affine_sub_le (htI s) (htI t)).trans_lt (hγ i)
  have hslope : |γ i| < 1 / 4 := (le_mul_of_one_le_left hpos.le hk1).trans_lt (hγ i)
  have hclose : |x s - x t| + |Int.fract (x s) - Int.fract (x t)| < 1 := by
    rw [← hx s, ← hx t]
    linarith only [hunwrap, hsmall.trans hslope]
  have heq : |y s i - y t i| = |(s.val : ℝ) - (t.val : ℝ)| * |γ i| := by
    rw [hx s, hx t, fract_sub_eq_of_short hclose, ← abs_mul]
    congr 1
    dsimp only [x]
    ring
  rw [heq] at hsmall
  have hgap : |(s.val : ℝ) - (t.val : ℝ)| < 1 := (mul_lt_iff_lt_one_left hpos).mp hsmall
  have hzero : (s.val : ℤ) - (t.val : ℤ) = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hgap)
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp hzero)

end Torus138
