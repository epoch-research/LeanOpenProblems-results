import Submission.VW.Interface

/-! # Integral velocities from two returns -/

namespace VW.Slow

theorem phase_step (p M a d i t : ℕ) :
    phase p M (a+t*d) i = phase p M a i + (t : ℝ)*phase p M d i := by
  simp only [phase, Nat.cast_add, Nat.cast_mul, div_eq_mul_inv]
  ring

private lemma bin_width {q : ℕ} (hq : 0 < q) {x y : ℝ} (he : bin q x = bin q y) :
    |Int.fract x - Int.fract y| < 1/(q : ℝ) := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have lo (z : ℝ) : (bin q z : ℝ) ≤ q * Int.fract z :=
    Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg z))
  have hi (z : ℝ) : (q : ℝ) * Int.fract z < (bin q z : ℝ) + 1 := Nat.lt_floor_add_one _
  apply (lt_div_iff₀ hp).mpr
  rw [mul_comm, ← abs_of_pos hp, ← abs_mul, mul_sub, abs_lt]
  constructor <;> linarith [lo x, hi x, lo y, hi y, congrArg (Nat.cast : ℕ → ℝ) he]

/-- The approximant is the difference of the actual floors at the endpoints.
At exponent zero the bins agree automatically. -/
private lemma approx_of_pair {h p M q a d i : ℕ} (hq : 0 < q) (hi : i ≤ h)
    {t v : ℕ} (htv : t ≤ v)
    (he : chart h p M q (a+t*d) = chart h p M q (a+v*d)) :
    let b := ⌊phase p M (a+v*d) i⌋ - ⌊phase p M (a+t*d) i⌋
    |((v-t : ℕ) : ℝ)*phase p M d i - (b : ℝ)| < 1/(q : ℝ) := by
  have he' : bin q (phase p M (a+v*d) i) = bin q (phase p M (a+t*d) i) := by
    cases i with
    | zero => simp only [phase, bin, pow_zero, div_one, Int.fract_natCast]
    | succ j => exact congrFun he.symm ⟨j, by omega⟩
  have h := bin_width hq he'
  dsimp only
  rw [Nat.cast_sub htv, Int.cast_sub]
  convert h using 2
  simp only [Int.fract, phase_step]
  ring

private lemma sync {k R s u : ℕ} {b c : ℤ} {x : ℝ} (hR : 2*k < R)
    (hs : s ≤ k) (hu : u ≤ k)
    (hb : |(s : ℝ)*x - b| < 1/(R : ℝ)) (hc : |(u : ℝ)*x - c| < 1/(R : ℝ)) :
    (s : ℤ)*c = (u : ℤ)*b := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have bound : |(s : ℝ)*c - u*b| < 1 := calc
    _ = |(u : ℝ)*((s : ℝ)*x - b) - s*((u : ℝ)*x - c)| := by congr 1; ring
    _ ≤ |(u : ℝ)*((s : ℝ)*x - b)| + |(s : ℝ)*((u : ℝ)*x - c)| := abs_sub _ _
    _ ≤ (k : ℝ)*(1/R) + k*(1/R) := by
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u),
        abs_of_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
      exact add_le_add (mul_le_mul (by exact_mod_cast hu) hb.le (abs_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul (by exact_mod_cast hs) hc.le (abs_nonneg _) (Nat.cast_nonneg _))
    _ = 2*(k : ℝ)/R := by ring
    _ < 1 := (div_lt_one hRp).mpr (by exact_mod_cast hR)
  have hz : |(s : ℤ)*c - u*b| < 1 := by exact_mod_cast bound
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hz)

private lemma ordered_return {α : Type*} {k : ℕ} {w : Fin k → α} (hn : ¬ Function.Injective w) :
    ∃ t v : Fin k, t < v ∧ w t = w v := by
  obtain ⟨t,v,he,hne⟩ := Function.not_injective_iff.mp hn
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨t,v,h,he⟩
  · exact ⟨v,t,h,he.symm⟩

/-- Saturation of the two return lengths removes the denominator in every
coordinate. The two pairs may start at different times. -/
theorem velocity_of_returns {h k r p L R a d : ℕ} (hrk : r ≤ k) (hL : 0 < L)
    (hR : 2*k < R) (hsat : Saturates k r L)
    (hU : ¬ Function.Injective (packet (chart h p 1 (L*R)) k a d))
    (hΓ : ∃ t v : Fin k, t < v ∧ v.val-t.val ≤ r ∧
      packet (chart h p L R) k a d t = packet (chart h p L R) k a d v)
    {i : ℕ} (hi : i ≤ h) : ∃ m : ℤ, |phase p L d i - m| < 1/(R : ℝ) := by
  obtain ⟨t,v,htv,he⟩ := ordered_return hU
  obtain ⟨t',v',htv',hu,he'⟩ := hΓ
  let s := v.val-t.val
  let u := v'.val-t'.val
  have hs : 0 < s := Nat.sub_pos_of_lt htv
  have hu' : 0 < u := Nat.sub_pos_of_lt htv'
  have hsk : s ≤ k := (Nat.sub_le ..).trans v.isLt.le
  have hRp : 0 < R := by omega
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hRp' : 0 < (R : ℝ) := by exact_mod_cast hRp
  let b := ⌊phase p 1 (a+v.val*d) i⌋ - ⌊phase p 1 (a+t.val*d) i⌋
  let c := ⌊phase p L (a+v'.val*d) i⌋ - ⌊phase p L (a+t'.val*d) i⌋
  have hb : |(s : ℝ)*phase p 1 d i - b| < 1/((L*R : ℕ) : ℝ) :=
    approx_of_pair (Nat.mul_pos hL hRp) hi htv.le he
  have hc : |(u : ℝ)*phase p L d i - c| < 1/(R : ℝ) := approx_of_pair hRp hi htv'.le he'
  have hscale : phase p L d i = L*phase p 1 d i := by simp [phase, mul_div_assoc]
  have hb' : |(s : ℝ)*phase p L d i - (((L : ℤ)*b : ℤ) : ℝ)| < 1/(R : ℝ) := calc
    _ = (L : ℝ)*|(s : ℝ)*phase p 1 d i - b| := by
      rw [hscale, ← abs_of_pos hLp, ← abs_mul, abs_of_pos hLp]
      push_cast
      congr 1; ring
    _ < (L : ℝ)*(1/((L*R : ℕ) : ℝ)) := mul_lt_mul_of_pos_left hb hLp
    _ = _ := by push_cast; field_simp
  have eq := sync hR hsk (hu.trans hrk) hb' hc
  have dvd : (s : ℤ) ∣ (u : ℤ)*L*b := ⟨c, by simpa only [mul_assoc] using eq.symm⟩
  obtain ⟨m,hm⟩ := hsat s u hs hsk hu' hu b dvd
  refine ⟨m, ?_⟩
  rw [hm, Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hb'
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s from hs)
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hs') hb'

/-- The rational error has denominator dividing `p^h`. -/
theorem error_lower {h p L d i : ℕ} (hp : 0 < p) (hi : i ≤ h) (m : ℤ)
    (hne : phase p L d i - m ≠ 0) : 1/((p^h : ℕ) : ℝ) ≤ |phase p L d i - m| := by
  let w : ℤ := (L*d : ℕ) - m*(p^i : ℕ)
  have hi' : 0 < (p : ℝ)^i := by positivity
  have eq : phase p L d i - m = (w : ℝ)/(p : ℝ)^i := by
    simp only [phase, w, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_pow]
    push_cast
    field_simp
  have hw : w ≠ 0 := fun hz ↦ hne (by rw [eq, hz]; simp)
  have hw' : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hw
  have hpow : (p : ℝ)^i ≤ (p : ℝ)^h := by
    exact_mod_cast Nat.pow_le_pow_right hp hi
  rw [eq, abs_div, abs_of_pos hi', Nat.cast_pow]
  exact (one_div_le_one_div_of_le hi' hpow).trans (div_le_div_of_nonneg_right hw' hi'.le)

end VW.Slow
