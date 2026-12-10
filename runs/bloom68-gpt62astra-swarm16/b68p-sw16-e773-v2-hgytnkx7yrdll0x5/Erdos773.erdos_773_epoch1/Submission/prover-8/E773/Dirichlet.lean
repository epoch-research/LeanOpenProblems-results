import Mathlib

/-!
# The normalized geometric sum on a signed integer interval

`Erdos773.Dirichlet.e` uses the positive `2πi` convention. Frequencies are real
representatives modulo one; `distToInt` is the norm of their class in `UnitAddCircle`.
`avg L M t` is Mathlib's `Finset.expect` on the integers `L ≤ z < L + M`,
so it is zero on an empty interval. Both `L` and `M` are integers.
-/

namespace Erdos773.Dirichlet

open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

/-- The additive phase `e(t) = exp(2πit)`. -/
def e (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

theorem e_eq_exp_I_mul (t : ℝ) :
    e t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

theorem e_eq_fourierChar (t : ℝ) : e t = (Real.fourierChar t : ℂ) := by
  rw [e_eq_exp_I_mul, Real.fourierChar_apply, mul_comm Complex.I]

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

@[simp] theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal]

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp [e, mul_add, Complex.exp_add]

theorem e_neg (t : ℝ) : e (-t) = (e t)⁻¹ := by simp [e, Complex.exp_neg]

@[simp] theorem conj_e (t : ℝ) : conj (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

/-- Sign convention for a differenced phase. -/
theorem e_sub (s t : ℝ) : e (s - t) = e s * conj (e t) := by
  rw [conj_e, sub_eq_add_neg, e_add]

theorem e_box (a b c d : ℝ) :
    e a * conj (e b) * conj (e c) * e d = e (a - b - c + d) := by
  rw [e_add, e_sub, e_sub]

/-- Row/column rectangle signs `+ - - +`, with a common spatial variable. -/
theorem e_box_mul (a b c d z : ℝ) :
    e (a*z) * conj (e (b*z)) * conj (e (c*z)) * e (d*z) = e ((a-b-c+d)*z) := by
  rw [e_box, add_mul, sub_mul, sub_mul]

@[simp] theorem e_intCast (k : ℤ) : e (k : ℝ) = 1 := by
  rw [e, Complex.ofReal_intCast, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

@[simp] theorem e_add_intCast (t : ℝ) (k : ℤ) : e (t + k) = e t := by
  simp [e_add]

@[simp] theorem e_sub_intCast (t : ℝ) (k : ℤ) : e (t - k) = e t := by
  rw [e_sub, e_intCast, map_one, mul_one]

@[simp] theorem e_add_intCast_mul_intCast (t : ℝ) (k z : ℤ) :
    e ((t + k) * (z : ℝ)) = e (t * z) := by
  rw [add_mul, ← Int.cast_mul, e_add_intCast]

theorem e_mul_natCast (t : ℝ) (n : ℕ) : e (t * n) = e t ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem e_mul_intCast (t : ℝ) (z : ℤ) : e (t * z) = e t ^ z := by
  unfold e
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- Distance of a real frequency to the nearest integer. -/
def distToInt (t : ℝ) : ℝ := |t - (round t : ℝ)|

theorem distToInt_eq_norm (t : ℝ) : distToInt t = ‖(t : UnitAddCircle)‖ :=
  UnitAddCircle.norm_eq.symm

theorem distToInt_nonneg (t : ℝ) : 0 ≤ distToInt t := abs_nonneg _

theorem distToInt_le_half (t : ℝ) : distToInt t ≤ 1 / 2 := abs_sub_round t

theorem distToInt_le_abs (t : ℝ) (k : ℤ) : distToInt t ≤ |t - (k : ℝ)| := round_le t k

@[simp] theorem distToInt_add_intCast (t : ℝ) (k : ℤ) : distToInt (t + k) = distToInt t := by
  simp [distToInt]

theorem distToInt_eq_zero_iff (t : ℝ) : distToInt t = 0 ↔ ∃ k : ℤ, t = (k : ℝ) := by
  refine ⟨fun h ↦ ⟨round t, sub_eq_zero.mp (abs_eq_zero.mp h)⟩, ?_⟩
  rintro ⟨k, rfl⟩
  simp [distToInt]

theorem norm_one_sub_e_eq (t : ℝ) : ‖1 - e t‖ = 2 * |Real.sin (Real.pi * t)| := by
  rw [norm_sub_rev, e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    show 2 * Real.pi * t / 2 = Real.pi * t by ring]

/-- The chord bound, including integral frequencies, from Jordan's inequality. -/
theorem four_mul_distToInt_le_norm_one_sub_e (t : ℝ) : 4 * distToInt t ≤ ‖1 - e t‖ := by
  let u : ℝ := t - (round t : ℝ)
  have eu : e u = e t := e_sub_intCast t (round t)
  have hu : |u| ≤ 1 / 2 := abs_sub_round t
  have hx : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hx
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  change 4 * |u| ≤ _
  rw [← eu, norm_one_sub_e_eq]
  linarith only [hs]

/-- Character average on a translated integer interval, normalized by its actual cardinality. -/
def avg (L M : ℤ) (t : ℝ) : ℂ := 𝔼 z ∈ Ico L (L + M), e (t * (z : ℝ))

@[simp] theorem avg_add_intCast (L M : ℤ) (t : ℝ) (k : ℤ) : avg L M (t + k) = avg L M t := by
  simp only [avg, e_add_intCast_mul_intCast]

theorem avg_eq_zero_of_nonpos (L : ℤ) {M : ℤ} (hM : M ≤ 0) (t : ℝ) : avg L M t = 0 := by
  rw [avg, Ico_eq_empty_of_le (by omega : L + M ≤ L), expect_empty]

/-- The initial point contributes only a unit phase, including for negative `L`. -/
theorem sum_Ico_eq_geom (L M : ℤ) (t : ℝ) :
    (∑ z ∈ Ico L (L + M), e (t * (z : ℝ))) =
      e (t * L) * ∑ n ∈ range M.toNat, e t ^ n := by
  simp only [Int.Ico_eq_finset_map, add_sub_cancel_left, sum_map, Function.Embedding.trans_apply,
    Nat.castEmbedding_apply, addLeftEmbedding_apply, Int.cast_add, Int.cast_natCast, mul_add,
    e_add, e_mul_natCast, Finset.mul_sum]

theorem toNat_mul_avg (L M : ℤ) (t : ℝ) :
    (M.toNat : ℂ) * avg L M t = ∑ z ∈ Ico L (L + M), e (t * (z : ℝ)) := by
  simpa only [avg, Int.card_Ico, add_sub_cancel_left] using
    card_mul_expect (Ico L (L + M)) (fun z : ℤ ↦ e (t * (z : ℝ)))

/-- Division-free geometric identity: valid also at integer frequencies and length zero. -/
theorem avg_geom_identity (L M : ℤ) (t : ℝ) (hM : 0 ≤ M) :
    (M : ℂ) * avg L M t * (1 - e t) = e (t * L) * (1 - e (t * M)) := by
  have hc : (M.toNat : ℂ) = (M : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hM
  have hr : (M.toNat : ℝ) = (M : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hM
  rw [← hc, toNat_mul_avg, sum_Ico_eq_geom, mul_assoc, geom_sum_mul_neg, ← e_mul_natCast, hr]

/-- Trivial bound, with no assumptions on the signed length or frequency. -/
theorem norm_avg_le_one (L M : ℤ) (t : ℝ) : ‖avg L M t‖ ≤ 1 := by
  unfold avg
  rcases (Ico L (L + M)).eq_empty_or_nonempty with h | h
  · simp [h]
  · exact (RCLike.norm_expect_le (K := ℂ)).trans (expect_le h (fun z _ ↦ (norm_e (t*z)).le))

/-- Uniform, denominator-free estimate. In particular there is no division by zero at resonance. -/
theorem norm_avg_mul_le_one (L M : ℤ) (t : ℝ) (hM : 0 ≤ M) :
    ‖avg L M t‖ * (2 * (M : ℝ) * distToInt t) ≤ 1 := by
  have hm : 0 ≤ (M : ℝ) := by exact_mod_cast hM
  have hn : (M : ℝ) * ‖avg L M t‖ * ‖1 - e t‖ = ‖1 - e (t * M)‖ := by
    simpa only [norm_mul, Complex.norm_intCast, abs_of_nonneg hm, norm_e, one_mul] using
      congrArg (fun w : ℂ ↦ ‖w‖) (avg_geom_identity L M t hM)
  have htop : ‖1 - e (t * M)‖ ≤ 2 := by
    simpa only [norm_one, norm_e, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (e (t*M))
  have h := mul_le_mul_of_nonneg_left (four_mul_distToInt_le_norm_one_sub_e t)
    (mul_nonneg hm (norm_nonneg (avg L M t)))
  nlinarith only [h.trans (hn.le.trans htop)]

/-- Off resonance, an interval of length `M` has the bound `1/(2 M distToInt(t))`. -/
theorem norm_avg_le {L M : ℤ} {t : ℝ} (hM : 0 < M) (hd : distToInt t ≠ 0) :
    ‖avg L M t‖ ≤ 1 / (2 * (M : ℝ) * distToInt t) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have ht : 0 < distToInt t := lt_of_le_of_ne (distToInt_nonneg t) hd.symm
  exact (le_div_iff₀ (by positivity)).2 (norm_avg_mul_le_one L M t hM.le)

/-- Inverse in the quotient metric. Unlike `norm_avg_le`, it includes integral frequencies. -/
theorem distToInt_le_of_le_norm_avg {L M : ℤ} {t η : ℝ} (hM : 0 < M) (hη : 0 < η)
    (h : η ≤ ‖avg L M t‖) : distToInt t ≤ 1 / (2 * (M : ℝ) * η) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have ht := distToInt_nonneg t
  apply (le_div_iff₀ (by positivity)).2
  calc
    distToInt t * (2 * (M : ℝ) * η) = η * (2 * (M : ℝ) * distToInt t) := by ring
    _ ≤ ‖avg L M t‖ * (2 * (M : ℝ) * distToInt t) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ 1 := norm_avg_mul_le_one L M t hM.le

/-- A large response pins the frequency within `1/(M η)` of an explicit integer (`round t`). -/
theorem exists_int_of_le_norm_avg {L M : ℤ} {t η : ℝ} (hM : 0 < M) (hη : 0 < η)
    (h : η ≤ ‖avg L M t‖) : ∃ k : ℤ, |t - (k : ℝ)| ≤ 1 / ((M : ℝ) * η) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨round t, (distToInt_le_of_le_norm_avg hM hη h).trans ?_⟩
  exact one_div_le_one_div_of_le (mul_pos hm hη) (by nlinarith only [mul_pos hm hη])

end
end Erdos773.Dirichlet

#print axioms Erdos773.Dirichlet.four_mul_distToInt_le_norm_one_sub_e
#print axioms Erdos773.Dirichlet.avg_geom_identity
#print axioms Erdos773.Dirichlet.norm_avg_le_one
#print axioms Erdos773.Dirichlet.norm_avg_le
#print axioms Erdos773.Dirichlet.distToInt_le_of_le_norm_avg
#print axioms Erdos773.Dirichlet.exists_int_of_le_norm_avg
