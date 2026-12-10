import FormalConjecturesUtil

/-! Height arithmetic can be borrowed directly from Mathlib. No metric instance is necessary. -/
namespace E126Architecture
open Height

def ratHeight (q : ℚ) : ℕ := max q.num.natAbs q.den
noncomputable def hdist (a b : ℚ) : ℝ := logHeight₁ (a / b)

lemma ratHeight_cast (q : ℚ) : (ratHeight q : ℝ) = mulHeight₁ q :=
  (Rat.mulHeight₁_eq_max q).symm

lemma ratHeight_one_le (q : ℚ) : 1 ≤ ratHeight q := by
  have := Height.one_le_mulHeight₁ q
  rw [← ratHeight_cast] at this
  exact_mod_cast this

lemma ratHeight_inv (q : ℚ) : ratHeight q⁻¹ = ratHeight q := by
  have : (ratHeight q⁻¹ : ℝ) = ratHeight q := by
    rw [ratHeight_cast, ratHeight_cast, Height.mulHeight₁_inv]
  exact_mod_cast this

lemma ratHeight_mul_le (q r : ℚ) : ratHeight (q * r) ≤ ratHeight q * ratHeight r := by
  have := Height.mulHeight₁_mul_le q r
  simp only [← ratHeight_cast] at this
  exact_mod_cast this

lemma hdist_nonneg (a b : ℚ) : 0 ≤ hdist a b := Height.zero_le_logHeight₁ _

lemma hdist_self {a : ℚ} (ha : a ≠ 0) : hdist a a = 0 := by
  simp [hdist, ha]

lemma hdist_comm (a b : ℚ) : hdist a b = hdist b a := by
  unfold hdist
  rw [← Height.logHeight₁_inv (a / b), inv_div]

lemma hdist_triangle (a b c : ℚ) (hb : b ≠ 0) :
    hdist a c ≤ hdist a b + hdist b c := by
  have h : a / c = (a / b) * (b / c) := by field_simp
  simpa only [hdist, h] using Height.logHeight₁_mul_le (a / b) (b / c)

/-- The cutoff's multiplicative height comparison needs only the product inequality. -/
lemma ratHeight_ratio_bound (x b t : ℚ) (hb : b ≠ 0) :
    ratHeight (x / t) ≤ ratHeight (x / b) * ratHeight (b / t) := by
  have h : x / t = (x / b) * (b / t) := by field_simp
  rw [h]
  exact ratHeight_mul_le _ _

/-- Primitive positive rational coordinates, isolated from future gcd manipulations. -/
lemma positive_coordinates {q : ℚ} (hq : 0 < q) :
    ∃ U V : ℕ, 0 < U ∧ 0 < V ∧ U.Coprime V ∧
      q = (U : ℚ) / V ∧ ratHeight q = max U V := by
  refine ⟨q.num.natAbs, q.den, ?_, q.den_pos, q.reduced, ?_, rfl⟩
  · have hnum : 0 < q.num := Rat.num_pos.mpr hq
    exact Int.natAbs_pos.mpr (ne_of_gt hnum)
  · have hnum : (q.num.natAbs : ℤ) = q.num :=
      Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
    have hcast : (q.num.natAbs : ℚ) = q.num := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ ↦ (z : ℚ)) hnum
    rw [hcast, Rat.num_div_den]

lemma ratHeight_eq_one_iff {q : ℚ} (hq : 0 < q) : ratHeight q = 1 ↔ q = 1 := by
  constructor
  · intro h
    obtain ⟨U, V, hU, hV, hcop, hq', hmax⟩ := positive_coordinates hq
    rw [hmax] at h
    have hUV : U = 1 ∧ V = 1 := by
      have := le_max_left U V
      have := le_max_right U V
      omega
    simp [hq', hUV.1, hUV.2]
  · rintro rfl
    norm_num [ratHeight]


end E126Architecture
