import FormalConjecturesUtil

/-! # Subpower tag count for fixed-height ABBA

The base pays for both the alphabet per digit and the error-correction exponent.
It depends on the height and the target exponent, but not on the prefactor.
-/

namespace Erdos66.ABBA

open Filter Asymptotics

/-- The number of tags, including the scalar bin, digit tags, and ECC color. -/
def tagCount (B L P K M : ℕ) : ℕ :=
  M * (2 * (K + 1) * (Nat.log 2 P + 1)) *
    ((2 * (K + 1) * (Nat.log 2 B + 1) * (2 * K.factorial)) ^ L) *
    (2 ^ L * B ^ (8 * K ^ 2 * L / B))

/-- The length used for the radix encoding covers `[0,P)` with at most a factor `B` of slack. -/
theorem logLength_bounds {B P : ℕ} (hB : 2 ≤ B) (hP : 1 ≤ P) :
    P ≤ B ^ (Nat.log B P + 1) ∧ B ^ (Nat.log B P + 1) ≤ B * P := by
  refine ⟨(Nat.lt_pow_succ_log_self hB P).le, ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left B (Nat.pow_log_le_self B (by omega))

/-- A fixed multiple of the number of binary levels costs arbitrarily little exponent. -/
private theorem eventually_logCost_le (C : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ((C * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ e := by
  have hlog : Real.logb 2 =o[atTop] fun x : ℝ => x ^ e := by
    simpa [Real.logb, div_eq_mul_inv, mul_comm] using!
      (isLittleO_log_rpow_atTop he).const_mul_left (Real.log 2)⁻¹
  have hone : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun x : ℝ => x ^ e :=
    (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (tendsto_rpow_atTop he)
  have hb := ((hlog.add hone).const_mul_left (C : ℝ)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb] with n hn
  have hfloor : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by simpa using Real.natLog_le_logb n 2
  push_cast
  calc
    _ ≤ (C : ℝ) * (Real.logb 2 n + 1) := by gcongr
    _ ≤ ‖(C : ℝ) * (Real.logb 2 n + 1)‖ := le_abs_self _
    _ ≤ _ := by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) e)] using hn

/-- A single radix base works for every fixed `M`, even if `M` is chosen after `B`. -/
theorem exists_base_tagCount_le (K : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ M : ℕ, ∀ᶠ P : ℕ in atTop,
      (tagCount B (Nat.log B P + 1) P K M : ℝ) ≤ (P : ℝ) ^ δ := by
  let e := δ / 5
  have he : 0 < e := by dsimp [e]; positivity
  let A := 2 * (K + 1)
  let Q := 2 * K.factorial
  let D := 8 * K ^ 2
  -- Choose B before M: the combined digit alphabet is ≤ B^e and the ECC radius is ≤ eL.
  obtain ⟨B, hB, hW, hD⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    ((eventually_logCost_le (2 * A * Q) he).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((D : ℝ) / e)))).exists
  refine ⟨B, hB, fun M => ?_⟩
  filter_upwards [eventually_ge_atTop B, eventually_logCost_le (M * A) he] with P hBP hT
  let L := Nat.log B P + 1
  let W := 2 * A * Q * (Nat.log 2 B + 1)
  let T := M * A * (Nat.log 2 P + 1)
  let r := D * L / B
  have hB₁ : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hP₀ : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  -- For P ≥ B, the one extra digit costs at most a factor P.
  have hlen : (B : ℝ) ^ L ≤ (P : ℝ) ^ 2 := by
    exact_mod_cast (calc
      B ^ L ≤ B * P := (logLength_bounds hB (by omega)).2
      _ ≤ P ^ 2 := by simpa only [sq] using Nat.mul_le_mul_right P hBP)
  have hbudget : ((B : ℝ) ^ L) ^ e ≤ (P : ℝ) ^ (2 * e) := calc
    _ ≤ ((P : ℝ) ^ 2) ^ e := Real.rpow_le_rpow (by positivity) hlen he.le
    _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg P) 2 e]; norm_num
  have hword : (W : ℝ) ^ L ≤ (P : ℝ) ^ (2 * e) := calc
    _ ≤ ((B : ℝ) ^ e) ^ L := pow_le_pow_left₀ (Nat.cast_nonneg W) hW L
    _ = ((B : ℝ) ^ L) ^ e := Real.rpow_pow_comm (Nat.cast_nonneg B) e L
    _ ≤ _ := hbudget
  have hr : (r : ℝ) ≤ (L : ℝ) * e := calc
    _ ≤ ((D * L : ℕ) : ℝ) / B := Nat.cast_div_le
    _ ≤ (L : ℝ) * e := by
      rw [Nat.cast_mul, div_le_iff₀ (by linarith : 0 < (B : ℝ))]
      calc
        (D : ℝ) * L ≤ ((B : ℝ) * e) * L :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hD) (Nat.cast_nonneg L)
        _ = _ := by ring
  have hecc : (B : ℝ) ^ r ≤ (P : ℝ) ^ (2 * e) := calc
    _ = (B : ℝ) ^ (r : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (B : ℝ) ^ ((L : ℝ) * e) := Real.rpow_le_rpow_of_exponent_le hB₁ hr
    _ = ((B : ℝ) ^ L) ^ e := Real.rpow_natCast_mul (Nat.cast_nonneg B) L e
    _ ≤ _ := hbudget
  have hid : tagCount B L P K M = T * W ^ L * B ^ r := by
    change M * (A * (Nat.log 2 P + 1)) * (A * (Nat.log 2 B + 1) * Q) ^ L *
      (2 ^ L * B ^ r) = T * W ^ L * B ^ r
    simp only [T, W, mul_pow]
    ring
  change (tagCount B L P K M : ℝ) ≤ _
  rw [hid, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  calc
    _ ≤ (P : ℝ) ^ e * (P : ℝ) ^ (2 * e) * (P : ℝ) ^ (2 * e) := by gcongr
    _ = _ := by rw [← Real.rpow_add hP₀, ← Real.rpow_add hP₀]; congr 1; dsimp [e]; ring

end Erdos66.ABBA
