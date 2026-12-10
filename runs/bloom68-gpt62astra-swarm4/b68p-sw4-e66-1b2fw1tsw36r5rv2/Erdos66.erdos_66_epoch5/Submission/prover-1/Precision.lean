import Submission.Design

/-! # Paying a uniform local precision cost at neighboring tiers -/
noncomputable section
namespace Erdos66.Assembly
open Finset

/-- Precision denominator charged to tier `t`, including up to four future tiers. -/
def pay (wanted : ℕ → ℕ) (t : ℕ) : ℕ := 500 * (1 + (range (t+5)).sup wanted)
lemma pay_pos (wanted : ℕ → ℕ) (t : ℕ) : 0 < pay wanted t := by unfold pay; omega
lemma le_pay (wanted : ℕ → ℕ) {u t : ℕ} (h : u ≤ t+4) :
    500 * (wanted u + 1) ≤ pay wanted t := by
  have := le_sup (f := wanted) (mem_range.mpr (by omega : u<t+5)); unfold pay; omega

namespace Design
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}
variable (W : Design E r charge)

/-- Relative uncertainty in an ordinary doubly active row. -/
def flatTol (f : ℕ) : ℝ := 2 * W.fam.ED f / W.fam.K f + 3 / W.fam.R f
/-- Relative upper bound in a row restricted to `BadFirst`. -/
def badTol (f : ℕ) : ℝ := 64 * W.fam.EB f / W.fam.K f + 4 / W.fam.R f

lemma flatTol_nonneg (f : ℕ) : 0 ≤ W.flatTol f := by
  dsimp only [flatTol, fam]; positivity
lemma badTol_nonneg (f : ℕ) : 0 ≤ W.badTol f := by unfold badTol; positivity

private theorem three_quarters {e K : ℕ} (he : e^4 ≤ K) (hK : 0 < K) :
    (K : ℝ)^(3/4:ℝ) * e ≤ K := by
  have h : (e:ℝ) ≤ (K:ℝ)^(1/4:ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (e:ℝ)^4) (by exact_mod_cast he : (e:ℝ)^4 ≤ K)
      (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg e)] at hh
    norm_num1 at hh
    simpa using hh
  calc _ ≤ (K : ℝ)^(3/4:ℝ)*(K:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
       _ = _ := by rw [←Real.rpow_add (show (0:ℝ)<K by exact_mod_cast hK)]; norm_num

lemma flatTol_le (f z : ℕ) (hz : 0 < z) (he : z ≤ E (W.S.k f)) (hr : z ≤ r (W.S.k f)) :
    W.flatTol f ≤ 115 / (z:ℝ) := by
  have hp : (0:ℝ)<W.fam.K f := Nat.cast_pos.mpr (W.fam.hK _)
  have hq : (0:ℝ)<W.fam.R f := Nat.cast_pos.mpr (W.fam.hR _)
  have hz' : (0:ℝ)<z := by exact_mod_cast hz
  have hE := three_quarters (le_trans (Nat.pow_le_pow_left he 4) (W.precision f)) (W.fam.hK f)
  have hR : (z:ℝ) ≤ W.fam.R f := by exact_mod_cast hr.trans (W.guard_precision f)
  change 2 * (56 * (W.fam.K f:ℝ)^(3/4:ℝ)) / W.fam.K f + 3 / (W.fam.R f : ℝ) ≤ _
  calc _ ≤ 112 / (z:ℝ) + 3 / (z:ℝ) := by
         apply add_le_add
         · rw [div_le_div_iff₀ hp hz']; linarith only [hE]
         · gcongr
       _ = _ := by ring

lemma badTol_le (f z : ℕ) (hz : 0 < z) (he : z ≤ E (W.S.k f)) (hr : z ≤ r (W.S.k f)) :
    W.badTol f ≤ 388 / (z:ℝ) := by
  have hp : (0:ℝ)<W.fam.K f := Nat.cast_pos.mpr (W.fam.hK _)
  have hq : (0:ℝ)<W.fam.R f := Nat.cast_pos.mpr (W.fam.hR _)
  have hz' : (0:ℝ)<z := by exact_mod_cast hz
  have hE : (z:ℝ) * W.h (W.S.k f) ≤ W.fam.K f := by
    exact_mod_cast (le_trans (Nat.mul_le_mul_right _ he) (W.split_precision f))
  have hR : (z:ℝ) ≤ W.fam.R f := by exact_mod_cast hr.trans (W.guard_precision f)
  change 64*((6*W.h (W.S.k f):ℕ):ℝ) / W.fam.K f + 4 / (W.fam.R f:ℝ) ≤ _
  calc _ ≤ 384 / (z:ℝ) + 4 / (z:ℝ) := by
         apply add_le_add
         · rw [div_le_div_iff₀ hp hz']; push_cast; linarith only [hE]
         · gcongr
       _ = _ := by ring

theorem tol_budget (wanted : ℕ → ℕ) {f k : ℕ} (hk : k ≤ W.S.k f+4)
    (he : pay wanted (W.S.k f) ≤ E (W.S.k f)) (hr : pay wanted (W.S.k f) ≤ r (W.S.k f)) :
    W.flatTol f ≤ 1/((wanted k:ℝ)+1) ∧ W.badTol f ≤ 1/((wanted k:ℝ)+1) := by
  have h := le_pay wanted hk
  have hz := show 0 < 500*(wanted k+1) by omega
  have hg := W.flatTol_le f _ hz (h.trans he) (h.trans hr)
  have hb := W.badTol_le f _ hz (h.trans he) (h.trans hr)
  push_cast at hg hb
  constructor <;> first
  | exact hg.trans (by rw [div_mul_eq_div_div,div_le_div_iff_of_pos_right (by positivity)]; norm_num)
  | exact hb.trans (by rw [div_mul_eq_div_div,div_le_div_iff_of_pos_right (by positivity)]; norm_num)

end Design
end Erdos66.Assembly
