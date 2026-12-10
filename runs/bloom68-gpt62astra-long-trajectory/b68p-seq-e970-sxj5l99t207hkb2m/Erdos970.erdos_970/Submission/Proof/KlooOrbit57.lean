import Submission.Proof.KlooOrbit57Fourier
import Submission.Proof.KlooOrbit57Geometry

/-! # An elementary Kloosterman bound by the diagonal unit orbit

The diagonal transformations `(a,b) ↦ (ta,t⁻¹b)` preserve the hyperbola. Thus a
nonzero frequency occurs with its whole free unit orbit in the fourth moment,
including when just one frequency coordinate is nonzero.
-/

namespace Erdos970.Research.Sheet57
open Finset

variable {q : ℕ}
local notation "K" => ZMod q
local notation "P" => K × K

/-- Product-preserving dilation, used on points and on frequencies. -/
def klooDilate (t : Kˣ) (x : P) : P := ((t : K) * x.1, (↑t⁻¹ : K) * x.2)

private theorem klooDilate_product (t : Kˣ) (x : P) :
    (klooDilate t x).1 * (klooDilate t x).2 = x.1 * x.2 := by
  calc
    _ = ((t : K) * (↑t⁻¹ : K)) * (x.1 * x.2) := by unfold klooDilate; dsimp; ac_rfl
    _ = _ := by simp

private theorem klooDilate_inv (t : Kˣ) (x : P) : klooDilate t⁻¹ (klooDilate t x) = x := by
  apply Prod.ext <;> simp only [klooDilate, inv_inv, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]

/-- Changing variables on the product level set gives exact equality of coefficients. -/
theorem fourierSum_hyper_dilate [NeZero q] (c : K) (t : Kˣ) (w : P) :
    fourierSum (hyper q c) (klooDilate t w) = fourierSum (hyper q c) w := by
  have closed (a : Kˣ) (x : P) (hx : x ∈ hyper q c) : klooDilate a x ∈ hyper q c :=
    mem_hyper.mpr ((klooDilate_product a x).trans (mem_hyper.mp hx))
  unfold fourierSum
  apply sum_nbij' (klooDilate t) (klooDilate t⁻¹) (closed t) (closed t⁻¹)
    (fun x _ => klooDilate_inv t x) (fun x _ => by simpa only [inv_inv] using klooDilate_inv t⁻¹ x)
  intro x _
  simp only [klooPhase, klooDilate]
  congr 1; ring

variable [Fact q.Prime]

private theorem klooDilate_free {w : P} (hw : w ≠ 0) :
    Function.Injective (fun t : Kˣ => klooDilate t w) := by
  intro a b h
  by_cases h₁ : w.1 = 0
  · have h₂ : w.2 ≠ 0 := fun h₂ => hw (Prod.ext h₁ h₂)
    apply inv_injective
    exact Units.ext (mul_right_cancel₀ h₂ (congrArg Prod.snd h))
  · exact Units.ext (mul_right_cancel₀ h₁ (congrArg Prod.fst h))

/-- The single orbit already accounts for `q - 1` copies of its fourth power. -/
theorem hyper_orbit_fourth_le (c : K) (w : P) (hw : w ≠ 0) :
    ((q - 1 : ℕ) : ℝ) * ‖fourierSum (hyper q c) w‖ ^ 4 ≤ ∑ z, ‖fourierSum (hyper q c) z‖ ^ 4 := by
  let e : Kˣ ↪ P := ⟨_, klooDilate_free hw⟩
  calc
    _ = ∑ t : Kˣ, ‖fourierSum (hyper q c) (e t)‖ ^ 4 := by
      change _ = ∑ t : Kˣ, ‖fourierSum (hyper q c) (klooDilate t w)‖ ^ 4
      simp only [fourierSum_hyper_dilate, sum_const, card_univ, ZMod.card_units, nsmul_eq_mul]
    _ = ∑ z ∈ univ.map e, ‖fourierSum (hyper q c) z‖ ^ 4 :=
      (sum_map univ e (fun z => ‖fourierSum (hyper q c) z‖ ^ 4)).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => by positivity

/-- The orbit bound under exactly the two combinatorial inputs; the sharpened RHS is
`3 q² (q-1)`. -/
theorem hyper_fourth_le_of_counts (c : K) (hsize : (hyper q c).card = q - 1)
    (hdiff : ∀ d ≠ 0, diffCount (hyper q c) d ≤ 2) (w : P) (hw : w ≠ 0) :
    ‖fourierSum (hyper q c) w‖ ^ 4 ≤ 3 * (q : ℝ) ^ 2 * (q - 1 : ℕ) := by
  have hpos : 0 < q - 1 := Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
  have hpos' : (0 : ℝ) < (q - 1 : ℕ) := by exact_mod_cast hpos
  apply (mul_le_mul_iff_right₀ hpos').mp
  calc
    _ ≤ _ := hyper_orbit_fourth_le c w hw
    _ ≤ _ := fourierSum_fourth_moment_le _ hdiff
    _ = _ := by rw [hsize]; ring

/-- Uniform fourth-power bound for the actual hyperbola, with no counting hypotheses. -/
theorem hyper_fourth_le {c : K} (hc : c ≠ 0) (w : P) (hw : w ≠ 0) :
    ‖fourierSum (hyper q c) w‖ ^ 4 ≤ 3 * (q : ℝ) ^ 3 := by
  calc
    _ ≤ _ := hyper_fourth_le_of_counts c (hyper_card hc) (hyper_diffCount_le_two hc) w hw
    _ ≤ 3 * (q : ℝ) ^ 2 * q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.sub_le q 1
    _ = _ := by ring

/-- In particular the literal character sum satisfies the `6 q³` fourth-power bound. -/
theorem kloosterman_fourth_le {c : K} (hc : c ≠ 0) (u v : K) (huv : (u, v) ≠ 0) :
    ‖∑ x ∈ hyper q c, ZMod.stdAddChar (u * x.1 + v * x.2)‖ ^ 4 ≤ 6 * (q : ℝ) ^ 3 := by
  exact (hyper_fourth_le hc (u, v) huv).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 6) (by positivity))

/-- The explicit elementary `O(q^(3/4))` bound. Exponents on the RHS are real. -/
theorem kloosterman_norm_le {c : K} (hc : c ≠ 0) (u v : K) (huv : (u, v) ≠ 0) :
    ‖∑ x ∈ hyper q c, ZMod.stdAddChar (u * x.1 + v * x.2)‖ ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by
  change ‖fourierSum (hyper q c) (u, v)‖ ≤ _
  calc
    _ = (‖fourierSum (hyper q c) (u, v)‖ ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
      symm
      simpa only [one_div, Nat.cast_ofNat] using
        (Real.pow_rpow_inv_natCast (n := 4) (norm_nonneg (fourierSum (hyper q c) (u, v))) (by decide))
    _ ≤ (3 * (q : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (hyper_fourth_le hc (u, v) huv) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg q) 3]
      norm_num

/-- Single-variable Kloosterman sum, in exactly the same normalization as `fourierSum`. -/
theorem fourierSum_hyper_param {c : K} (hc : c ≠ 0) (u v : K) :
    fourierSum (hyper q c) (u, v) =
      ∑ a ∈ (univ : Finset K).erase 0, ZMod.stdAddChar (u * a + v * (c / a)) :=
  sum_hyper_param hc (klooPhase (u, v))

/-- At zero frequency there is no cancellation. -/
theorem fourierSum_hyper_zero {c : K} (hc : c ≠ 0) :
    fourierSum (hyper q c) 0 = (q - 1 : ℕ) := by
  simp [fourierSum, klooPhase, AddChar.map_zero_eq_one, hyper_card hc]

/-- On either punctured axis the coefficient is exactly `-1`. -/
theorem fourierSum_hyper_axes {c : K} (hc : c ≠ 0) {u : K} (hu : u ≠ 0) :
    fourierSum (hyper q c) (u, 0) = -1 ∧ fourierSum (hyper q c) (0, u) = -1 := by
  have h : fourierSum (hyper q c) (u, 0) = -1 := by
    rw [fourierSum_hyper_param hc]
    simp only [zero_mul, add_zero, sum_erase_eq_sub (mem_univ _), mul_zero, AddChar.map_zero_eq_one]
    have hs := AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar q)
    rw [if_neg hu] at hs
    simp only [mul_comm u, hs, Nat.cast_zero, zero_sub]
  refine ⟨h, Eq.trans ?_ h⟩
  have closed (x : P) (hx : x ∈ hyper q c) : x.swap ∈ hyper q c :=
    mem_hyper.mpr ((mul_comm _ _).trans (mem_hyper.mp hx))
  unfold fourierSum
  apply sum_nbij' Prod.swap Prod.swap closed closed (fun x _ => x.swap_swap) (fun x _ => x.swap_swap)
  intro x _; simp [klooPhase]

end Erdos970.Research.Sheet57
