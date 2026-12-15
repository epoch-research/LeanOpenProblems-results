import Submission.PNDef

/-!
# Removing a possible pole in the zero-free region

Use the same regularization for all characters: `H = D * F + pole`, where `D`
is `s-1` for the principal character and `1` otherwise. Both the derivative
bound and the cost of moving a short distance are proportional to the weight
`1 + ‖D s‖`. We will prove a lower bound with that same weight, so even for
the principal character no power depending on the height parameter is lost.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN.Zero
open Complex DirichletCharacter Filter Topology

variable {T : ℝ} {k : ℕ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma inv_antitone (hT : 1 ≤ T) {m n : ℕ} (hmn : m ≤ n) :
    1/T^n ≤ 1/T^m :=
  one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le hT) _) (pow_le_pow_right₀ hT hmn)

lemma double_div (hT : 2 ≤ T) (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    a / T^(n+1) + a / T^(n+1) ≤ a / T^n := by
  have hT₀ : 0 < T := by linarith
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hT (by positivity)).trans_eq ?_
  rw [pow_succ', ← mul_div_assoc, mul_div_mul_left _ _ hT₀.ne']

/-- Room also for the doubled ordinate in the trigonometric inequality. -/
def box (T : ℝ) (k : ℕ) : Set ℂ :=
  {s | |s.re-1| ≤ 1/T ∧ |s.im| ≤ T^(k+1)}

lemma box_convex : Convex ℝ (box T k) := by
  have he : box T k = (reLm ⁻¹' Set.Icc (-(1/T)+1) (1/T+1)) ∩
      (imLm ⁻¹' Set.Icc (-(T^(k+1))) (T^(k+1))) := by
    ext s
    simp only [box, Set.mem_ofPred_eq, abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    rfl
  rw [he]
  exact ((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage imLm)

lemma box_pos (hT : 3 ≤ T) {s : ℂ} (hs : s ∈ box T k) : 0 < s.re := by
  have hT₀ : 0 < T := by linarith
  have h := (div_lt_one hT₀).mpr (show (1:ℝ) < T by linarith)
  linarith [(abs_le.mp hs.1).1]

lemma band_box (hT : 1 ≤ T) {s : ℂ} (hs : s ∈ band T k) : s ∈ box T k := by
  constructor
  · simpa using hs.1.trans (inv_antitone hT (show 1 ≤ 100 by decide))
  · exact hs.2.trans (pow_le_pow_right₀ hT (Nat.le_succ _))

def D (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ := if χ = 1 then s-1 else 1

def weight (χ : DirichletCharacter ℂ q) (s : ℂ) : ℝ := 1 + ‖D χ s‖

lemma weight_ge (χ : DirichletCharacter ℂ q) (s : ℂ) : 1 ≤ weight χ s :=
  le_add_of_nonneg_right (norm_nonneg _)

lemma D_sub_le (χ : DirichletCharacter ℂ q) (z s : ℂ) : ‖D χ z - D χ s‖ ≤ ‖z - s‖ := by
  unfold D
  split
  · rw [sub_sub_sub_cancel_right]
  · simp

lemma D_deriv (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ∃ d : ℂ, ‖d‖ ≤ 1 ∧ HasDerivAt (D χ) d s := by
  unfold D
  by_cases h : χ = 1
  · simp only [if_pos h]
    exact ⟨1, norm_one.le, (hasDerivAt_id' s).sub_const 1⟩
  · simp only [if_neg h]
    exact ⟨0, by simp, hasDerivAt_const s _⟩

/-- The data provided by `RegBound` at parameter `k+1`. -/
structure Regular (T : ℝ) (k : ℕ) (χ : DirichletCharacter ℂ q) where
  F : ℂ → ℂ
  eq : ∀ s : ℂ, 0 < s.re → s ≠ 1 → χ.LFunction s = F s + pole χ / (s-1)
  diff : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ F s
  small : ∀ s ∈ box T k, ‖F s‖ ≤ T^4 ∧ ‖deriv F s‖ ≤ T^4

namespace Regular
variable (r : Regular T k χ)

def H (s : ℂ) := D χ s * r.F s + pole χ

lemma H_eq {s : ℂ} (hs : 0 < s.re) (hn : s ≠ 1) : r.H s = D χ s * χ.LFunction s := by
  rw [r.eq s hs hn, H, mul_add]
  by_cases h : χ = 1
  · rw [D, if_pos h, mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]
  · simp [pole, h]

lemma H_eq_right (s : ℂ) (hs : 1 < s.re) :
    r.H s = if χ = 1 then (s-1) * χ.LFunction s else χ.LFunction s := by
  have hn : s ≠ 1 := by rintro rfl; simp at hs
  rw [r.H_eq (zero_lt_one.trans hs) hn, D]
  split <;> simp

lemma H_diff (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ r.H s := by
  obtain ⟨_, _, hd⟩ := D_deriv χ s
  exact (hd.differentiableAt.mul (r.diff s hs)).add_const _

lemma H_deriv_le (hT : 3 ≤ T) {s : ℂ} (hs : s ∈ box T k) :
    ‖deriv r.H s‖ ≤ weight χ s * T^4 := by
  obtain ⟨d, hd, hd'⟩ := D_deriv χ s
  obtain ⟨hf, hf'⟩ := r.small s hs
  have h : HasDerivAt r.H (d * r.F s + D χ s * deriv r.F s) s :=
    (hd'.mul (r.diff s (box_pos hT hs)).hasDerivAt).add_const _
  rw [h.deriv, weight, add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  gcongr

/-- The short shift from a point `z` with a known lower bound to the desired
`s` costs at most the derivative scale at `s` times the length of the shift. -/
lemma H_sub_le (hT : 3 ≤ T) {s z : ℂ} (hs : s ∈ box T k) (hz : z ∈ box T k) :
    ‖r.H z - r.H s‖ ≤ weight χ s * T^4 * ‖z - s‖ := by
  have hF : ‖r.F z - r.F s‖ ≤ T^4 * ‖z - s‖ :=
    box_convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ r.diff w (box_pos hT hw)) (fun w hw ↦ (r.small w hw).2) hs hz
  have he : r.H z - r.H s = (D χ z - D χ s) * r.F z + D χ s * (r.F z - r.F s) := by
    unfold H
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖z - s‖ * T^4 + ‖D χ s‖ * (T^4 * ‖z - s‖) :=
      add_le_add (mul_le_mul (D_sub_le χ z s) (r.small z hz).1 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
    _ = _ := by unfold weight; ring

/-- Transfer a lower bound with one spare power after paying for the derivative. -/
lemma transfer (hT : 3 ≤ T) {s z : ℂ} (hs : s ∈ box T k) (hz : z ∈ box T k)
    {n : ℕ} (hn : n+1 ≤ 100) (hd : ‖z-s‖ ≤ 1/T^(n+1+4))
    (hl : weight χ s / T^n ≤ ‖r.H z‖) : weight χ s / T^100 ≤ ‖r.H s‖ := by
  have hT₀ : 0 < T := by linarith
  have hT₁ : 1 ≤ T := by linarith
  have hw := zero_le_one.trans (weight_ge χ s)
  have he : ‖r.H z - r.H s‖ ≤ weight χ s / T^(n+1) := by
    refine (r.H_sub_le hT hs hz).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
    rw [mul_one_div, pow_add T (n+1) 4, mul_div_mul_right _ _ (by positivity)]
  have h₁ : weight χ s / T^100 ≤ weight χ s / T^(n+1) :=
    div_le_div_of_nonneg_left hw (by positivity) (pow_le_pow_right₀ hT₁ hn)
  have h₂ := (add_le_add h₁ he).trans (double_div (by linarith : 2 ≤ T) n hw)
  have h₃ := norm_le_norm_sub_add (r.H z) (r.H s)
  exact le_of_add_le_add_right ((h₂.trans hl).trans (h₃.trans_eq (add_comm ..)))

lemma bounds (hT : 3 ≤ T) {s : ℂ} (hs : s ∈ box T k) (hl : weight χ s / T^100 ≤ ‖r.H s‖) :
    1/T^100 ≤ ‖r.H s‖ ∧ ‖deriv r.H s / r.H s‖ ≤ T^150 := by
  have hT₀ : 0 < T := by linarith
  have hw := zero_lt_one.trans_le (weight_ge χ s)
  refine ⟨(div_le_div_of_nonneg_right (weight_ge χ s) (by positivity)).trans hl, ?_⟩
  rw [norm_div]
  refine (div_le_div₀ (by positivity) (r.H_deriv_le hT hs) (by positivity) hl).trans ?_
  rw [div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ hw.ne', ← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by decide)

end Regular
end E970.PN.Zero
