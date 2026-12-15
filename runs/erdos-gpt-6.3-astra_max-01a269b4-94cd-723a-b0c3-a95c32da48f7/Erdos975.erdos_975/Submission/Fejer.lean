import Mathlib

/-!
# Trigonometric tests on an interval of length `k`

The unnormalized Fejér kernel is bounded off the endpoints independently
of its order `R`, and has integral `k * R`. Its symmetric differences have
zero constant coefficient and all their other cosine coefficients are
nonnegative.
-/

noncomputable section
open Finset Real

namespace Erdos975

/-- `j` indexes the `(j+1)`st cosine, so every `tone` is nonconstant. -/
def tone (k : ℝ) (j : ℕ) (x : ℝ) := cos ((↑(j+1) * (2*π) / k) * x)

/-- A triangular array of cosine terms. -/
def comb (k : ℝ) (R : ℕ) (b : ℝ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ l ∈ range R, (b + ∑ j ∈ range l, a j * tone k j x)

variable {k x : ℝ}

lemma tone_sym (hk : 0 < k) (j : ℕ) (t : ℝ) : tone k j (k-t) = tone k j t := by
  rw [tone,tone,mul_sub,div_mul_cancel₀ _ hk.ne',cos_nat_mul_two_pi_sub]

lemma integral_tone (hk : 0 < k) (j : ℕ) : (∫ t in (0:ℝ)..k, tone k j t) = 0 := by
  have h : sin (↑(j+1) * (2*π)) = 0 := by
    simpa using sin_sub_nat_mul_two_pi 0 (j+1)
  unfold tone
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity),integral_cos,
    div_mul_cancel₀ _ hk.ne',mul_zero,sin_zero,h,sub_zero,smul_zero]

lemma comb_sym (hk : 0 < k) (R : ℕ) (b : ℝ) (a : ℕ → ℝ) (t : ℝ) :
    comb k R b a (k-t) = comb k R b a t := by simp only [comb,tone_sym hk]

lemma comb_smooth (k : ℝ) (R : ℕ) (b : ℝ) (a : ℕ → ℝ) : ContDiff ℝ 1 (comb k R b a) := by
  unfold comb tone
  fun_prop

lemma integral_comb (hk : 0 < k) (R : ℕ) (b : ℝ) (a : ℕ → ℝ) :
    (∫ t in (0:ℝ)..k, comb k R b a t) = R * (k * b) := by
  have h₁ (j : ℕ) : Continuous (fun t => a j * tone k j t) := by unfold tone; fun_prop
  have h₂ (l : ℕ) : Continuous (fun t => ∑ j ∈ range l, a j * tone k j t) := by
    exact continuous_finsetSum _ (fun j _ => h₁ j)
  unfold comb
  have h₃ (l : ℕ) : Continuous (fun t => b + ∑ j ∈ range l, a j * tone k j t) := continuous_const.add (h₂ l)
  rw [intervalIntegral.integral_finsetSum (fun l _ => (h₃ l).intervalIntegrable ..)]
  calc
    _ = ∑ _l ∈ range R, k*b := by
      refine sum_congr rfl fun l _ => ?_
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..)
        ((h₂ l).intervalIntegrable ..),intervalIntegral.integral_const,
        intervalIntegral.integral_finsetSum (fun j _ => (h₁ j).intervalIntegrable ..)]
      simp only [sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul, integral_tone hk,
        mul_zero,sum_const_zero,add_zero]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

private lemma dirichlet_telescope (k t : ℝ) (l : ℕ) :
    (1 - cos (2*π/k*t)) * (1 + ∑ j ∈ range l, 2 * tone k j t) =
        cos (↑l * (2*π/k*t)) - cos (↑(l+1) * (2*π/k*t)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    let θ := 2*π/k*t
    let y := (↑(l+1) : ℝ) * θ
    have htone : tone k l t = cos y := by unfold tone y θ; ring_nf
    have h₁ : y - θ = (l:ℝ) * θ := by unfold y; push_cast; ring
    have h₂ : y + θ = (↑(l+1+1) : ℝ) * θ := by unfold y; push_cast; ring
    have he : cos (y+θ) + cos (y-θ) = 2 * cos y * cos θ := by
      rw [cos_add,cos_sub]; ring
    rw [h₂,h₁] at he
    rw [sum_range_succ,htone,← add_assoc,mul_add,ih]
    unfold y θ at *
    linarith

lemma fejer_identity (k : ℝ) (R : ℕ) (x : ℝ) :
    (1 - cos (2*π/k*x)) * comb k R 1 (fun _ => 2) x = 1 - cos (R * (2*π/k*x)) := by
  rw [comb,mul_sum]
  simp_rw [dirichlet_telescope]
  simpa using sum_range_sub' (fun l : ℕ => cos (l * (2*π/k*x))) R

private lemma one_sub_cos_pos (hk : 3 ≤ k) : 0 < 1 - cos (2*π/k*(1/4)) := by
  have hk' : 0 < k := by linarith
  have h : 2*π/k*(1/4) ≤ π := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hk']; nlinarith [pi_pos]
  apply sub_pos.mpr
  simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h (by positivity)

private lemma cos_upper (hk : 3 ≤ k) (hx : x ∈ Set.Icc (1/4:ℝ) (k-1/4)) :
    cos (2*π/k*x) ≤ cos (2*π/k*(1/4)) := by
  have hk' : 0 < k := by linarith
  have hp := pi_pos
  have h : 2*π/k*x ≤ π ∨ π ≤ 2*π/k*x := le_total ..
  rcases h with h|h
  · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) h
      (mul_le_mul_of_nonneg_left hx.1 (by positivity))
  · rw [← cos_two_pi_sub (2*π/k*x)]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    have hm := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 2*π/k by positivity)
    rwa [mul_sub,div_mul_cancel₀ _ hk'.ne',le_sub_comm] at hm

/-- A uniform bound off the two endpoints. -/
lemma fejer_bound (hk : 3 ≤ k) : ∃ M > (0:ℝ), ∀ R : ℕ,
    ∀ x ∈ Set.Icc (1/4:ℝ) (k-1/4), |comb k R 1 (fun _ => 2) x| ≤ M := by
  have h₁ := one_sub_cos_pos hk
  refine ⟨2/(1-cos (2*π/k*(1/4))),by positivity,?_⟩
  intro R x hx
  rw [le_div_iff₀ h₁,mul_comm]
  have h₂ := sub_le_sub_left (cos_upper hk hx) 1
  refine (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (h₁.le.trans h₂),← abs_mul,fejer_identity]
  exact (abs_sub _ _).trans (by linarith [abs_cos_le_one (R * (2*π/k*x)),abs_one (α := ℝ)])

def coneWeight (k s : ℝ) (j : ℕ) := 4 * (1 - tone k j s)

lemma coneWeight_nonneg (k s : ℝ) (j : ℕ) : 0 ≤ coneWeight k s j :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))

lemma exists_coneWeight (hk : 3 ≤ k) (j : ℕ) :
    ∃ s ∈ Set.Icc (0:ℝ) (1/4), 0 < coneWeight k s j := by
  have hj : (1:ℝ) ≤ ↑(j+1) := by exact_mod_cast (show 1 ≤ j+1 by omega)
  refine ⟨(1/4)/(↑(j+1):ℝ),⟨by positivity,div_le_self (by norm_num) hj⟩,?_⟩
  rw [coneWeight,tone, show ((↑(j+1):ℝ) * (2*π) / k) * (1/4 / (↑(j+1):ℝ)) =
    2*π/k*(1/4) by have hk' : 0 < k := by linarith
                   field_simp]
  exact mul_pos (by norm_num) (one_sub_cos_pos hk)

lemma cone_identity (k s : ℝ) (R : ℕ) (x : ℝ) :
    comb k R 0 (coneWeight k s) x = 2 * comb k R 1 (fun _ => 2) x -
      comb k R 1 (fun _ => 2) (x+s) - comb k R 1 (fun _ => 2) (x-s) := by
  unfold comb
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  have he : (∑ j ∈ range l, coneWeight k s j * tone k j x) =
      2 * (∑ j ∈ range l, 2 * tone k j x) - (∑ j ∈ range l, 2 * tone k j (x+s)) -
        (∑ j ∈ range l, 2 * tone k j (x-s)) := by
    rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold coneWeight tone
    rw [mul_add _ x s,mul_sub _ x s,cos_add,cos_sub]; ring
  rw [he]; ring

lemma cone_bound (hk : 3 ≤ k) : ∃ M > (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) (1/4), ∀ R : ℕ,
    ∀ x ∈ Set.Icc (1/2:ℝ) (k-1/2), |comb k R 0 (coneWeight k s) x| ≤ M := by
  obtain ⟨M,hM,h⟩ := fejer_bound hk
  refine ⟨4*M,by positivity,?_⟩
  rintro s ⟨hs,hs'⟩ R x ⟨hx,hx'⟩
  have h₁ := abs_le.mp (h R x ⟨by linarith,by linarith⟩)
  have h₂ := abs_le.mp (h R (x+s) ⟨by linarith,by linarith⟩)
  have h₃ := abs_le.mp (h R (x-s) ⟨by linarith,by linarith⟩)
  rw [cone_identity,abs_le]; constructor <;> linarith

end Erdos975
