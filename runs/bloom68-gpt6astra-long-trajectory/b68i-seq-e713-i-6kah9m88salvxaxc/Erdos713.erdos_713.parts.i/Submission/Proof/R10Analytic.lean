import Submission.Proof.ContextReciprocal

/-! All-mixture reciprocal minorant. The kink at three is NOT treated as
convex: integer Jensen uses nine adjacent affine lower supports. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
open Finset
open scoped BigOperators
namespace Density160
noncomputable section

def tau : ℝ := 1/10000
/-- Argument is the actual intersection size, not its shifted version. -/
def F (t : ℝ) : ℝ := min (1/t) ((1+3*tau)/t-tau)
def branch (A t u : ℝ) : ℝ := (A-t*u)/(1+u)

theorem main_identity (A t x y : ℝ) :
    (A-t*x*y)^2*(1+x^2)*(1+y^2) -
      (A-t*x^2)*(A-t*y^2)*(1+x*y)^2 =
        (A+t)*(A+t*x^2*y^2)*(x-y)^2 := by ring

theorem branch_product {A t x y : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    branch A t (x^2) * branch A t (y^2) ≤ (branch A t (x*y))^2 := by
  have hx1 : 0 < 1+x^2 := by positivity
  have hy1 : 0 < 1+y^2 := by positivity
  have hxy1 : 0 < 1+x*y := by positivity
  rw [branch, branch, branch, ← mul_div_mul_comm, div_pow]
  apply (div_le_div_iff₀ (mul_pos hx1 hy1) (sq_pos_of_pos hxy1)).mpr
  have hp : 0 ≤ (A+t)*(A+t*x^2*y^2)*(x-y)^2 := by positivity
  have hdiff : 0 ≤ (A-t*x*y)^2*(1+x^2)*(1+y^2) -
      (A-t*x^2)*(A-t*y^2)*(1+x*y)^2 := by
    rw [main_identity]
    exact hp
  simpa only [mul_assoc] using (sub_nonneg.mp hdiff)

theorem F_branch {u : ℝ} (hu : 0 ≤ u) :
    F (1+u) = min (branch 1 0 u) (branch (1+2*tau) tau u) := by
  unfold F branch
  have h : (1+u) ≠ 0 := by positivity
  congr 1
  · ring
  · field_simp; ring

theorem F_pos {t : ℝ} (ht : 1 ≤ t) (hT : t ≤ 10) : 0 < F t := by
  apply lt_min (div_pos (by norm_num) (by linarith))
  have hp : tau*t < 1+3*tau := by unfold tau; linarith
  have hd : tau < (1+3*tau)/t := (lt_div_iff₀ (by linarith)).mpr hp
  linarith

theorem F_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : F t ≤ F s := by
  have ht : 0 < t := hs.trans_le hst
  apply min_le_min
  · exact one_div_le_one_div_of_le hs hst
  · apply sub_le_sub_right
    apply div_le_div_of_nonneg_left _ hs hst
    unfold tau; norm_num

theorem F_integer (k : ℕ) (hk : 1 ≤ k) :
    F k = ActualContext.reciprocalKernel tau k := by
  have hkp : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  unfold F ActualContext.reciprocalKernel
  by_cases h3 : k ≤ 3
  · have hz : k-3 = 0 := Nat.sub_eq_zero_of_le h3
    have hc : (k : ℝ) ≤ 3 := by exact_mod_cast h3
    rw [hz, Nat.cast_zero, mul_zero, sub_zero, min_eq_left]
    have hp : tau * (k : ℝ) ≤ 3*tau := by unfold tau; linarith
    have hd : tau ≤ (3*tau)/(k : ℝ) := (le_div_iff₀ hkp).mpr hp
    rw [add_div]
    linarith
  · have h3k : 3 ≤ k := by omega
    rw [Nat.cast_sub h3k, Nat.cast_ofNat]
    have he : (1 - tau*((k : ℝ)-3))/(k : ℝ) = (1+3*tau)/(k : ℝ)-tau := by
      field_simp; ring
    rw [he, min_eq_right]
    have hc : (3 : ℝ) ≤ k := by exact_mod_cast h3k
    have hp : 3*tau ≤ tau*(k : ℝ) := by unfold tau; linarith
    have hd : (3*tau)/(k : ℝ) ≤ tau := (div_le_iff₀ hkp).mpr (by nlinarith)
    rw [add_div]
    linarith

theorem F_geometric_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : x^2 ≤ 9) (hY : y^2 ≤ 9) :
    F (1+x^2)*F (1+y^2) ≤ (F (1+x*y))^2 := by
  have hxy : x*y ≤ 9 := by nlinarith [sq_nonneg (x-y)]
  have hx0 := F_pos (t := 1+x^2) (by nlinarith [sq_nonneg x]) (by linarith)
  have hy0 := F_pos (t := 1+y^2) (by nlinarith [sq_nonneg y]) (by linarith)
  rw [F_branch (mul_nonneg hx hy)]
  have hb (A t : ℝ) (ha : 0 ≤ A) (ht : 0 ≤ t)
      (hbx : F (1+x^2) ≤ branch A t (x^2))
      (hby : F (1+y^2) ≤ branch A t (y^2)) :
      F (1+x^2)*F (1+y^2) ≤ (branch A t (x*y))^2 :=
    (mul_le_mul hbx hby hy0.le (hx0.le.trans hbx)).trans (branch_product ha ht hx hy)
  have hfirst := hb 1 0 (by norm_num) (by norm_num)
    (by rw [F_branch (sq_nonneg x)]; exact min_le_left _ _)
    (by rw [F_branch (sq_nonneg y)]; exact min_le_left _ _)
  have hsecond := hb (1+2*tau) tau (by unfold tau; norm_num) (by unfold tau; norm_num)
    (by rw [F_branch (sq_nonneg x)]; exact min_le_right _ _)
    (by rw [F_branch (sq_nonneg y)]; exact min_le_right _ _)
  rcases le_total (branch 1 0 (x*y)) (branch (1+2*tau) tau (x*y)) with h | h
  · simpa [min_eq_left h] using hfirst
  · simpa [min_eq_right h] using hsecond

theorem F_geometric {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : a ≤ 9) (hB : b ≤ 9) :
    Real.sqrt (3*F (1+a)) * Real.sqrt (3*F (1+b)) ≤
      3*F (1+Real.sqrt a*Real.sqrt b) := by
  have hx := Real.sqrt_nonneg a
  have hy := Real.sqrt_nonneg b
  have hx2 := Real.sq_sqrt ha
  have hy2 := Real.sq_sqrt hb
  have hp := F_geometric_sq hx hy (by rwa [hx2]) (by rwa [hy2])
  rw [hx2, hy2] at hp
  have hxy : Real.sqrt a*Real.sqrt b ≤ 9 := by nlinarith [sq_nonneg (Real.sqrt a-Real.sqrt b)]
  have hfp := F_pos (t := 1+Real.sqrt a*Real.sqrt b) (by nlinarith [mul_nonneg hx hy]) (by linarith)
  have hfa := F_pos (t := 1+a) (by linarith) (by linarith)
  have hfb := F_pos (t := 1+b) (by linarith) (by linarith)
  have hsa := Real.sq_sqrt (by positivity : 0 ≤ 3*F (1+a))
  have hsb := Real.sq_sqrt (by positivity : 0 ≤ 3*F (1+b))
  have he : (Real.sqrt (3*F (1+a))*Real.sqrt (3*F (1+b)))^2 =
      9*(F (1+a)*F (1+b)) := by rw [mul_pow, hsa, hsb]; ring
  nlinarith [Real.sqrt_nonneg (3*F (1+a)), Real.sqrt_nonneg (3*F (1+b))]

end
end Density160
