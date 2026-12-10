import Submission.Proof.R10Analytic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
open Finset
namespace Density160
noncomputable section

/-- The adjacent affine supports; these are NOT global lower supports at real
arguments. They are lower at the ten integer arguments and upper on their own
unit interval. That distinction handles the nonconvex kink at three. -/
def line (i : Fin 9) (t : ℝ) : ℝ :=
  F (i.val+1) + (t-(i.val+1))*(F (i.val+2)-F (i.val+1))

theorem integer_line_lower (i : Fin 9) (j : Fin 10) :
    line i (j.val+1) ≤ F (j.val+1) := by
  fin_cases i <;> fin_cases j <;> norm_num [line,F,tau]

theorem integer_line_lower_nat (i : Fin 9) (j : ℕ) (hj : 1 ≤ j) (hJ : j ≤ 10) :
    line i j ≤ F j := by
  have h := integer_line_lower i (⟨j-1,by omega⟩ : Fin 10)
  have he : (↑(j-1) : ℝ)+1 = j := by rw [Nat.cast_sub hj]; norm_num
  simpa only [he] using h

theorem reciprocal_chord (a c d t : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (hlt : a ≤ t) (hgt : t ≤ a+1) :
    c/t-d ≤ (c/a-d)+(t-a)*((c/(a+1)-d)-(c/a-d)) := by
  have ht : 0 < t := ha.trans_le hlt
  have ha1 : 0 < a+1 := by linarith
  have hden : 0 < a*(a+1)*t := by positivity
  have hid : (((c/a-d)+(t-a)*((c/(a+1)-d)-(c/a-d))) - (c/t-d))*(a*(a+1)*t) =
      c*(t-a)*(a+1-t) := by
    field_simp
    <;> ring
  have hnon : 0 ≤ c*(t-a)*(a+1-t) := by positivity
  have hd : 0 ≤ ((c/a-d)+(t-a)*((c/(a+1)-d)-(c/a-d))) - (c/t-d) := by
    apply (mul_nonneg_iff_of_pos_right hden).mp
    rw [hid]
    exact hnon
  linarith

theorem F_le_own_line (i : Fin 9) (t : ℝ)
    (hl : (i.val : ℝ)+1 ≤ t) (hu : t ≤ (i.val : ℝ)+2) : F t ≤ line i t := by
  have ha : 0 < (i.val : ℝ)+1 := by positivity
  by_cases hi : i.val < 2
  · have hh := reciprocal_chord ((i.val : ℝ)+1) 1 0 t ha (by norm_num) hl (by linarith)
    have hm : F t ≤ 1/t := min_le_left _ _
    apply hm.trans
    fin_cases i <;> try { exfalso; omega }
    all_goals norm_num [line,F,tau] at hh ⊢
    all_goals linarith
  · have hh := reciprocal_chord ((i.val : ℝ)+1) (1+3*tau) tau t ha (by unfold tau; norm_num) hl (by linarith)
    have hm : F t ≤ (1+3*tau)/t-tau := min_le_right _ _
    apply hm.trans
    fin_cases i <;> try { exfalso; omega }
    all_goals norm_num [line,F,tau] at hh ⊢
    all_goals linarith

theorem adjacent_interval (t : ℝ) (h1 : 1 ≤ t) (h10 : t ≤ 10) :
    ∃ i : Fin 9, (i.val : ℝ)+1 ≤ t ∧ t ≤ (i.val : ℝ)+2 := by
  by_cases h2 : t ≤ 2
  · exact ⟨0,by norm_num; exact ⟨h1,h2⟩⟩
  by_cases h3 : t ≤ 3
  · exact ⟨1,by norm_num; constructor <;> linarith⟩
  by_cases h4 : t ≤ 4
  · exact ⟨2,by norm_num; constructor <;> linarith⟩
  by_cases h5 : t ≤ 5
  · exact ⟨3,by norm_num; constructor <;> linarith⟩
  by_cases h6 : t ≤ 6
  · exact ⟨4,by norm_num; constructor <;> linarith⟩
  by_cases h7 : t ≤ 7
  · exact ⟨5,by norm_num; constructor <;> linarith⟩
  by_cases h8 : t ≤ 8
  · exact ⟨6,by norm_num; constructor <;> linarith⟩
  by_cases h9 : t ≤ 9
  · exact ⟨7,by norm_num; constructor <;> linarith⟩
  exact ⟨8,by norm_num; constructor <;> linarith⟩

theorem affine_average {ι : Type*} (T : Finset ι) (w k : ι → ℝ)
    (hs : ∑ i ∈ T, w i = 1) (a b c : ℝ) :
    (∑ i ∈ T, w i*(a+(k i-b)*c)) = a+((∑ i ∈ T, w i*k i)-b)*c := by
  have he (i : ι) : w i*(a+(k i-b)*c) = w i*a + (w i*k i)*c - w i*(b*c) := by ring
  simp_rw [he,sum_sub_distrib,sum_add_distrib,← sum_mul,hs]
  ring

/-- Integer Jensen, valid for arbitrarily many draws with arbitrary nonnegative
weights. No assertion of global convexity of F is made or needed. -/
theorem integer_jensen {ι : Type*} (T : Finset ι) (w : ι → ℝ) (k : ι → ℕ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hs : ∑ i ∈ T, w i = 1)
    (hk : ∀ i ∈ T, 1 ≤ k i ∧ k i ≤ 10) :
    F (∑ i ∈ T, w i*(k i : ℝ)) ≤ ∑ i ∈ T, w i*F (k i) := by
  have hlo : 1 ≤ ∑ i ∈ T, w i*(k i : ℝ) := by
    rw [← hs]
    apply sum_le_sum
    intro i hi
    have hn : (1 : ℝ) ≤ k i := by exact_mod_cast (hk i hi).1
    nlinarith [hw i hi]
  have hhi : (∑ i ∈ T, w i*(k i : ℝ)) ≤ 10 := by
    calc
      _ ≤ ∑ i ∈ T, w i*10 := by
        apply sum_le_sum; intro i hi
        have hn : (k i : ℝ) ≤ 10 := by exact_mod_cast (hk i hi).2
        exact mul_le_mul_of_nonneg_left hn (hw i hi)
      _ = 10 := by rw [← sum_mul,hs]; ring
  obtain ⟨j,hjl,hju⟩ := adjacent_interval _ hlo hhi
  calc
    _ ≤ line j (∑ i ∈ T, w i*(k i : ℝ)) := F_le_own_line j _ hjl hju
    _ = ∑ i ∈ T, w i * line j (k i) := (affine_average T w (fun i => (k i : ℝ)) hs
      (F (j.val+1)) (j.val+1) (F (j.val+2)-F (j.val+1))).symm
    _ ≤ _ := by
      apply sum_le_sum; intro i hi
      exact mul_le_mul_of_nonneg_left (integer_line_lower_nat j (k i) (hk i hi).1 (hk i hi).2) (hw i hi)

end
end Density160
