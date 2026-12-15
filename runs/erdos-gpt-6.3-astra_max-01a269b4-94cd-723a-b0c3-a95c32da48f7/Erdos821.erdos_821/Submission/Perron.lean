import Submission.Approx
import Submission.LowHigh

/-! A finite Perron estimate from uniform logarithmic twists. -/
noncomputable section
namespace E821
open Finset Real

/-- Move both endpoints slightly to the left of their integer samples. -/
private lemma perron_cut (R a b : ℕ) (hr : 10 ≤ R) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ R+1) :
    ∃ C : ℤ → ℂ, (∀ m, ‖C m‖ ≤ 4/(1+|(m:ℝ)|)) ∧ ∀ u ∈ Icc 1 R,
      ‖(∑ m ∈ modes (R^12), C m * e ((m:ℝ)/(8*R) * log u)) -
        (if u ∈ Ico a b then 1 else 0)‖ ≤ 1/(2*(R:ℝ)) := by
  have hR : (10:ℝ) ≤ R := by exact_mod_cast hr
  have hpos : 0 < R := by omega
  let ρ := 1 / (R:ℝ)^4
  let x (k : ℕ) := log k / (8*R)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hs : ρ ≤ 1/10 := one_div_le_one_div_of_le (by norm_num)
    (hR.trans (le_self_pow₀ (by linarith : (1:ℝ) ≤ R) (by decide)))
  have bounds (k : ℕ) (hk : 1 ≤ k) (hkR : k ≤ R+1) : 0 ≤ x k ∧ x k ≤ 1/3 := by
    have kl : (1:ℝ) ≤ k := by exact_mod_cast hk
    have ku : (k:ℝ) ≤ R+1 := by exact_mod_cast hkR
    exact ⟨div_nonneg (log_nonneg kl) (by positivity), (div_le_iff₀ (by positivity)).mpr
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < k by linarith)])⟩
  have mono (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : x i ≤ x j :=
    div_le_div_of_nonneg_right (log_le_log (by positivity) (by exact_mod_cast hij)) (by positivity)
  have gap (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ R+1) : 2*ρ ≤ x j - x i := by
    have hjp : 0 < j := by omega
    have l := log_le_sub_one_of_pos (show 0 < (i:ℝ)/j by positivity)
    rw [log_div (by positivity) (by positivity)] at l
    have q : (i:ℝ)/j + 1/j ≤ 1 := by
      rw [← add_div, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast Nat.succ_le_of_lt hij
    have d : 2*ρ ≤ 1 / ((R:ℝ)+1) / (8*R) := by
      unfold ρ
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg (R:ℝ))]
    unfold x
    rw [← sub_div]
    refine d.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    refine (one_div_le_one_div_of_le (by positivity)
      (show (j:ℝ) ≤ R+1 by exact_mod_cast hj)).trans ?_
    linarith only [l,q]
  have hl := (bounds a ha (hab.trans hb)).1
  have hu := (bounds b (ha.trans hab) hb).2
  obtain ⟨C, -, hc, he⟩ := fourier_approx (x a - ρ) (x b - ρ) ρ (by linarith)
    (sub_le_sub (mono a b ha hab) le_rfl) (by linarith) hp hs (R^12)
    (le_trans (by omega : 2 ≤ R) (Nat.le_self_pow (by decide) _))
  refine ⟨C, hc, fun u h => ?_⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  obtain ⟨h3,h4⟩ := bounds u h1 (by omega)
  have cmp (k : ℕ) (hk : 1 ≤ k) (hkR : k ≤ R+1) :
      ρ ≤ |x u - (x k - ρ)| ∧ (x k - ρ ≤ x u ↔ k ≤ u) ∧ (x u ≤ x k - ρ ↔ u < k) := by
    rcases lt_or_ge u k with lt|le
    · have hg := gap u k h1 lt hkR
      have ht : x u < x k - ρ := by linarith
      exact ⟨le_abs.mpr (.inr (by linarith)), iff_of_false ht.not_ge lt.not_ge,
        iff_of_true ht.le lt⟩
    · have hg := mono k u hk le
      have ht : x k - ρ < x u := by linarith
      exact ⟨le_abs.mpr (.inl (by linarith)), iff_of_true ht.le le,
        iff_of_false ht.not_ge le.not_gt⟩
  obtain ⟨da,ca,-⟩ := cmp a ha (hab.trans hb)
  obtain ⟨db,-,cb⟩ := cmp b (ha.trans hab) hb
  have hcut := he (x u) (by linarith) h4 da db
  simp only [ca, cb] at hcut
  have err : 10 / (((R^12:ℕ):ℝ)*ρ^2) ≤ 1/(2*(R:ℝ)) := by
    unfold ρ
    rw [Nat.cast_pow]
    field_simp
    linarith [pow_le_pow_left₀ (by norm_num) hR 3]
  simpa only [modes, x, div_mul_eq_mul_div, ← mul_div_assoc, mem_Ico] using hcut.trans err

/-- The common approximation error is absorbed by applying the estimate to singletons. -/
private lemma perron_weighted (R : ℕ) (hr : 10 ≤ R) (g : ℕ → ℂ) (M : ℝ) (hm : 0 ≤ M)
    (h : ∀ τ : ℝ, ‖∑ u ∈ Icc 1 R, e (τ * log u) * g u‖ ≤ M) :
    ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ R+1 →
      ‖∑ u ∈ Ico a b, g u‖ ≤ 384 * (1+log R) * M := by
  have hpos : 0 < R := by omega
  let T := ∑ u ∈ Icc 1 R, ‖g u‖
  let A := 192 * (1+log R) * M
  have est (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ R+1) :
      ‖∑ u ∈ Ico a b, g u‖ ≤ 1/(2*(R:ℝ))*T + A := by
    obtain ⟨C,hC,hcut⟩ := perron_cut R a b hr ha hab hb
    let P (u : ℕ) := ∑ m ∈ modes (R^12), C m * e ((m:ℝ)/(8*R) * log u)
    have main : ‖∑ u ∈ Icc 1 R, P u * g u‖ ≤ A := by
      simp only [P, sum_mul, mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum]
      calc
        _ ≤ ∑ m ∈ modes (R^12), 4 * (1+|(m:ℝ)|)⁻¹ * M := by
          refine norm_sum_le_of_le _ fun m _ => ?_
          rw [norm_mul]
          exact mul_le_mul (by simpa only [div_eq_mul_inv] using hC m) (h _)
            (norm_nonneg _) (by positivity)
        _ ≤ A := by
          rw [← sum_mul, ← mul_sum]
          refine mul_le_mul_of_nonneg_right ?_ hm
          have hi := mode_harm (R^12) (Nat.one_le_iff_ne_zero.mpr (by positivity))
          rw [Nat.cast_pow, log_pow] at hi
          push_cast at hi
          linarith only [hi, log_nonneg (show (1:ℝ) ≤ R by exact_mod_cast hpos)]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ main)
    have eq : (Icc 1 R).filter (· ∈ Ico a b) = Ico a b := by
      ext u; simp only [mem_filter, mem_Icc, mem_Ico]; omega
    have rep : (∑ u ∈ Ico a b, g u) = ∑ u ∈ Icc 1 R,
        (if u ∈ Ico a b then (1:ℂ) else 0) * g u := by
      simp only [ite_mul, one_mul, zero_mul, ← sum_filter, eq]
    unfold T
    rw [norm_sub_rev, rep, ← sum_sub_distrib, mul_sum]
    refine norm_sum_le_of_le _ fun u hu => ?_
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hcut u hu) (norm_nonneg _)
  have all : T ≤ T/2 + R*A := by
    calc
      _ ≤ ∑ _u ∈ Icc 1 R, (1/(2*(R:ℝ))*T + A) := by
        refine sum_le_sum fun u hu => ?_
        obtain ⟨hl,hu⟩ := mem_Icc.mp hu
        simpa only [Nat.Ico_succ_singleton, sum_singleton] using
          est u (u+1) hl (by omega) (by omega)
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
        field_simp
  have small : 1/(2*(R:ℝ))*T ≤ A := by field_simp; linarith
  intro a b ha hab hb
  exact (est a b ha hab hb).trans ((add_le_add small (le_refl A)).trans_eq (by unfold A; ring))

/-- Remove the factor `1/u` by writing `u` as the number of indices `i < u`. -/
theorem perron (R a b : ℕ) (hr : 10 ≤ R) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (F : ℕ → ℂ) (M : ℝ) (hm : 0 ≤ M)
    (h : ∀ τ : ℝ, ‖∑ u ∈ Icc 1 R, ((u:ℂ)⁻¹ * e (τ * Real.log u)) * F u‖ ≤ M) :
    ‖∑ u ∈ Ico a b, F u‖ ≤ 10000 * (1+Real.log R) * b * M := by
  let g (u : ℕ) := (u:ℂ)⁻¹ * F u
  have hg (τ : ℝ) : ‖∑ u ∈ Icc 1 R, e (τ * log u) * g u‖ ≤ M := by
    refine le_trans (le_of_eq ?_) (h τ)
    congr 1
    refine sum_congr rfl fun u _ => ?_
    unfold g
    ring
  have rep : (∑ u ∈ Ico a b, F u) = ∑ i ∈ range b, ∑ u ∈ Ico (max a (i+1)) b, g u := by
    have eq (i : ℕ) : Ico (max a (i+1)) b = (Ico a b).filter (i < ·) := by
      ext; simp only [mem_filter, mem_Ico]; omega
    simp_rw [eq, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨hl,hr⟩ := mem_Ico.mp hu
    have eq' : (range b).filter (· < u) = range u := by
      ext; simp only [mem_filter, mem_range]; omega
    have hu0 : 0 < u := by omega
    rw [← sum_filter, eq', sum_const, card_range, nsmul_eq_mul]
    unfold g
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hu0.ne'), one_mul]
  rw [rep]
  calc
    _ ≤ ∑ _i ∈ range b, 384 * (1+log R) * M := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      have := mem_range.mp hi
      exact perron_weighted R hr g M hm hg _ _ (by omega) (by omega) (by omega)
    _ = 384 * (1+log R) * b * M := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      have := log_nonneg (show (1:ℝ) ≤ R by exact_mod_cast (show 1 ≤ R by omega))
      gcongr; norm_num

end E821
