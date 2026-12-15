import Submission.Mellin
import Submission.Approx
import Submission.Spacing

/-! Approximation of Lipschitz data by a Mellin polynomial using sampled Fejér weights. -/
noncomputable section
namespace E821
open Finset Real Approx

variable {T k : ℕ} {P L : ℝ}

private lemma grid_sep (hT : 2 ≤ T) :
    ∀ i ∈ range T, ∀ j ∈ range T, i ≠ j → ∀ a : ℤ,
      1 / (T : ℝ) ≤ |-grid T i - -grid T j - a| := by
  intro i hi j hj hij a
  have h : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  rw [show -grid T i - -grid T j - a = ((j : ℝ) - i - a*T) / T by
    unfold grid; field_simp; ring, abs_div, abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  have hn : (j : ℤ) - i - a*T ≠ 0 := by
    intro he
    rw [mem_range] at hi hj
    by_cases ha : a = 0
    · rw [ha, zero_mul] at he; omega
    have hm : (T : ℤ) ≤ |a*T| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg T)]
      exact le_mul_of_one_le_left (Int.natCast_nonneg T) (Int.one_le_abs ha)
    rw [abs_eq_max_neg] at hm
    omega
  exact_mod_cast Int.one_le_abs hn

private lemma sieve_cost (hT : 2 ≤ T) (hp : 1000 ≤ P) (ht : log T ≤ P)
    {N : ℕ} (hN : N ≤ 2*T+1) :
    (N : ℝ) + 100 * (1 + log (1 / (T : ℝ))⁻¹) / (1 / (T : ℝ)) ≤ P^2 * T := by
  rw [one_div, inv_inv, div_inv_eq_mul]
  have h : (N : ℝ) ≤ 3*T := by exact_mod_cast (show N ≤ 3*T by omega)
  calc
    _ ≤ 3*(T : ℝ) + 100*(1+P)*T := by gcongr
    _ = (3 + 100*(1+P))*T := by ring
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg (P - 500)]

private def lipSum (T : ℕ) (v : ℕ → ℂ) (m : ℤ) :=
  ∑ r ∈ range T, v r * e ((m : ℝ) * -grid T r)

private def lipCoeff (T k : ℕ) (v : ℕ → ℂ) (m : ℤ) :=
  (mult k m : ℂ) * lipSum T v m / ((T : ℂ) * k)

private lemma lip_exp (hk : k ≤ T) (v : ℕ → ℂ) (x : ℝ) :
    (∑ m ∈ modes T, lipCoeff T k v m * e (m * x)) =
      ∑ r ∈ range T, weight T k x r * v r := by
  simp only [modes, lipCoeff, lipSum, weight, kernel_expand hk, div_mul_eq_mul_div,
    ← sum_div, mul_sum, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun m _ => ?_
  rw [show (m : ℝ) * (x - grid T r) = m * -grid T r + m * x by ring, e_add]
  ring

private lemma lip_energy (hT : 2 ≤ T) (hp : 1000 ≤ P) (ht : log T ≤ P)
    (hk : 0 < k) (v : ℕ → ℂ) (hv : ∀ r, ‖v r‖ ≤ 1) :
    (∑ m ∈ modes T, ‖lipCoeff T k v m‖^2) ≤ P^3 := by
  have h : 1 ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have h₀ : 0 < (T : ℝ) := by linarith
  let g (r : ℕ) := v r * e (-(T : ℝ) * -grid T r)
  have hg : ∑ r ∈ range T, ‖g r‖^2 ≤ (T : ℝ) := by
    calc
      _ ≤ ∑ _r ∈ range T, (1:ℝ)^2 := sum_le_sum fun r _ => by
        dsimp [g]; rw [norm_mul, norm_e, mul_one]; gcongr; exact hv r
      _ = _ := by simp
  have he := spacing_dual (range T) (fun r => -grid T r) (1 / (T : ℝ))
    (by positivity) ((div_le_one h₀).mpr h) (grid_sep hT) (2*T+1) g
  have hb := he.trans (mul_le_mul (sieve_cost hT hp ht le_rfl) hg (by positivity) (by positivity))
  have heq : (∑ q ∈ range (2*T+1), ‖∑ r ∈ range T, g r * e (q * -grid T r)‖^2) =
      ∑ m ∈ modes T, ‖lipSum T v m‖^2 := by
    refine sum_bij (fun q _ => (q : ℤ) - T) ?_ ?_ ?_ ?_
    · simp only [modes, mem_Icc, mem_range]; intros; omega
    · intros; omega
    · intro m hm
      simp only [modes, mem_Icc] at hm
      refine ⟨(m + T).toNat, mem_range.mpr (by omega), by omega⟩
    · intro q _
      simp only [lipSum, g, mul_assoc, ← e_add, Int.cast_sub, Int.cast_natCast]
      congr 2
      refine sum_congr rfl fun r _ => ?_
      rw [show -(T : ℝ) * -grid T r + q * -grid T r = (q - (T : ℝ)) * -grid T r by ring]
  rw [heq] at hb
  calc
    _ ≤ ∑ m ∈ modes T, (‖lipSum T v m‖ / T)^2 := by
      refine sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [lipCoeff, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_natCast, Complex.norm_natCast]
      calc
        _ ≤ (k : ℝ) * ‖lipSum T v m‖ / (T*k) := by gcongr; exact mult_le k m
        _ = _ := by field_simp
    _ = (∑ m ∈ modes T, ‖lipSum T v m‖^2) / (T:ℝ)^2 := by simp only [div_pow, sum_div]
    _ ≤ P^2 := by rw [div_le_iff₀ (by positivity)]; convert hb using 1; ring
    _ ≤ _ := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)

private lemma D_dist (k : ℕ) {d : ℝ} (hd : |d| ≤ 5/6) : ‖D k d‖ * |d| ≤ 6 := by
  by_cases h : d = 0
  · simp [h]
  have hp : 0 < |d| / 6 := by positivity
  have hb := norm_D_le k hp (by linarith) (by linarith : |d| ≤ 1 - |d| / 6)
  rw [le_div_iff₀ hp] at hb
  linarith

theorem lip_approx (P L : ℝ) (T : ℕ) (hT : 2 ≤ T) (hp : 1000 ≤ P) (ht : Real.log T ≤ P)
    (hl : 0 ≤ L) (s : Finset ℕ) (hpos : ∀ n ∈ s, 0 < n) (hs : ∀ n ∈ s, 4*Real.log n ≤ P)
    (f : ℕ → ℂ) (hf : ∀ n ∈ s, ‖f n‖ ≤ 1)
    (hL : ∀ n ∈ s, ∀ n' ∈ s, ‖f n - f n'‖ ≤ L*|Real.log n - Real.log n'|) :
    ∃ C : ℤ → ℂ, (∑ m ∈ modes T, ‖C m‖^2) ≤ P^3 ∧ ∀ n ∈ s,
      ‖(∑ m ∈ modes T, C m * mch P m n) - f n‖ ≤ L * P^4 / T := by
  have hp₀ : 0 < P := by linarith
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0, ?_, by simp⟩
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]; positivity
  have hT₀ : 0 < T := by omega
  have h₀ : 0 < (T : ℝ) := by positivity
  let k := (T+1)/2
  have hk : 0 < k := by dsimp [k]; omega
  have hk₁ : T ≤ 2*k := by dsimp [k]; omega
  have hk₂ : 2*k ≤ T+1 := by dsimp [k]; omega
  let x (n : ℕ) := log n / P
  choose t ht₁ ht₂ using fun r => exists_min_image s (fun n => |x n - grid T r|) hne
  let v (r : ℕ) := f (t r)
  refine ⟨lipCoeff T k v, lip_energy hT hp ht hk v (fun r => hf _ (ht₁ r)), ?_⟩
  intro n hn
  have hx : 0 ≤ x n := div_nonneg (log_nonneg (by exact_mod_cast hpos n hn)) hp₀.le
  have hx' : x n ≤ 1/4 := (div_le_iff₀ hp₀).mpr (by linarith [hs n hn])
  have hD := (bilin_bound (range T) (fun r => -grid T r) (1 / (T : ℝ))
    (by positivity) ((div_le_one h₀).mpr (by exact_mod_cast (show 1 ≤ T by omega)))
    (grid_sep hT) k (-x n)).trans (sieve_cost hT hp ht (by omega))
  simp only [neg_sub_neg] at hD
  have hw := congrArg (fun z : ℂ => z * f n) (total_weight hT₀ hk hk₂ (x n))
  simp only [sum_mul, one_mul] at hw
  simp only [mch, show ∀ m : ℤ, m / P * log n = m * x n from fun m => by dsimp [x]; ring]
  rw [lip_exp (by omega : k ≤ T), ← hw, ← sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ range T, (12*L*P/((T:ℝ)*k)) * ‖D k (x n - grid T r)‖ := by
      refine norm_sum_le_of_le _ fun r hr => ?_
      have hr₀ : 0 ≤ (r:ℝ) / T := by positivity
      have hr₁ : (r:ℝ) / T ≤ 1 := (div_le_one h₀).mpr (by exact_mod_cast (mem_range.mp hr).le)
      have hd : |x n - grid T r| ≤ 5/6 := by rw [abs_le, grid]; constructor <;> linarith
      have hv : ‖v r - f n‖ ≤ 2*L*P*|x n - grid T r| := by
        have he : log (t r) - log n = P * (x (t r) - x n) := by dsimp [x]; field_simp
        refine (hL _ (ht₁ r) n hn).trans ?_
        rw [he, abs_mul, abs_of_pos hp₀]
        have ha : |x (t r) - x n| ≤ 2*|x n - grid T r| := by
          linarith [abs_sub_le (x (t r)) (grid T r) (x n), abs_sub_comm (grid T r) (x n), ht₂ r n hn]
        rw [show 2*L*P*|x n - grid T r| = L*(P*(2*|x n - grid T r|)) by ring]
        gcongr
      rw [← mul_sub, norm_mul, weight, kernel, norm_div, norm_mul, norm_mul,
        Complex.norm_conj, Complex.norm_natCast, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
      have hd' := mul_le_mul_of_nonneg_left (D_dist k hd)
        (by positivity : 0 ≤ 2*L*P/((T:ℝ)*k) * ‖D k (x n - grid T r)‖)
      convert hd' using 1 <;> ring
    _ ≤ (12*L*P/((T:ℝ)*k)) * (P^2*T) := by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ _ := by
      have ha : 12*(T:ℝ) ≤ P*k := by
        have : (T:ℝ) ≤ 2*k := by exact_mod_cast hk₁
        nlinarith [mul_nonneg (by linarith : 0 ≤ P - 24) (Nat.cast_nonneg (α := ℝ) k)]
      field_simp
      rw [mul_comm 12 L, mul_assoc, mul_assoc L P]
      exact mul_le_mul_of_nonneg_left ha hl

end E821
