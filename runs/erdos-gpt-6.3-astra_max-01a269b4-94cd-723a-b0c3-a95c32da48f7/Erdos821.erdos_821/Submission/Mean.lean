import Submission.Mellin
import Submission.Spacing
import Submission.Tau

/-! Mean squares of short Dirichlet polynomials on the multiplicative circle. -/
noncomputable section
namespace E821
open Finset Real

theorem log_mean (P : ℝ) (T X : ℕ) (hp : 1000 ≤ P) (hx : 4*Real.log X ≤ P)
    (ht : T ≤ X) (hX : 1 ≤ X) (s : Finset ℕ) (hs : s ⊆ Icc 1 X) (A : ℕ → ℂ) :
    (∑ m ∈ modes T, ‖dir P s A m‖^2) ≤ P^4 * X * ∑ n ∈ s, ‖A n‖^2 := by
  have p : 0 < P := by linarith
  have X1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  let x (i : ℕ) := log i / P
  let δ := 1 / ((X : ℝ) * P)
  have hδ : δ ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have bounds (i : ℕ) (hi : i ∈ s) : (1 : ℝ) ≤ i ∧ (i : ℝ) ≤ X := by
    exact_mod_cast mem_Icc.mp (hs hi)
  have small (i : ℕ) (hi : i ∈ s) : 0 ≤ x i ∧ x i ≤ 1/4 := by
    obtain ⟨l,u⟩ := bounds i hi
    exact ⟨div_nonneg (log_nonneg l) p.le, (div_le_iff₀ p).mpr
      (by linarith [log_le_log (by linarith) u])⟩
  have gap (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (h : i < j) : δ ≤ x j - x i := by
    have il := (bounds i hi).1
    obtain ⟨jl,ju⟩ := bounds j hj
    have l := log_le_sub_one_of_pos (show 0 < (i : ℝ) / j by positivity)
    rw [log_div (by positivity) (by positivity)] at l
    have q : (i : ℝ)/j + 1/j ≤ 1 := by
      rw [← add_div, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast Nat.succ_le_of_lt h
    unfold x δ
    rw [← sub_div, ← div_div]
    exact div_le_div_of_nonneg_right ((one_div_le_one_div_of_le (by positivity) ju).trans
      (by linarith only [l,q])) p.le
  have sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a : ℤ, δ ≤ |x i - x j - a| := by
    intro i hi j hj ne a
    obtain ⟨il,iu⟩ := small i hi
    obtain ⟨jl,ju⟩ := small j hj
    apply le_abs.mpr
    rcases lt_trichotomy a 0 with h|rfl|h
    · left; linarith [show (a : ℝ) ≤ -1 by exact_mod_cast (show a ≤ -1 by omega)]
    · rcases lt_or_gt_of_ne ne with h|h
      · right; push_cast; linarith [gap i j hi hj h]
      · left; push_cast; linarith [gap j i hj hi h]
    · right; linarith [show (1 : ℝ) ≤ a by exact_mod_cast (show 1 ≤ a by omega)]
  have hd := spacing_dual s x δ (by unfold δ; positivity) (by linarith) sep (2*T+1)
    (fun i => A i * mch P (-(T : ℤ)) i)
  refine (le_of_eq ?_).trans (hd.trans ?_)
  · symm
    refine sum_bij' (fun n _ => (n : ℤ) - T) (fun m _ => (m + T).toNat) ?_ ?_ ?_ ?_ ?_
    · simp only [modes, mem_range, mem_Icc]; intros; omega
    · simp only [modes, mem_range, mem_Icc]; intros; omega
    · simp only [mem_range]; intros; omega
    · simp only [modes, mem_Icc]; intros; omega
    intro n _
    unfold dir
    congr 2
    refine sum_congr rfl fun i _ => ?_
    simp only [mch, x, mul_assoc, ← e_add]
    push_cast
    ring_nf
  · simp only [norm_mul, mch_norm, mul_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold δ
    rw [one_div, inv_inv, div_inv_eq_mul, log_mul (by positivity) p.ne']
    push_cast
    calc
      _ ≤ 3*(X : ℝ) + 100 * (2*P) * (X*P) := by
        gcongr
        · linarith [show (T : ℝ) ≤ X by exact_mod_cast ht]
        · linarith [log_le_self p.le]
      _ = (3 + 200*P^2)*X := by ring
      _ ≤ _ := by
        gcongr
        have : 1000 ≤ P^2 := by nlinarith
        nlinarith [sq_nonneg (P^2-1000)]

theorem dc_mean (P : ℝ) (R H T : ℕ) (hp : 1000 ≤ P) (hx : 4*Real.log ((4*R*H:ℕ):ℝ) ≤ P)
    (ht : T ≤ 4*R*H) (hr : 1 ≤ R) (hh : 1 ≤ H) (D C : Finset ℕ) (hd : D ⊆ dy R)
    (hc : C ⊆ dy H) (A : ℕ → ℂ) (ha : (∑ n ∈ D, ‖A n‖^4) ≤ P*R) :
    (∑ m ∈ modes T, ‖dir P D A m * dir P C (fun _ => 1) m‖^2) ≤ P^12 * ((R:ℝ)*H)^2 := by
  have p : 0 < P := by linarith
  let X := 4*R*H
  have xeq : X = 2*R * (2*H) := by unfold X; ring
  let g (q : ℕ × ℕ) := q.1 * q.2
  let F (n : ℕ) := (D ×ˢ C).filter fun q => g q = n
  let B (n : ℕ) := ∑ q ∈ F n, A q.1
  have hmap : ∀ q ∈ D ×ˢ C, g q ∈ Icc 1 X := by
    intro q hq
    obtain ⟨d,c⟩ := mem_product.mp hq
    rw [xeq]
    exact mem_Icc.mpr ⟨Nat.mul_pos (dy_pos (hd d)) (dy_pos (hc c)),
      Nat.mul_le_mul (mem_Ico.mp (hd d)).2.le (mem_Ico.mp (hc c)).2.le⟩
  have fold (m : ℤ) : dir P D A m * dir P C (fun _ => 1) m = dir P (Icc 1 X) B m := by
    symm
    calc
      _ = ∑ n ∈ Icc 1 X, ∑ q ∈ F n, A q.1 * mch P m (g q) := by
        refine sum_congr rfl fun n _ => ?_
        unfold B
        rw [sum_mul]
        exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
      _ = ∑ q ∈ D ×ˢ C, A q.1 * mch P m (g q) := sum_fiberwise_of_maps_to hmap _
      _ = _ := by
        unfold dir
        rw [sum_product, sum_mul_sum]
        refine sum_congr rfl fun d h => sum_congr rfl fun c k => ?_
        simp only [g, mch_mul P m (dy_pos (hd h)) (dy_pos (hc k)), one_mul, mul_assoc]
  have card (n : ℕ) (hn : n ∈ Icc 1 X) : ((F n).card : ℝ) ≤ tau n := by
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro q h
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2 ▸ Nat.dvd_mul_right q.1 q.2,
        Nat.ne_of_gt (mem_Icc.mp hn).1⟩
    · rintro ⟨a,b⟩ h ⟨c,d⟩ k (rfl : a = c)
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (dy_pos (hd (mem_product.mp h).1))
        (h'.trans (mem_filter.mp k).2.symm))
  have energy : (∑ n ∈ Icc 1 X, ‖B n‖^2) ≤
      (∑ d ∈ D, tau d * ‖A d‖^2) * ∑ c ∈ C, tau c := by
    calc
      _ ≤ ∑ n ∈ Icc 1 X, ∑ q ∈ F n, tau q.1 * ‖A q.1‖^2 * tau q.2 := by
        refine sum_le_sum fun n hn => (cs_card (F n) (fun q => A q.1)).trans ?_
        rw [mul_sum]
        refine sum_le_sum fun q hq => ?_
        rw [mul_right_comm (tau q.1)]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        refine (card n hn).trans ?_
        rw [← (mem_filter.mp hq).2]
        exact tau_mul _ _
      _ = _ := by
        unfold F
        rw [sum_fiberwise_of_maps_to hmap, sum_product, sum_mul_sum]
  have moment (N j : ℕ) (S : Finset ℕ) (hs : S ⊆ dy N) (hN : 1 ≤ N) (h : 2*N ≤ X) :
      (∑ n ∈ S, tau n ^ j) ≤ 2*(N : ℝ)*P^(2^j) := by
    have u : (1:ℝ) ≤ ((2*N : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*N by omega)
    have v : log (2*N : ℕ) ≤ log X := log_le_log (by linarith) (by exact_mod_cast h)
    refine le_trans ?_ ((tau_sum (2*N) j).trans ?_)
    · refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => pow_nonneg (tau_nonneg n) _)
      exact mem_Icc.mpr ⟨dy_pos (hs hn), (mem_Ico.mp (hs hn)).2.le⟩
    · have l := log_nonneg u
      change 4*log X ≤ P at hx
      rw [Nat.cast_mul, Nat.cast_ofNat] at l v ⊢
      gcongr
      linarith
  have hC : (∑ c ∈ C, tau c) ≤ 2*(H:ℝ)*P^2 := by
    simpa using moment H 1 C hc hh (xeq ▸ Nat.le_mul_of_pos_left _ (by positivity))
  have hD : (∑ d ∈ D, tau d * ‖A d‖^2) ≤ P^3 * R := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq D tau (fun d => ‖A d‖^2)).trans ?_
    have u := moment R 2 D hd hr (by rw [xeq]; exact Nat.le_mul_of_pos_right _ (by positivity))
    simp only [← pow_mul, show 2*2 = 4 by decide]
    refine (mul_le_mul u ha (by positivity) (by positivity)).trans ?_
    grow [show (2:ℝ) ≤ P by linarith]
  simp_rw [fold]
  refine (log_mean P T X hp hx ht (by change 0 < 4*R*H; positivity) _ (Subset.refl _) B).trans ?_
  refine (mul_le_mul_of_nonneg_left (energy.trans (mul_le_mul hD hC
    (sum_nonneg fun c _ => tau_nonneg c) (by positivity))) (by positivity)).trans ?_
  unfold X
  push_cast
  grow [show (2:ℝ) ≤ P by linarith, show (4:ℝ) ≤ P by linarith, show (1:ℝ) ≤ P by linarith]

end E821
