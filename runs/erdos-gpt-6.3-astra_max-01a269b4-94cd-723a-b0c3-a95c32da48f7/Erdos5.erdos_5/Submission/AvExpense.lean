import Submission.AvParts

/-! # Bounding the total cost of a fixed active modulus -/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {k : ℕ}

-- The square-root surcharge is paid only when at least one label is present.
private def fee (M : ℕ → Label k → Label k → ℝ) (p : ℕ) (a b : Label k) : ℝ :=
  if a = none ∧ b = none then 1 else M p a b * (1 + 1 / sqrt p)

private lemma fee_nonneg {M : ℕ → Label k → Label k → ℝ} {p : ℕ}
    (h : ∀ a b, 0 ≤ M p a b) (a b : Label k) : 0 ≤ fee M p a b := by
  unfold fee
  split
  · exact zero_le_one
  · exact mul_nonneg (h a b) (by positivity)

-- Forget the restriction that every prime in D must be used, then drop the cutoffs.
private lemma bills_le {M : ℕ → Label k → Label k → ℝ} {P D : Finset ℕ} (R : ℕ)
    (hM : ∀ p ∈ P, ∀ a b, 0 ≤ M p a b) (hD : D ⊆ P) :
    (∑ a ∈ cut P k R, ∑ b ∈ cut P k R, bill M P a b D) ≤
      (budget k : ℝ)^D.card * ∏ p ∈ P \ D, ∑ i, ∑ j, fee M p i j := by
  let f (p : ℕ) (i j : Label k) := if p ∈ D then (4 : ℝ) else fee M p i j
  have h0 (a b : Pick k) : 0 ≤ ∏ p ∈ P, f p (a p) (b p) := by
    refine prod_nonneg fun p hp => ?_
    unfold f
    split
    · norm_num
    · exact fee_nonneg (hM p hp) _ _
  have hb (a b : Pick k) : bill M P a b D ≤ ∏ p ∈ P, f p (a p) (b p) := by
    rw [bill]
    split
    · rename_i hd
      refine le_of_eq (Eq.trans ?_ (prod_subset (sub_both P a b) ?_))
      · rw [← prod_sdiff hd, mul_comm, ← prod_const]
        refine congrArg₂ (· * ·) (prod_congr rfl fun p hp => ?_) (prod_congr rfl fun p hp => ?_)
        · obtain ⟨h, hn⟩ := mem_sdiff.mp hp
          simp only [f, if_neg hn, fee, if_neg (mem_both.mp h).2]
        · simp [f, hp]
      · intro p hp hn
        have he : a p = none ∧ b p = none := by
          by_contra h
          exact hn (mem_both.mpr ⟨hp, h⟩)
        simp [f, fee, he, show p ∉ D from fun h => hn (hd h)]
    · exact h0 a b
  have hi : cut P k R ⊆ box P k := filter_subset _ _
  calc
    _ ≤ ∑ a ∈ cut P k R, ∑ b ∈ cut P k R, ∏ p ∈ P, f p (a p) (b p) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => hb a b
    _ ≤ ∑ a ∈ box P k, ∑ b ∈ box P k, ∏ p ∈ P, f p (a p) (b p) := by
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hi
        (fun a _ _ => sum_nonneg fun b _ => h0 a b))
      exact fun a _ => sum_le_sum_of_subset_of_nonneg hi fun b _ _ => h0 a b
    _ = _ := by
      rw [box_pair, ← prod_sdiff hD, mul_comm, ← prod_const]
      refine congrArg₂ (· * ·) (prod_congr rfl fun p hp => ?_) (prod_congr rfl fun p hp => ?_)
      · simp [f, hp, Label, nsmul_eq_mul, budget]
        ring
      · simp [f, (mem_sdiff.mp hp).2]

private def surcharge (k p : ℕ) : ℝ :=
  ((k+1 : ℝ) + 40*(k+1 : ℝ)^2) * (1 / (p : ℝ)^(3/2 : ℝ))

private lemma fee_bound {M : ℕ → Label k → Label k → ℝ} {p : ℕ} (hp : p.Prime)
    (h0 : M p none none = 1)
    (hs : (∑ a, ∑ b, M p a b) ≤ 1 + ((k:ℝ)+1)/p + 20*(k+1:ℝ)^2/(p:ℝ)^2) :
    (∑ a, ∑ b, fee M p a b) ≤ (1 + 1/(p:ℝ))^(k+1) * exp (surcharge k p) := by
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.pos
  have hr : (p:ℝ)^(3/2 : ℝ) = sqrt p * p := by
    rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, rpow_add_one hp0.ne', sqrt_eq_rpow]
  have he : 0 ≤ surcharge k p := by unfold surcharge; positivity
  calc
    _ = (∑ a, ∑ b, M p a b) * (1 + 1 / sqrt p) - 1 / sqrt p := by
      simp_rw [sum_mul]
      simp [Fintype.sum_option, fee, h0]
      ring
    _ ≤ (1 + ((k:ℝ)+1)/p + 20*(k+1:ℝ)^2/(p:ℝ)^2) * (1 + 1 / sqrt p) - 1 / sqrt p :=
      sub_le_sub (mul_le_mul_of_nonneg_right hs (by positivity)) le_rfl
    _ = 1 + ((k:ℝ)+1)/p + ((k:ℝ)+1)/(sqrt p * p) +
        20*(k+1:ℝ)^2/(p:ℝ)^2 * (1 + 1 / sqrt p) := by ring
    _ ≤ 1 + ((k:ℝ)+1)/p + ((k:ℝ)+1)/(sqrt p * p) +
        20*(k+1:ℝ)^2/(sqrt p * p) * 2 := by
      refine add_le_add le_rfl (mul_le_mul
        (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) ?_
        (by positivity) (by positivity))
      · rw [sq]
        exact mul_le_mul_of_nonneg_right (sqrt_le_self_iff.mpr (.inr hp1)) hp0.le
      · linarith only [div_le_one_of_le₀ (one_le_sqrt.mpr hp1) (sqrt_nonneg _)]
    _ = 1 + ((k:ℝ)+1)/p + surcharge k p := by rw [surcharge, hr]; ring
    _ ≤ (1 + ((k:ℝ)+1)/p) * (surcharge k p + 1) := by
      linarith only [show 0 ≤ ((k:ℝ)+1)/p * surcharge k p by positivity]
    _ ≤ _ := by
      refine mul_le_mul ?_ (add_one_le_exp _) (by positivity) (by positivity)
      have h : -2 ≤ 1 / (p : ℝ) := le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)
      simpa only [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one] using
        one_add_mul_le_pow h (k+1)

private lemma prime_prod {Q : ℕ} {P : Finset ℕ} (hQ : 2 ≤ Q)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q) :
    (∏ p ∈ P, (1 + 1/(p:ℝ))) ≤ 56 * log Q := by
  have hi : P ⊆ Sift.small Q := fun p hp => Sift.mem_small.mpr (hP p hp)
  calc
    _ ≤ ∏ p ∈ Sift.small Q, (1 + 1/(p:ℝ)) :=
      prod_le_prod_of_subset_of_one_le hi (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity))
    _ ≤ _ := by
      apply (mul_le_mul_iff_left₀ (Sift.den_pos Q)).mp
      refine le_trans ?_ (Sift.den_log hQ).1
      rw [Sift.den, ← prod_mul_distrib]
      refine prod_le_one ?_ (fun p _ => by nlinarith [sq_nonneg (1/(p:ℝ))])
      intro p hp
      have h : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Sift.mem_small.mp hp).1.pos
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (div_le_one_of_le₀ h (by positivity)))

theorem expense_est (k : ℕ) : ∃ K : ℝ, 0 < K ∧
    ∀ {l z : ℕ} {W : ℕ → ℕ} {R Q : ℕ} {P D : Finset ℕ} {x : Chart k}, 2 ≤ Q →
      (∀ p ∈ P, p.Prime ∧ p ≤ Q) → (∀ p ∈ P, Marks p k W (x p)) →
      ∀ (r s : Levels k l) (j : Fin k), D ⊆ P →
        expense x P z W R r s j D ≤ (budget k : ℝ)^D.card * (K * (log Q)^(k+1)) := by
  have hs : Summable (surcharge k) :=
    (summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3/2)).mul_left _
  refine ⟨56^(k+1) * exp (∑' n, surcharge k n), by positivity, ?_⟩
  intro l z W R Q P D x hQ hP hx r s j hD
  let M := condM x z W r s j
  have hM (p) (hp : p ∈ P) (a b : Label k) : 0 ≤ M p a b := by
    obtain ⟨hl, hu⟩ := (cond_bounds (hP p hp).1 (hx p hp) z r s j).2.1 a b
    exact hl.trans hu
  refine le_trans (bills_le R hM hD) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∏ p ∈ P \ D, ((1 + 1/(p:ℝ))^(k+1) * exp (surcharge k p)) := by
      refine prod_le_prod (fun p hp => sum_nonneg fun a _ => sum_nonneg fun b _ =>
        fee_nonneg (hM p (mem_sdiff.mp hp).1) a b) fun p hp => ?_
      have h := (mem_sdiff.mp hp).1
      obtain ⟨h0, _, _, hu⟩ := cond_bounds (hP p h).1 (hx p h) z r s j
      exact fee_bound (hP p h).1 h0 hu
    _ = (∏ p ∈ P \ D, (1 + 1/(p:ℝ)))^(k+1) * exp (∑ p ∈ P \ D, surcharge k p) := by
      rw [prod_mul_distrib, prod_pow, exp_sum]
    _ ≤ (56 * log Q)^(k+1) * exp (∑' n, surcharge k n) := by
      have hp := prime_prod (P := P \ D) hQ fun p h => hP p (mem_sdiff.mp h).1
      have ht := hs.sum_le_tsum (P \ D) fun n _ => by unfold surcharge; positivity
      have hlog := log_natCast_nonneg Q
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp _) (exp_monotone ht)
        (exp_pos _).le (by positivity)
    _ = _ := by rw [mul_pow]; ring

end Erdos5.Av
