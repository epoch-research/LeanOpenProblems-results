import Submission.Matching

/-!
# Geometric offer schedules

Use `k+1` stages, halving the stage mass and reducing capacity by a
factor of four each round. There is a free parameter `b`: the capacity of
the last stage, controlling distortion on any set of prescribed rows.
-/

noncomputable section
namespace Erdos181.Stages
open Finset Law Palette Real
variable {k b R : ℕ}

/-- Geometric weights truncated after stage `k`. -/
def weights (k : ℕ) : Law (Fin (k+1)) where
  mass s := ((1:ℝ)/2)^(s.val+1) + (if s = Fin.last k then ((1:ℝ)/2)^(k+1) else 0)
  nonneg _ := add_nonneg (by positivity) (by split <;> positivity)
  total := by
    have h := sum_range_sub' (fun i ↦ ((1:ℝ)/2)^i) (k+1)
    have he (i : ℕ) : ((1:ℝ)/2)^i - ((1:ℝ)/2)^(i+1) = ((1:ℝ)/2)^(i+1) := by
      rw [pow_succ]; ring
    simp only [he,pow_zero] at h
    rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i ↦ ((1:ℝ)/2)^(i+1)),h]
    simp

def tickets (k b : ℕ) := 4^(k+1)*b

def cap (k b : ℕ) (s : Fin (k+1)) := 4^(k-s.val)*b

lemma cap_ge (s : Fin (k+1)) : b ≤ cap k b s :=
  Nat.le_mul_of_pos_left _ (by positivity)

lemma cap_mul (s : Fin (k+1)) : 4^(s.val+1) * cap k b s = tickets k b := by
  unfold tickets cap
  rw [← mul_assoc, ← pow_add, show s.val+1+(k-s.val) = k+1 by omega]

variable [NeZero b]

instance (k : ℕ) : NeZero (tickets k b) := ⟨by have := NeZero.pos b; unfold tickets; positivity⟩

lemma cap_pos (s : Fin (k+1)) : 0 < cap k b s := (NeZero.pos _).trans_le (cap_ge _)

def palette (k b : ℕ) [NeZero b] : Palette (k+1) where
  stage := weights k
  q s := 1 / cap k b s
  nonneg _ := by positivity
  le_one s := (div_le_one (by exact_mod_cast cap_pos s)).mpr (by exact_mod_cast cap_pos s)

lemma q_bound (s : Fin (k+1)) : (palette k b).q s ≤ 1 / (b:ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast NeZero.pos b) (Nat.cast_le.mpr (cap_ge _))

lemma budget (k b : ℕ) [NeZero b] : Budget (palette k b) (cap k b) := by
  constructor
  · intro s
    change (cap k b s:ℝ) * (1 / _) ≤ _
    rw [← mul_div_assoc,mul_one]
    exact div_le_one_of_le₀ le_rfl (by positivity)
  · intro s t h
    change ((cap k b s+1:ℕ):ℝ) * (1 / (cap k b t:ℝ)) ≤ _
    rw [← mul_div_assoc,mul_one]
    apply div_le_one_of_le₀ _ (by positivity)
    apply Nat.cast_le.mpr
    unfold cap
    exact (Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by decide : 1 < (4 : ℕ))
      (show k-s.val < k-t.val by omega)) (NeZero.pos _))

lemma hit_lower (s : Fin (k+1)) :
    (2:ℝ)^(s.val+1) ≤ tickets k b * (palette k b).hit s := by
  have h := cap_pos (b := b) s
  change _ ≤ (tickets k b:ℝ) * (((weights k).mass s) * (1 / cap k b s))
  rw [← cap_mul s,Nat.cast_mul, mul_mul_mul_comm, mul_one_div_cancel (by positivity), mul_one]
  calc
    _ = (↑(4^(s.val+1):ℕ):ℝ) * ((1:ℝ)/2)^(s.val+1) := by
      push_cast
      rw [← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by split <;> positivity)) (by positivity)

lemma stay_nn (p : Palette k) (M s : ℕ) : 0 ≤ p.stay M s := by
  exact pow_nonneg (sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ ↦ p.hit_nonneg i)).trans p.sum_hit)) _

lemma stay_est (p : Palette k) (M s : ℕ) :
    p.stay M s ≤ exp (-(M * ∑ i ∈ missed s, p.hit i)) := by
  have h : 0 ≤ 1 - ∑ i ∈ missed s, p.hit i := sub_nonneg.mpr
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ p.hit_nonneg i)).trans p.sum_hit)
  rw [← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ h ((sub_eq_neg_add ..).le.trans (add_one_le_exp _)) M

lemma stay_pos_stage (s : Fin (k+1)) :
    (palette k b).stay (tickets k b) (s.val+1) ≤ exp (-(2:ℝ)^(s.val+1)) := by
  apply (stay_est ..).trans
  rw [exp_le_exp,neg_le_neg_iff]
  exact (hit_lower s).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := (palette k b).hit) (fun i _ ↦ hit_nonneg ..)
      (show s ∈ missed (s.val+1) by simp [missed])) (by positivity))

lemma stay_final : (palette k b).stay (tickets k b) (k+1) ≤ exp (-(2:ℝ)^(k+1)) :=
  stay_pos_stage (Fin.last k)

lemma stay_early (s : Fin (k+1)) :
    (4:ℝ)^s.val * (palette k b).stay (tickets k b) s.val ≤ 1 := by
  rcases s with ⟨_|i,h⟩
  · simp [stay,missed]
  have hh : ∀ i : ℕ, 2*((i:ℝ)+1) ≤ (2:ℝ)^(i+1) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; push_cast; linarith
  have hx (j : ℕ) : (4:ℝ)^j ≤ exp (j*2) := by
    rw [exp_nat_mul]
    have h₀ := Real.exp_one_gt_d9
    exact pow_le_pow_left₀ (by norm_num) (by rw [show (2:ℝ) = 1+1 by norm_num, exp_add]; nlinarith) _
  refine (mul_le_mul (hx (i+1)) (stay_pos_stage (b := b) (⟨i,by omega⟩ : Fin (k+1)))
    (stay_nn ..) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_one_iff]
  dsimp only
  push_cast
  linarith [hh i]

lemma choose_bound (r j : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : 8 * r * x ≤ j) :
    (r.choose j:ℝ) * x^j ≤ exp (-(j:ℝ)/4) := by
  have hu : ((r.choose j:ℝ) * x^j) * 2^j ≤ exp (r * (2*x)) := by
    calc
      _ = ∑ S ∈ powersetCard j (univ : Finset (Fin r)), ∏ _ ∈ S, 2*x := by
        rw [sum_congr rfl (g := fun _ ↦ (2*x)^j) (fun s hs ↦ by
          rw [prod_const,(mem_powersetCard.mp hs).2]), sum_const,nsmul_eq_mul,
          card_powersetCard,card_univ,Fintype.card_fin,mul_pow]
        ring
      _ ≤ ∑ S ∈ (univ : Finset (Fin r)).powerset, ∏ _ ∈ S, 2*x :=
        sum_le_sum_of_subset_of_nonneg (fun _ hs ↦ mem_powerset.mpr (mem_powersetCard.mp hs).1)
          (fun _ _ _ ↦ by positivity)
      _ = (2*x+1)^r := by rw [← prod_add_one,prod_const,card_univ,Fintype.card_fin]
      _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^j)
  refine hu.trans ?_
  rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul,← exp_add,exp_le_exp,exp_log (by norm_num)]
  nlinarith [Real.log_two_gt_d9]

lemma early {s : Fin (k+1)} (hR : 32 * R ≤ tickets k b) :
    (R.choose (cap k b s+1):ℝ) * (palette k b).stay (tickets k b) s.val ^ (cap k b s+1) ≤
    exp (-(b:ℝ)/4) := by
  apply le_trans (choose_bound _ _ (stay_nn ..) ?_)
  · rw [exp_le_exp]
    have h : (b:ℝ) ≤ cap k b s := Nat.cast_le.mpr (cap_ge _)
    push_cast; linarith
  · rw [← cap_mul s, pow_succ] at hR
    have hu : 8 * (R:ℝ) ≤ cap k b s * (4:ℝ)^s.val := by
      have ht : 32 * (R:ℝ) ≤ 4^s.val * 4 * cap k b s := by exact_mod_cast hR
      linarith
    exact (mul_le_mul_of_nonneg_right hu (stay_nn ..)).trans (by
      rw [mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) (stay_early _)).trans (Nat.cast_le.mpr (Nat.le_succ _)))

lemma risk_bound (hR : 32 * R ≤ tickets k b) :
    (palette k b).risk (tickets k b) R (cap k b) ≤ exp (-(2:ℝ)^(k+1)) +
      tickets k b * ((↑(k+1:ℕ):ℝ) * exp (-(b:ℝ)/4)) := by
  unfold risk
  apply add_le_add stay_final
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum fun _ _ ↦ early hR).trans_eq (by rw [sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin])

end Erdos181.Stages
