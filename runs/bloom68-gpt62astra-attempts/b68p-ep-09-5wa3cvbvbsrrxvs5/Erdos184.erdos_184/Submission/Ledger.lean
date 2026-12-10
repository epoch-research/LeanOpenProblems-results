import Submission.Interfaces

/-! # Closing the degree-scale induction

A contraction need not decrease average degree: iterate it by decreasing order
inside each edge bag. Once the average degree is below the next dyadic scale,
use the induction bound at that scale. A coefficient at least the price of an
order loss pays for the contractions. The small order duplication of the bag
split is absorbed by a bounded, increasing sequence of coefficients.
-/
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace Ledger

private theorem size_bound (X : Model) : 2 * X.m ≤ X.n * X.n := by
  classical
  change 2 * X.graph.edgeFinset.card ≤ _
  rw [X.graph.two_mul_card_edgeFinset]
  exact (card_filter_le ..).trans_eq (by simp)

/-- At a large scale a bag above the next degree cutoff is a dense input for
`OrderLoss`. Isolated vertices count towards its order. -/
private theorem dense_bag {i : ℕ} {X : Model} (hi : 1000 ≤ i)
    (hs : X.n ≤ 10 * 2^(i+1) * (1+(i+1))^4) (hd : X.n * 2^i < 2*X.m) :
    2^i < X.n ∧ (X.n : ℝ)^2 ≤ 2*(X.m : ℝ)*(Real.log (2*(X.n : ℝ)))^6 := by
  have hn := lt_of_mul_lt_mul_left' (hd.trans_le (size_bound X))
  refine ⟨hn, ?_⟩
  have hI : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  have hI0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hsmall : (X.n : ℝ) ≤ 20*(2:ℝ)^i * ((i:ℝ)+2)^4 := by
    have h : (X.n : ℝ) ≤ 10 * (2:ℝ)^(i+1) * (1+((i:ℝ)+1))^4 := by exact_mod_cast hs
    convert h using 1; ring
  have hpow : (2 : ℝ)^i ≤ 2*(X.n : ℝ) := by
    have h : (2:ℝ)^i < X.n := by exact_mod_cast hn
    linarith only [h, (Nat.cast_nonneg X.n : (0:ℝ) ≤ X.n)]
  have hlog : (i:ℝ)/2 ≤ Real.log (2*(X.n : ℝ)) := calc
    _ ≤ (i:ℝ)*Real.log 2 := by
      have h := Real.log_two_gt_d9
      nlinarith only [mul_nonneg hI0 (sub_nonneg.mpr (show (1:ℝ)/2 ≤ Real.log 2 by linarith only [h]))]
    _ = Real.log ((2:ℝ)^i) := (Real.log_pow _ _).symm
    _ ≤ _ := Real.log_le_log (by positivity) hpow
  have hsq : (20480 : ℝ) ≤ (i:ℝ)^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hI 2
    linarith only [h]
  have hpoly : 20*((i:ℝ)+2)^4 ≤ Real.log (2*(X.n:ℝ)) ^ 6 := calc
    _ ≤ 20*(2*(i:ℝ))^4 := by gcongr; linarith only [hI]
    _ ≤ ((i:ℝ)/2)^6 := by nlinarith only [mul_le_mul_of_nonneg_right hsq (pow_nonneg hI0 4)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hlog _
  have hord : (X.n : ℝ) ≤ 2^i * Real.log (2*(X.n:ℝ))^6 := hsmall.trans (by
    calc 20*(2:ℝ)^i*((i:ℝ)+2)^4 = (2:ℝ)^i*(20*((i:ℝ)+2)^4) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity))
  have hdeg : (X.n:ℝ)*2^i ≤ 2*(X.m:ℝ) := by exact_mod_cast hd.le
  calc (X.n:ℝ)^2 ≤ X.n*(2^i * Real.log (2*(X.n:ℝ))^6) := by
         rw [pow_two]; exact mul_le_mul_of_nonneg_left hord (Nat.cast_nonneg _)
       _ ≤ _ := by rw [← mul_assoc]; gcongr

/-- Contract repeatedly *inside a single bag*, with no monotonicity assumption
on the new edge count. -/
private theorem finish_bag {H N i : ℕ} {C : ℝ} (hL : OrderLoss H N)
    (hi : 1000 ≤ i) (hiN : N ≤ i) (hC : (H:ℝ) ≤ C)
    (ih : ∀ Y : Model, 2*Y.m ≤ Y.n*2^i → (Y.val:ℝ) ≤ C*Y.n)
    (X : Model) (hs : X.n ≤ 10 * 2^(i+1) * (1+(i+1))^4) : (X.val : ℝ) ≤ C*X.n := by
  by_cases hd : 2*X.m ≤ X.n*2^i
  · exact ih X hd
  obtain ⟨hn, hden⟩ := dense_bag hi hs (lt_of_not_ge hd)
  have hN : N ≤ X.n := hiN.trans ((Nat.lt_two_pow_self).le.trans hn.le)
  obtain ⟨Y, hY, hp⟩ := hL X hN hden
  have hrec := finish_bag hL hi hiN hC ih Y (hY.le.trans hs)
  have hp' : (X.val:ℝ) ≤ Y.val + (H:ℝ)*((X.n:ℝ)-Y.n) := by
    rw [← Nat.cast_sub hY.le]; exact_mod_cast hp
  linarith only [hp',hrec,mul_le_mul_of_nonneg_right hC
    (sub_nonneg.mpr (show (Y.n:ℝ) ≤ X.n by exact_mod_cast hY.le))]
termination_by X.n

private theorem sum_models {C : ℝ} (bs : List Model)
    (h : ∀ Y ∈ bs, (Y.val:ℝ) ≤ C*Y.n) : ((bs.map Model.val).sum:ℝ) ≤ C*(bs.map Model.n).sum := by
  induction bs with
  | nil => simp
  | cons Y bs ih =>
    simpa [mul_add] using add_le_add (h Y (by simp)) (ih (fun Z hZ ↦ h Z (by simp [hZ])))

/-- `price+1` grows by at least the factor `1 + 1/(i+2)^2` per step. -/
private def price (A : ℝ) (i : ℕ) : ℝ := A*((i:ℝ)+1)/((i:ℝ)+2) - 1

private theorem price_lower {A : ℝ} (hA : 0 ≤ A) (i : ℕ) : A/2-1 ≤ price A i := by
  dsimp [price]; apply sub_le_sub_right _ _
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [mul_nonneg hA (Nat.cast_nonneg i)]

private theorem price_upper {A : ℝ} (hA : 0 ≤ A) (i : ℕ) : price A i ≤ A := by
  dsimp [price]
  have h : A*((i:ℝ)+1)/((i:ℝ)+2) ≤ A := (div_le_iff₀ (by positivity)).2 (by linarith only [hA])
  linarith only [h]

private theorem price_succ {A : ℝ} (hA : 0 ≤ A) (i : ℕ) :
    price A i * (((i:ℝ)+2)^2+1) + 1 ≤ (((i:ℝ)+2)^2) * price A (i+1) := by
  simp only [price, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith only [hA]

/-- Uniform bound obtained from an order-loss rule and the summably duplicating
bag split. -/
theorem uniform_of_loss {H N : ℕ} (hL : OrderLoss H N) (hsplit : BagSplit) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : Model, (X.val : ℝ) ≤ A*X.n := by
  let cutoff := max 1000 N
  let F : ℕ := 2^cutoff
  let A : ℝ := 2*((F:ℝ)+H+1)
  have pos : 0 < A := by dsimp [A]; positivity
  have hC (i : ℕ) : (F:ℝ)+(H:ℝ) ≤ price A i := by
    have := price_lower pos.le i; dsimp [A] at this; linarith only [this]
  have small {i : ℕ} (hi : i ≤ cutoff) (X : Model) (hd : 2*X.m ≤ X.n*2^i) :
      (X.val : ℝ) ≤ price A i * X.n := by
    have hp : 2^i ≤ F := Nat.pow_le_pow_right (by decide) hi
    have hq : X.val ≤ F*X.n := (q_le_edges X.graph).trans ((by omega : X.m ≤ X.n*2^i).trans
      (by simpa only [mul_comm F X.n] using Nat.mul_le_mul_left X.n hp))
    have hc := (le_add_of_nonneg_right (Nat.cast_nonneg H) : (F:ℝ) ≤ F+H).trans (hC i)
    exact (show (X.val:ℝ) ≤ (F:ℝ)*X.n by exact_mod_cast hq).trans (by gcongr)
  have all (i : ℕ) : ∀ X : Model, 2*X.m ≤ X.n*2^i → (X.val:ℝ) ≤ price A i * X.n := by
    induction i with
    | zero => exact small (Nat.zero_le _)
    | succ i ih =>
      by_cases hi : i.succ ≤ cutoff
      · exact small hi
      have hi' : cutoff ≤ i := by omega
      have hci := (le_add_of_nonneg_left (Nat.cast_nonneg F) : (H:ℝ) ≤ F+H).trans (hC i)
      have h0 := (Nat.cast_nonneg H).trans hci
      intro X hd
      obtain ⟨bs, hb, hn, hv⟩ := hsplit X (i+1) hd
      have sum := sum_models bs fun Y hY ↦ finish_bag hL ((le_max_left ..).trans hi')
        ((le_max_right ..).trans hi') hci ih Y (hb Y hY)
      let w : ℝ := ((i:ℝ)+2)^2
      have hw : 0 < w := by dsimp [w]; positivity
      have sc : ((1+(i+1):ℕ):ℝ)^2 = w := by push_cast; dsimp [w]; ring
      have hbn : w*((bs.map Model.n).sum:ℝ) ≤ (w+1)*X.n := by rw [← sc]; exact_mod_cast hn
      have hvn : w*(X.val:ℝ) ≤ w*(bs.map Model.val).sum + X.n := by rw [← sc]; exact_mod_cast hv
      have su := mul_le_mul_of_nonneg_left sum hw.le
      have sn := mul_le_mul_of_nonneg_left hbn h0
      have pc := mul_le_mul_of_nonneg_right (price_succ pos.le i) (Nat.cast_nonneg X.n)
      change (price A i * (w+1)+1)*X.n ≤ w*price A (i+1)*X.n at pc
      apply le_of_mul_le_mul_left (a := w) _ hw
      linarith only [hvn,su,sn,pc]
  refine ⟨A,pos,fun X ↦ ?_⟩
  have hd := (size_bound X).trans (Nat.mul_le_mul_left X.n (Nat.lt_two_pow_self.le))
  exact (all X.n X hd).trans (mul_le_mul_of_nonneg_right (price_upper pos.le _) (Nat.cast_nonneg _))

end Ledger
end
end EG
