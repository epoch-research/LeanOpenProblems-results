import Submission.PrimeMoment
import Submission.LowHigh
import Submission.Window
import Submission.Combine
/-! Short averages: the logarithmic frequency argument. -/
noncomputable section
namespace E821
open Finset Real
variable {P : ℝ} {J R H q s U : ℕ}

lemma box_raw (P : ℝ) (m : ℤ) (D S : Finset ℕ) (hd : D ⊆ dy R) (hs : S ⊆ dy J)
    (A : ℕ → ℂ) (H q b : ℕ) : box D S A H q b (mch P m) =
    dir P S (fun _ => 1) m * (dir P D A m * dir P (slab H q b) (fun _ => 1) m) -
     ∑ d ∈ D, ∑ j ∈ S, A d * fill (d*j) H q (mch P m) := by
  simp only [box, bal, mul_sub, sum_sub_distrib]
  congr 1
  conv_rhs => rw [mul_left_comm]
  simp only [dir, one_mul, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun d h => sum_congr rfl fun j k => sum_congr rfl fun c hc => ?_
  have ha := dy_pos (hd h)
  have hb := dy_pos (hs k)
  rw [mch_mul P m (Nat.mul_pos ha hb) (dy_pos (mem_filter.mp hc).1), mch_mul P m ha hb]
  ring

lemma norm_dir (P : ℝ) (m : ℤ) (D : Finset ℕ) (A : ℕ → ℂ) :
    ‖dir P D A m‖ ≤ ∑ d ∈ D, ‖A d‖ := by
  exact norm_sum_le_of_le _ fun d _ => by simp

lemma moment_one (P : ℝ) (hp : 2 ≤ P) (D : Finset ℕ) (hd : D ⊆ dy R)
    (A : ℕ → ℂ) (ha : ∑ n ∈ D, ‖A n‖^4 ≤ P*R) : ∑ n ∈ D, ‖A n‖ ≤ P^2*R := by
  calc
    _ ≤ ∑ n ∈ D, (‖A n‖^4 + 1) := by
      refine sum_le_sum fun n _ => ?_
      rcases le_total ‖A n‖ 1 with h|h
      · linarith [pow_nonneg (norm_nonneg (A n)) 4]
      · linarith [le_self_pow₀ h (by decide : 4 ≠ 0)]
    _ ≤ P*R + R := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add ha (Nat.cast_le.mpr ((card_le_card hd).trans_eq (dy_card R)))
    _ ≤ _ := by rw [← add_one_mul]; gcongr; nlinarith

private lemma raw_ms (ok : BoxOK P J R H q s U) (D S : Finset ℕ) (hd : D ⊆ dy R)
    (hs : S ⊆ dy J) (hpr : ∀ p ∈ S, p.Prime) (A : ℕ → ℂ)
    (ha : ∑ n ∈ D, ‖A n‖^4 ≤ P*R) (b : ℕ) :
    (∑ m ∈ modes (R*H) with (U:ℤ) < |m|,
      ‖dir P S (fun _ => 1) m * (dir P D A m * dir P (slab H q b) (fun _ => 1) m)‖^2) ≤
      2 * ((R:ℝ)*J*H/P^130)^2 := by
  have hp : 2 ≤ P := by linarith [ok.hp]
  have hp0 : 0 < P := by linarith
  have hr : 0 < R := ok.hr
  have hj : 0 < J := ok.hj
  have hh : 0 < H := by have := ok.hh; omega
  have hu : P^400 ≤ U := (pow_le_pow_right₀ (show 1 ≤ P by linarith)
    (Nat.le_mul_of_pos_right 400 ok.hs)).trans ok.hu
  have hu0 : (0:ℝ) < U := lt_of_lt_of_le (by positivity) hu
  let Y := (modes (R*H)).filter fun m => (U:ℤ) < |m|
  let F m := dir P S (fun _ => 1) m
  let G m := dir P D A m * dir P (slab H q b) (fun _ => 1) m
  let Bad m := (J:ℝ)/P^150 < ‖F m‖
  change (∑ m ∈ Y, ‖F m * G m‖^2) ≤ _
  classical
  rw [← sum_filter_add_sum_filter_not Y Bad, two_mul]
  apply add_le_add
  · have hcard : ((Y.filter Bad).card : ℝ) ≤ U := le_trans (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ (filter_subset _ _)))) (prime_exc ok S hs hpr)
    refine (sum_le_card_nsmul _ _ (((J:ℝ) * (P^2*R * (H*P^2/U)))^2) ?_).trans ?_
    · intro m hm
      obtain ⟨hm,hu⟩ := mem_filter.mp (mem_filter.mp hm).1
      have hF : ‖F m‖ ≤ J := (norm_dir _ _ _ _).trans (by
        simp only [norm_one, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (card_le_card hs).trans_eq (dy_card _))
      unfold G
      rw [norm_mul,norm_mul]
      gcongr
      · exact (norm_dir ..).trans (moment_one P hp D hd A ha)
      · exact ok.hv b m hm hu
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
      grow [hp, hu]
  · have he : 4*log ((4*R*H:ℕ):ℝ) ≤ P := by
      refine le_trans ?_ ok.hlog
      have h : 4*R*H ≤ 8*R*J*H := Nat.mul_le_mul_right H (by nlinarith)
      gcongr
    calc
      _ ≤ ∑ m ∈ Y with ¬ Bad m, ((J:ℝ)/P^150)^2 * ‖G m‖^2 := by
        refine sum_le_sum fun m hm => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (not_lt.mp (mem_filter.mp hm).2) 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum]
        have hdc := dc_mean P R H (R*H) ok.hp he (by nlinarith) hr hh D (slab H q b)
          hd (filter_subset ..) A ha
        refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
          (show Y.filter (¬ Bad ·) ⊆ modes (R*H) from
            Subset.trans (filter_subset ..) (filter_subset ..)) fun _ _ _ => sq_nonneg _).trans hdc)
          (by positivity)).trans ?_
        grow [hp]

lemma triple_ms (ok : BoxOK P J R H q s U) (D S : Finset ℕ) (hd : D ⊆ dy R)
    (hs : S ⊆ dy J) (hpr : ∀ p ∈ S, p.Prime) (A : ℕ → ℂ)
    (ha : ∑ n ∈ D, ‖A n‖^4 ≤ P*R) (b : ℕ) :
    (∑ m ∈ modes (R*H), ‖box D S A H q b (mch P m)‖^2) ≤ ((R:ℝ)*J*H/P^120)^2 := by
  have hp : 2 ≤ P := by linarith [ok.hp]
  have ha' := moment_one P hp D hd A ha
  let F m := dir P S (fun _ => 1) m * (dir P D A m * dir P (slab H q b) (fun _ => 1) m)
  let G m := ∑ d ∈ D, ∑ j ∈ S, A d * fill (d*j) H q (mch P m)
  let Y := (modes (R*H)).filter fun m => (U:ℤ) < |m|
  let E := ((R:ℝ)*J*H/P^130)^2
  rw [← sum_filter_add_sum_filter_not (modes (R*H)) (fun m => |m| ≤ (U:ℤ))]
  simp only [not_le]
  refine (add_le_add (low_sq ok D S hd hs A ha' b) (show
      (∑ m ∈ Y, ‖box D S A H q b (mch P m)‖^2) ≤ 2 * (2*E+E) from ?_)).trans ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (raw_ms ok D S hd hs hpr A ha b) (high_sq ok D S hd hs A ha')) (by norm_num : (0:ℝ) ≤ 2))
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [box_raw P m D S hd hs]
    change ‖F m - G m‖^2 ≤ 2*(‖F m‖^2 + ‖G m‖^2)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖F m‖ - ‖G m‖)])
  · have hp0 : 0 < P := by linarith
    have hr : 0 < R := ok.hr
    have hj : 0 < J := ok.hj
    have hh : 0 < H := by have := ok.hh; omega
    change E+_ ≤ _
    refine le_trans (show E+2*(2*E+E) ≤ 2^3*E by nlinarith [show 0 ≤ E by unfold E; positivity]) ?_
    unfold E; grow [hp]
end E821
