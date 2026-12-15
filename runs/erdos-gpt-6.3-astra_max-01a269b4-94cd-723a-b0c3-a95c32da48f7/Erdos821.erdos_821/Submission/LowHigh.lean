import Submission.Scale
import Submission.Drift

/-! Mean square bounds for the low modes of `bal` and the high modes of `fill`. -/
noncomputable section
namespace E821
open Finset Real

theorem mode_harm (T : ℕ) (ht : 1 ≤ T) :
    (∑ m ∈ modes T, (1+|(m:ℝ)|)⁻¹) ≤ 4*(1+Real.log T) := by
  have h : (∑ n ∈ range T, (1+(n:ℝ))⁻¹) ≤ 1 + log T := by
    simpa [harmonic, add_comm] using harmonic_le_one_add_log T
  let E := ({true,false} : Finset Bool) ×ˢ range (T+1)
  let f (x : Bool × ℕ) : ℤ := if x.1 then x.2 else -(x.2:ℤ)
  have sub : modes T ⊆ E.image f := by
    intro m hm
    obtain ⟨hl,hr⟩ := mem_Icc.mp hm
    by_cases hm' : 0 ≤ m
    · exact mem_image.mpr ⟨(true,m.toNat), by simp [E]; omega, by simp [f]; omega⟩
    · exact mem_image.mpr ⟨(false,(-m).toNat), by simp [E]; omega, by simp [f]; omega⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  simp [E, sum_product, f, sum_range_succ]
  have hi := inv_le_one_of_one_le₀ (show (1:ℝ) ≤ 1 + T by simp)
  linarith [log_nonneg (Nat.one_le_cast.mpr ht : (1:ℝ) ≤ T)]

variable {P : ℝ} {J R H q s U : ℕ}

private lemma u_lower (ok : BoxOK P J R H q s U) : P^400 ≤ (U:ℝ) :=
  (pow_le_pow_right₀ (show 1 ≤ P by linarith [ok.hp])
    (Nat.le_mul_of_pos_right 400 ok.hs)).trans ok.hu

/-- Sum a pointwise bound after reserving a harmonic weight in the mode. -/
private lemma weighted_sq (ok : BoxOK P J R H q s U) (D S : Finset ℕ) (hs : S ⊆ dy J)
    (A : ℕ → ℂ) (ha : ∑ n ∈ D, ‖A n‖ ≤ P^2*R)
    (M : Finset ℤ) (hm : M ⊆ modes (R*H)) (F : ℤ → ℕ → ℂ)
    (h : ∀ m ∈ M, ∃ B : ℝ, 0 ≤ B ∧ B^2 * (1+|(m:ℝ)|) ≤ (H:ℝ)^2/P^300 ∧
      ∀ d ∈ D, ∀ j ∈ S, ‖F m (d*j)‖ ≤ B) :
    (∑ m ∈ M, ‖∑ d ∈ D, ∑ j ∈ S, A d * F m (d*j)‖^2) ≤ ((R:ℝ)*J*H/P^130)^2 := by
  have hp : 0 < P := by linarith [ok.hp]
  have hr : 0 < R := ok.hr
  have hj : 0 < J := ok.hj
  have hh : 0 < H := by have := ok.hh; omega
  have hc : (S.card:ℝ) ≤ J := by exact_mod_cast (card_le_card hs).trans_eq (dy_card J)
  have hl : (∑ m ∈ M, (1+|(m:ℝ)|)⁻¹) ≤ 2*P := by
    refine (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)).trans
      ((mode_harm _ (Nat.mul_pos hr hh)).trans ?_)
    have ht : ((R*H:ℕ):ℝ) ≤ ((8*R*J*H:ℕ):ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right H (show R ≤ 8*R*J by nlinarith)
    linarith [log_le_log (by positivity) ht, ok.hlog, ok.hp]
  calc
    _ ≤ ∑ m ∈ M, (P^2*R*J)^2 * ((H:ℝ)^2/P^300 * (1+|(m:ℝ)|)⁻¹) := by
      refine sum_le_sum fun m hm' => ?_
      obtain ⟨B,hB,hb,hf⟩ := h m hm'
      calc
        _ ≤ (P^2*R*J*B)^2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          calc
            _ ≤ ∑ d ∈ D, ∑ _j ∈ S, ‖A d‖ * B := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
              refine (norm_sum_le _ _).trans (sum_le_sum fun j hj' => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hf d hd j hj') (norm_nonneg _)
            _ = (∑ d ∈ D, ‖A d‖) * S.card * B := by
              simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]; ring
            _ ≤ _ := by gcongr
        _ ≤ _ := by
          rw [mul_pow, ← div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hb) (sq_nonneg _)
    _ ≤ (P^2*R*J)^2 * ((H:ℝ)^2/P^300 * (2*P)) := by
      rw [← mul_sum, ← mul_sum]
      gcongr
    _ ≤ _ := by grow [show 2 ≤ P by linarith [ok.hp]]

theorem low_sq (ok : BoxOK P J R H q s U) (D S : Finset ℕ) (hd : D ⊆ dy R) (hs : S ⊆ dy J)
    (A : ℕ → ℂ) (ha : ∑ n ∈ D, ‖A n‖ ≤ P^2*R) (b : ℕ) :
    (∑ m ∈ modes (R*H) with |m| ≤ (U:ℤ), ‖box D S A H q b (mch P m)‖^2) ≤
      ((R:ℝ)*J*H/P^130)^2 := by
  have hp : 1 ≤ P := by linarith [ok.hp]
  have hp' : 0 < P := by linarith
  have hh : 0 < H := by have := ok.hh; omega
  have hq : 0 < q := ok.hq
  have hu := u_lower ok
  have hu1 : (1:ℝ) ≤ U := (one_le_pow₀ hp).trans hu
  have hu0 : (0:ℝ) < U := by linarith
  have huH : (U:ℝ)^5 ≤ H := by exact_mod_cast ok.hu'
  refine weighted_sq ok D S hs A ha _ (filter_subset ..) (fun m a => bal a H q b (mch P m)) ?_
  intro m hm
  have ht : |(m:ℝ)| ≤ U := by exact_mod_cast (mem_filter.mp hm).2
  refine ⟨100*q*(1+|(m:ℝ)|), by positivity, ?_, fun d hd' j hj =>
    bal_low P m _ H q b hp (Nat.mul_pos (dy_pos (hd hd')) (dy_pos (hs hj))) hh hq⟩
  have hm' : 1+|(m:ℝ)| ≤ 2*U := by linarith
  grow [show 2 ≤ P by linarith [ok.hp], show 100 ≤ P by linarith [ok.hp], ok.hq', hu, huH, hm']

theorem high_sq (ok : BoxOK P J R H q s U) (D S : Finset ℕ) (hd : D ⊆ dy R) (hs : S ⊆ dy J)
    (A : ℕ → ℂ) (ha : ∑ n ∈ D, ‖A n‖ ≤ P^2*R) :
    (∑ m ∈ modes (R*H) with (U:ℤ) < |m|,
      ‖∑ d ∈ D, ∑ j ∈ S, A d * fill (d*j) H q (mch P m)‖^2) ≤ ((R:ℝ)*J*H/P^130)^2 := by
  have hp : 0 < P := by linarith [ok.hp]
  have hh : 0 < H := by have := ok.hh; omega
  have hu := u_lower ok
  have hu1 : (1:ℝ) ≤ U := (one_le_pow₀ (show 1 ≤ P by linarith [ok.hp])).trans hu
  have hu0 : (0:ℝ) < U := by linarith
  refine weighted_sq ok D S hs A ha _ (filter_subset ..) (fun m a => fill a H q (mch P m)) ?_
  intro m hm
  obtain ⟨hm,ht⟩ := mem_filter.mp hm
  have hmx : (U:ℝ) < |(m:ℝ)| := by exact_mod_cast ht
  have hpos := hu0.trans hmx
  refine ⟨P^2*H/|(m:ℝ)|, by positivity, ?_, ?_⟩
  · have hm' : 1+|(m:ℝ)| ≤ 2*|(m:ℝ)| := by linarith
    grow [show 2 ≤ P by linarith [ok.hp], hu, hmx, hm']
  intro d hd' j hj
  have hj' := dy_pos (hs hj)
  have hn : m ≠ 0 := by rintro rfl; simp at hpos
  refine fill_high P m _ H q ok.hp (Nat.mul_pos (dy_pos (hd hd')) hj') hh ok.hq hn ?_
  have hrt : |(m:ℝ)| ≤ (R:ℝ)*H := by exact_mod_cast abs_le.mpr (mem_Icc.mp hm)
  have hdj := (mem_Ico.mp (hd hd')).1.trans (Nat.le_mul_of_pos_right d hj')
  exact hrt.trans (by exact_mod_cast Nat.mul_le_mul_right H hdj)

end E821
