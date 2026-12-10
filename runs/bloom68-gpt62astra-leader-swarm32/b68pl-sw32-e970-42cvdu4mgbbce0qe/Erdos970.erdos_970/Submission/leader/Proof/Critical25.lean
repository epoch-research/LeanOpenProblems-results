import Submission.Proof.Actual25

/-! Converting an integral consecutive-interval Selberg bound to the real
endpoint needed in the normalized true-price recurrence. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Stability25 Contract1 Real Finset
open scoped BigOperators Classical
namespace Actual25

def intRough (z H:ℕ) (a:ℤ) : Finset ℤ :=
  (Ico a (a+H)).filter fun b=>∀p∈z.primesLE, ¬ (p:ℤ)∣b

def Critical : Prop := ∃ C > (0:ℝ), ∀ (z R H:ℕ) (a:ℤ),
  4 ≤ R → R^2 ≤ H → R ≤ z → C < log R → (↑(intRough z H a).card:ℝ) ≤ H/(log R-C)

private lemma int_cover (z:ℕ) (a X:ℝ) :
  rough z a X ⊆ intRough z (⌈X⌉₊+1) (⌊a⌋+1) := by
  intro x hx;rw [mem_rough] at hx;rw [intRough,mem_filter,mem_Ico]
  refine ⟨⟨?_,?_⟩,hx.2⟩
  · have h := Int.floor_lt.mpr hx.1.1;omega
  · have h := hx.1.2
    apply (Int.cast_lt (R:=ℝ)).mp
    push_cast; linarith [Int.lt_floor_add_one a,Nat.le_ceil X]

private lemma obs_nn (z:ℕ) (t a:ℝ) : 0 ≤ obs z t a := by unfold obs;positivity
private lemma obs_small (z:ℕ) (t a:ℝ) (ht:1 ≤ t) : obs z t a ≤ 2 := by
  have hsub : rough z a (exp t) ⊆ rough 0 a (exp t) := by intro x hx; rw [mem_rough] at *; simpa using hx.1
  have h0 := (abs_le.mp (discrepancy 0 a (exp t) (exp_pos _).le)).2
  simp [volume] at h0
  unfold obs;rw [div_le_iff₀ (exp_pos _)]
  linarith [(show (↑(rough z a (exp t)).card:ℝ) ≤ ↑(rough 0 a (exp t)).card by exact_mod_cast card_le_card hsub),add_one_le_exp t]

/-- Ordinary integer Selberg at radius `R` gives a uniform `O(1/t²)`
subcritical endpoint even for a real phase and length `exp t`. -/
theorem real_BT (hBT:Critical) (K:ℝ) (hK:0<K) : ∃ B > (0:ℝ),
    ∀ (z:ℕ) (a t:ℝ), 4 ≤ z → 1 ≤ t → t/2 ≤ log z+K → t^2*(obs z t a - 2/t) ≤ B := by
  obtain ⟨C,hC,hbt⟩ := hBT
  let D := K+C+1
  let T := 4*(D+10)
  have hD : 0<D := by dsimp [D];positivity
  have hT : 0<T := by dsimp [T];positivity
  refine ⟨8*(D+1)+2*T^2,by positivity,?_⟩
  intro z a t hz ht hzt
  have htp : 0<t := by linarith
  by_cases hlarge : T ≤ t
  · let X := exp t
    let x := exp (t/2-K)
    let H := ⌈X⌉₊+1
    let R := ⌊x⌋₊
    have hX : 0<X := exp_pos _
    have hx : 0<x := exp_pos _
    have hXH : X ≤ (H:ℝ) := by dsimp [H];push_cast; linarith [Nat.le_ceil X]
    have hHX : (H:ℝ) ≤ X+2 := by dsimp [H];push_cast; linarith [Nat.ceil_lt_add_one hX.le]
    have hsmall : 4 ≤ R := by
      rw [Nat.le_floor_iff hx.le];norm_num
      have h := add_one_le_exp (t/2-K);dsimp [T,D] at hlarge;dsimp [x];linarith
    have hRp : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
    have hzR : R ≤ z := Nat.floor_le_of_le (show x ≤ z from (exp_le_exp.mpr (show t/2-K ≤ log z by linarith)).trans_eq (exp_log (by exact_mod_cast (show 0<z by omega))))
    have hR2 : R^2 ≤ H := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_pow];calc (R:ℝ)^2 ≤ x^2 := by gcongr; exact Nat.floor_le hx.le
                              _ = exp (t/2-K+(t/2-K)) := by rw [exp_add,pow_two]
                              _ ≤ X := exp_le_exp.mpr (by linarith)
                              _ ≤ _ := hXH
    have hRmin : x/2 ≤ (R:ℝ) := by
      have h := Nat.lt_floor_add_one x
      have h' : 2 ≤ x := by dsimp [x]; dsimp [T,D] at hlarge;linarith [add_one_le_exp (t/2-K)]
      dsimp [R];linarith
    have hLR : t/2-K-1 ≤ log R := by
      have h := log_le_log (by positivity:0<x/2) hRmin
      rw [log_div hx.ne' (by norm_num),show log x=t/2-K by simp [x]] at h
      linarith [log_two_lt_d9]
    have htD : 4*D ≤ t := by dsimp [T] at hlarge;linarith
    have hden : 0<t/2-D := by linarith
    have hden' : t/2-D ≤ log R-C := by dsimp [D];linarith
    have hBTroot := hbt z R H (⌊a⌋+1) hsmall hR2 hzR (by linarith)
    have hcast : (↑(rough z a X).card:ℝ) ≤ ↑(intRough z H (⌊a⌋+1)).card := by exact_mod_cast card_le_card (int_cover z a X)
    have hfudge : (X+2)/X ≤ 1+2/t := by
      rw [add_div,div_self hX.ne']; gcongr;dsimp [X];linarith [add_one_le_exp t]
    have hcap : obs z t a ≤ (1+2/t)/(t/2-D) :=
      calc _ ≤ ((H:ℝ)/(log R-C))/X := div_le_div_of_nonneg_right (hcast.trans hBTroot) hX.le
           _ ≤ ((X+2)/(t/2-D))/X := div_le_div_of_nonneg_right (div_le_div₀ (by positivity) hHX hden hden') hX.le
           _ = ((X+2)/X)/(t/2-D) := div_right_comm ..
           _ ≤ _ := div_le_div_of_nonneg_right hfudge hden.le
    have hmain : t^2*(obs z t a - 2/t) ≤ 8*(D+1) :=
      calc _ ≤ t^2*(((1+2/t)/(t/2-D))-2/t) := mul_le_mul_of_nonneg_left (sub_le_sub_right hcap _) (sq_nonneg _)
           _ = ((2+2*D)*t)/(t/2-D) := by field_simp [hden.ne', show t-D*2≠0 by linarith, show t-2*D≠0 by linarith];ring
           _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith [mul_nonneg (by linarith : 0 ≤ D+1) (sub_nonneg.mpr htD)])
    linarith [sq_nonneg T]
  · have hcap := obs_small z t a ht
    have hmain : t^2*(obs z t a-2/t) ≤ 2*T^2 := by
      calc _ ≤ t^2*2 := mul_le_mul_of_nonneg_left (by linarith [div_nonneg (by norm_num:0 ≤ (2:ℝ)) htp.le]) (sq_nonneg _)
           _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ T-t) (by linarith : 0 ≤ t+T)]
    linarith

end Actual25
