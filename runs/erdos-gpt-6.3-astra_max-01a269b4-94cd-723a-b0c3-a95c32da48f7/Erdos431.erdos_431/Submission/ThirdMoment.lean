import Submission.Multiplier

/-!
# A third moment bound for every finite section

All averages are on a common grid. No sampling at reduced fractions with a
composite denominator is required in this step.
-/
namespace Erdos431
open Real Finset Filter
noncomputable section
variable {A : Set ℕ} {V W : Finset ℕ} {X N P r : ℕ}

def raised (W : Finset ℕ) (N i : ℕ) := raise (amp W N i)

theorem raised_period (W : Finset ℕ) (hn : 0 < N) (i : ℕ) :
    raised W N (i+N) = raised W N i := by
  have he (w : ℕ) : (root N ^ w) ^ N = 1 := by rw [← pow_mul,mul_comm,pow_mul,root_period hn,one_pow]
  simp [raised,amp,expSum,trig,pow_add,he]

theorem amp_sum (hN : X < N) (hW : ∀ w ∈ W, w ≤ X) (hw : W.Nonempty) :
    (∑ i ∈ range N, amp W N i ^ 2) = N := by
  have h : 0 < (#W:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  simp only [amp,expSum,div_pow,sq_sqrt h.le,← sum_div,
    trig_parseval (Nat.zero_lt_of_lt hN) W _ (fun w hw ↦ (hW w hw).trans_lt hN)]
  simp [h.ne']

theorem amp_max (W : Finset ℕ) (N i : ℕ) : amp W N i ≤ √(#W:ℝ) := by
  unfold amp
  rcases W.eq_empty_or_nonempty with hw|hw
  · simp [hw]
  rw [div_le_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hw))),mul_self_sqrt (by positivity)]
  unfold expSum trig
  apply (norm_sum_le ..).trans
  simp [norm_pow,norm_root]

private theorem raise_lip {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y) (hm : y ≤ M) :
    (raise y - raise x)^2 ≤ 4*M*(y-x)^2 := by
  have hs : √x ≤ √y := sqrt_le_sqrt h
  have hz : x ≤ √y * √x := by
    simpa [mul_self_sqrt hx] using mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)
  have hh : raise y - raise x ≤ (2*√y)*(y-x) := by
    have he := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hs)
    have he' := congrArg (fun w ↦ √x * w) (sq_sqrt hy)
    have he'' := congrArg (fun w ↦ √y * w) (sq_sqrt hx)
    unfold raise; linarith only [he,he',he'',mul_le_mul_of_nonneg_left hs hy]
  have hl : 0 ≤ raise y - raise x := sub_nonneg.mpr (mul_le_mul h hs (sqrt_nonneg _) hy)
  refine (pow_le_pow_left₀ hl hh 2).trans ?_
  rw [mul_pow,mul_pow,sq_sqrt hy]
  gcongr; norm_num

private theorem raised_variation (hX : 0 < X) (hN : X < N) (hW : ∀ w ∈ W, w ≤ X) (hw : W.Nonempty) :
    (N:ℝ) * ∑ i ∈ range N, (diff1 (raised W N) i)^2 ≤ 512 * (X:ℝ)^4 := by
  have hn := Nat.zero_lt_of_lt hN
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hc : 0 < (#W:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hw)
  have hcard : (#W:ℝ) ≤ (X:ℝ)+1 := by
    have h : W ⊆ range (X+1) := fun w hw ↦ mem_range.mpr (Nat.lt_succ_of_le (hW w hw))
    exact_mod_cast (card_le_card h).trans_eq (card_range _)
  have hmax (j : ℕ) : amp W N j ≤ 2*X :=
    (amp_max _ _ _).trans (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  let B i := ‖expSum W N (i+1) - expSum W N i‖^2
  have hu (i : ℕ) : (diff1 (raised W N) i)^2 ≤ 4*(2*(X:ℝ)) * (B i / #W) := by
    have hm : (raise (amp W N (i+1)) - raise (amp W N i))^2 ≤
        4*(2*(X:ℝ)) * (amp W N (i+1) - amp W N i)^2 := by
      rcases le_total (amp W N i) (amp W N (i+1)) with h|h
      · exact raise_lip (amp_nonneg ..) (amp_nonneg ..) h (hmax _)
      rw [sub_sq_comm,sub_sq_comm (amp W N (i+1))]
      exact raise_lip (amp_nonneg ..) (amp_nonneg ..) h (hmax _)
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold amp B
    rw [← sub_div,div_pow,sq_sqrt hc.le]
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg (_-_))]; exact abs_norm_sub_norm_le ..)) hc.le
  have ht : ∑ i ∈ range N, B i ≤ N * ((2*π*X/N)^2 * #W) := by
    simpa [B,expSum] using trig_diff_sum hn hN W (fun _ ↦ 1) hW
  have hv := sum_le_sum (s := range N) fun i _ ↦ hu i
  rw [← mul_sum,← sum_div] at hv
  refine (mul_le_mul_of_nonneg_left hv hn'.le).trans ?_
  calc
    _ ≤ N * (4*(2*(X:ℝ)) * ((N * ((2*π*X/N)^2 * #W)) / #W)) := by gcongr
    _ = 32 * π^2 * X^3 := by field_simp; ring
    _ ≤ 512 * (X:ℝ)^4 := by
      have hπ := pow_le_pow_left₀ pi_pos.le pi_le_four 2
      linarith only [mul_le_mul_of_nonneg_right hπ (by positivity : 0 ≤ (X:ℝ)^3),
        mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (X:ℝ)^3)]

private theorem raised_mass (hN : X < N) (hW : ∀ w ∈ W, w ≤ X) (hw : W.Nonempty) :
    (∑ i ∈ range N, raised W N i)^2 ≤ 4*(N:ℝ)^2 := by
  have h (i : ℕ) : raised W N i ≤ 1 + amp W N i ^ 2 := by
    unfold raised raise
    set u := amp W N i
    nlinarith [sq_sqrt (show 0 ≤ u from amp_nonneg ..),sq_nonneg (u - √u),sq_nonneg (u-1)]
  have hu := sum_le_sum (s := range N) (fun i _ ↦ h i)
  rw [sum_add_distrib,amp_sum hN hW hw,sum_const,card_range,nsmul_eq_mul,mul_one] at hu
  have hl (i : ℕ) : 0 ≤ raised W N i := mul_nonneg (amp_nonneg ..) (sqrt_nonneg _)
  linarith only [pow_le_pow_left₀ (sum_nonneg (s := range N) fun i _ ↦ hl i) hu 2]

theorem Sample.moment (h : Sample A P r V) (hp : 0 < P) (hr : 8*lsConstant^2 ≤ r)
    (hcount : (P:ℝ)^3 ≤ (r:ℝ) * (#P.primesLE:ℝ)^3) (hA : ∀ w ∈ W, w ∈ A)
    (hX : 0 < X) (hN : X < N) (hW : ∀ w ∈ W, w ≤ X) (hw : W.Nonempty)
    (hd : ∀ p ∈ P.primesLE, p ∣ N) (hab : (expense X)^2 + 1 ≤ r) :
    (∑ i ∈ range N, amp W N i ^ 3) ≤ 516 * (P:ℝ)^2 * N := by
  have hn := Nat.zero_lt_of_lt hN
  let g := raised W N
  have ht := transfer_l2 hn (raised_period W hn) hd X
  have he : (∑ i ∈ range N, (g i)^2) * ((r:ℝ)*P^2) ≤ ∑ i ∈ range N, (orbit P N g i)^2 := by
    rw [sum_mul]
    exact sum_le_sum fun i _ ↦ h.pointwise hp hr hcount hA hn hd i
  have hm := raised_mass hN hW hw
  have hv := raised_variation hX hN hW hw
  change (∑ i ∈ range N, (g i)^2) * _ ≤ _ at he
  have ha : ∑ i ∈ range N, amp W N i ^ 3 = ∑ i ∈ range N, (g i)^2 :=
    sum_congr rfl fun i _ ↦ (raise_sq (amp_nonneg W N i)).symm
  rw [ha]
  apply le_of_mul_le_mul_left _ (show 0 < (X:ℝ)^4 * N * P^2 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (X:ℝ)^4*N)
  have h₂ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (X:ℝ)^4 * P^4)
  have h₃ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (P:ℝ)^4 * N^2)
  have h₄ := mul_le_mul_of_nonneg_left hab (by positivity :
    0 ≤ (X:ℝ)^4 * P^2 * (N * ∑ i ∈ range N, (g i)^2))
  unfold g at *
  linarith only [ht,h₁,h₂,h₃,h₄]
end
end Erdos431
