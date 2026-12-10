import Submission.CuttingSample

/-! Bernoulli cutting with permanent guard objects counted in the sample complexity. -/

open Finset
namespace Erdos104.Cutting
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]

theorem count_expect_guarded {p C G : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hC : 0 ≤ C)
    (D L : T → Finset I) (hDL : ∀ t, Disjoint (D t) (L t))
    (hN : ∀ R : Finset I, (∑ t : T, if present (D t) (L t) R then 1 else 0 : ℝ) ≤
      C * (1 + G + (R.card : ℝ)) ^ 2) :
    (∑ t : T, prob p (D t) (L t)) ≤ C * ((1 + G + Fintype.card I * p)^2 + Fintype.card I * p) := by
  have h0 := count_expect p D L hDL (fun _ => 1)
  simp only [mul_one] at h0
  rw [← h0]
  calc _ ≤ ∑ R : Finset I, wt p R * (C * (1 + G + (R.card : ℝ)) ^ 2) :=
         sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hN R) (wt_nonneg hp hp' R)
       _ = C * ((1 + G)^2 * (∑ R : Finset I, wt p R) + (2 * (1 + G)) *
           (∑ R : Finset I, wt p R * R.card) + ∑ R : Finset I, wt p R * (R.card : ℝ)^2) := by
         simp_rw [mul_sum, ←sum_add_distrib, mul_sum]
         exact sum_congr rfl fun R _ => by ring
       _ ≤ _ := by
         rw [sum_wt, expect_card]
         apply mul_le_mul_of_nonneg_left _ hC
         linarith [expect_card_sq_le (I := I) p hp]

theorem bounded_cell_with_guards {X : Type*} [Fintype X] {δ C p G : ℝ} {d h : ℕ}
    (hδ : 0 < δ) (hC : 0 < C) (hp : 0 < p) (hp' : p ≤ 1)
    (hnp : 1 ≤ Fintype.card I * p) (hG : 0 ≤ G) (hGnp : G ≤ Fintype.card I * p) (hph : h * p ≤ 1/2)
    (D L : T → Finset I) (hDL : ∀ t, Disjoint (D t) (L t))
    (hD : ∀ t, (D t).card ≤ d) (H : X → Finset I) (hH : ∀ x, (H x).card ≤ h)
    (μ : T → ℝ) (hLocal : ∀ t, μ t ≤ (↑(L t).card : ℝ)^2)
    (hDense : δ * (↑(Fintype.card I) : ℝ)^2 ≤ Fintype.card X)
    (hN : ∀ R : Finset I, (∑ t : T, if present (D t) (L t) R then 1 else 0 : ℝ) ≤ C * (1 + G + (R.card:ℝ))^2)
    (hCover : ∀ R : Finset I, (∑ x : X, if Disjoint R (H x) then 1 else 0 : ℝ) ≤
      ∑ t : T, if present (D t) (L t) R then μ t else 0) :
    ∃ t : T, p * (L t).card ≤ cutoff (δ / (80*C*(2^d))) ∧ δ / (80*C) < p^2 * μ t := by
  classical
  let n : ℝ := Fintype.card I
  let m : ℝ := Fintype.card X
  let q := p/2
  let B := δ / (80*C)
  let η := δ / (80*C*(2^d))
  have hn : 0 ≤ n := by dsimp [n]; positivity
  change δ * n^2 ≤ m at hDense
  change 1 ≤ n*p at hnp
  have hnp0 : 0 < n*p := by linarith
  have hq : 0 < q := half_pos hp
  have hqp : q ≤ p := by dsimp [q]; linarith
  have hq' : q ≤ 1 := hqp.trans hp'
  have hB : 0 < B := by dsimp [B]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hηB : (2:ℝ)^d * η = B := by dsimp [η,B]; field_simp
  have hBC : B * (80*C) = δ := by dsimp [B]; field_simp
  have hcard (p' : ℝ) (h0 : 0 ≤ p') (h1 : p' ≤ p) :
      (∑ t : T, prob p' (D t) (L t)) ≤ 10*C*(n*p)^2 := by
    have hh := count_expect_guarded h0 (h1.trans hp') hC.le D L hDL hN
    change _ ≤ C * ((1+G+n*p')^2 + n*p') at hh
    change G ≤ n*p at hGnp
    have hm : n*p' ≤ n*p := mul_le_mul_of_nonneg_left h1 hn
    have hu := mul_nonneg (sub_nonneg.mpr hnp) hnp0.le
    have hs : (1+G+n*p')^2 ≤ (3*(n*p))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hbound : 0 ≤ 10*(n*p)^2 - ((1+G+n*p')^2+n*p') := by nlinarith
    exact hh.trans (by nlinarith [mul_nonneg hC.le hbound])
  have hMass : m/2 ≤ ∑ t, prob p (D t) (L t) * μ t := by
    calc _ = ∑ _ : X, (1/2:ℝ) := by dsimp [m]; simp; ring
         _ ≤ ∑ x : X, (1-p)^(H x).card := by
               refine sum_le_sum fun x _ => ?_
               have h0 := one_add_mul_le_pow (a := -p) (show -2 ≤ -p by linarith) (H x).card
               have h1 : ((H x).card:ℝ)*p ≤ h*p := by gcongr; exact_mod_cast hH x
               rw [sub_eq_add_neg]; linarith
         _ = _ := (avoidance_expect p H).symm
         _ ≤ _ := by
               rw [← count_expect p D L hDL]
               exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hCover R) (wt_nonneg hp.le hp' R)
  by_contra! hf
  have hsingle (t : T) : p^2 * (prob p (D t) (L t) * μ t) ≤
      B * (prob p (D t) (L t) + prob q (D t) (L t)) := by
    have hprob₁ := prob_nonneg hp.le hp' (D t) (L t)
    have hprob₂ := prob_nonneg hq.le hq' (D t) (L t)
    by_cases hgood : p * (L t).card ≤ cutoff η
    · have hs : p^2 * μ t ≤ B := hf t hgood
      nlinarith [mul_le_mul_of_nonneg_right hs hprob₁, mul_nonneg hB.le hprob₂]
    · let x := p * (L t).card
      have hx : cutoff η ≤ x := le_of_lt <| lt_of_not_ge hgood
      have hexp := cutoff_spec hη hx
      have hpow : (2 : ℝ) ^ (D t).card ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (hD t)
      have hdec : prob p (D t) (L t) ≤ 2^d * Real.exp (-(x/2)) * prob q (D t) (L t) :=
        (prob_decay hp hp' _ _).trans (by gcongr)
      calc _ ≤ x^2 * prob p (D t) (L t) := by
                dsimp [x]; nlinarith [mul_le_mul_of_nonneg_right (hLocal t) (mul_nonneg (sq_nonneg p) hprob₁)]
           _ ≤ x^2 * (2^d * Real.exp (-(x/2)) * prob q (D t) (L t)) :=
                mul_le_mul_of_nonneg_left hdec (sq_nonneg _)
           _ = (2^d * (x^2 * Real.exp (-(x/2)))) * prob q (D t) (L t) := by ring
           _ ≤ (2^d * η) * prob q (D t) (L t) := by gcongr
           _ ≤ _ := by rw [hηB]; nlinarith [mul_nonneg hB.le hprob₁]
  have hub := sum_le_sum (s:=univ) (fun t _ => hsingle t)
  simp only [←mul_sum, sum_add_distrib] at hub
  have hmain := calc p^2 * (m/2) ≤ p^2 * ∑ t, prob p (D t) (L t) * μ t :=
                       mul_le_mul_of_nonneg_left hMass (sq_nonneg p)
                     _ ≤ _ := hub
                     _ ≤ B * (10*C*(n*p)^2 + 10*C*(n*p)^2) :=
                        mul_le_mul_of_nonneg_left (add_le_add (hcard p hp.le le_rfl) (hcard q hq.le hqp)) hB.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hDense) (sq_nonneg p),
    congrArg (fun a => a*(n*p)^2) hBC, mul_pos hδ (sq_pos_of_pos hnp0)]

end Erdos104.Cutting
