import Submission.AvProfit
import Submission.AvGap

/-!
# Zero as a limit point of normalized consecutive prime gaps

We use `k` translated linear forms with a common dilation. The dilation may
be taken to grow slower than the logarithm. Averaging over it is what allows
the use of the real-valued primitive test estimates for the small moduli.
-/

open Finset Real Filter
open scoped Topology
noncomputable section
namespace Erdos5.Av

variable {k l w z W Q R T : ℕ} {x : Chart k}

private theorem dilation (W k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∃ T : ℕ, 0 < T ∧ W*k*T ≤ Q^150 ∧
      (W:ℝ)*k*T ≤ ε * log (↑(Q^150) : ℝ) ∧ (log (log Q))^((budget k)^2+3) ≤ sqrt T := by
  let δ := min ε 1 / ((W:ℝ)*k + 1)
  have hd : 0 < δ := by unfold δ; positivity
  let n := (budget k)^2+3
  have hlim : Tendsto (fun Q : ℕ => log Q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually ((isLittleO_pow_log_id_atTop (n := n*2)).def (half_pos hd)),
    hlim.eventually_ge_atTop (2/δ), hlim.eventually_gt_atTop 1] with Q ha hb hc
  let T := ⌈(log (log Q))^(n*2)⌉₊
  have hpos := log_pos hc
  have hl : 0 < log Q := by linarith
  have ht : 0 < T := Nat.ceil_pos.mpr (by positivity)
  have hT : (T:ℝ) ≤ δ * log Q := by
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos (pow_pos hpos (n*2)), abs_of_pos hl] at ha
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ (log (log Q))^(n*2))).le.trans ?_
    linarith only [ha, (div_le_iff₀ hd).mp hb]
  have hcost : (W:ℝ)*k*T ≤ min ε 1 * log Q := by
    apply le_trans (mul_le_mul_of_nonneg_left hT (by positivity))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    calc
      _ ≤ ((W:ℝ)*k + 1) * δ := by gcongr; linarith
      _ = min ε 1 := mul_div_cancel₀ _ (by positivity)
  refine ⟨T,ht,?_,?_,?_⟩
  · have hn : (W:ℝ)*k*T ≤ Q := by
      refine hcost.trans ?_
      have h := mul_le_mul_of_nonneg_right (min_le_right ε (1:ℝ)) hl.le
      linarith only [h,log_le_self (Nat.cast_nonneg Q)]
    exact (show W*k*T ≤ Q by exact_mod_cast hn).trans (Nat.le_self_pow (by decide) _)
  · rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
    linarith only [hcost, mul_le_mul_of_nonneg_right (min_le_left ε (1:ℝ)) hl.le, mul_pos he hl]
  · apply le_sqrt_of_sq_le
    rw [← pow_mul]
    exact Nat.le_ceil _

namespace SiteScale
variable (H : SiteScale w z k l)
include H

theorem favorable (hl : 10000000000000 ≤ l) (he : R = z^(spanPower k l)) (hq : R^2 = Q) :
    log (↑(Q^200) : ℝ) * (3 * Sift.den w * quad w z l) < (k:ℝ) * lin w z l ^ 2 / 40 := by
  obtain ⟨hlow,_,hhigh,_⟩ := level_bounds H.size H.base H.len
  have hz : 0 < log z := log_pos (Nat.one_lt_cast.mpr (H.size.trans H.base))
  have hd := Sift.den_pos w
  have hk := H.width_pos
  have hl' : (10000000000000:ℝ) ≤ l := by exact_mod_cast hl
  have ht : 0 < (l:ℝ) := by linarith
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat, radius_log he hq, spanPower]
  push_cast
  calc
    _ ≤ 200 * (2 * (100000 * k * l) * log z) * (3 * Sift.den w * (500 * Sift.den w * log z)) := by gcongr
    _ < (k:ℝ) * (l * Sift.den w * log z / 2)^2 / 40 := by
      linarith only [mul_pos (show (0:ℝ) < l - 9600000000000 by linarith)
        (show (0:ℝ) < k * l * Sift.den w ^ 2 * log z ^ 2 by positivity)]
    _ ≤ _ := by gcongr

theorem weight_upper (hx : ∀ p ∈ zone w z l, Marks p k (fun i => primorial w*i) (x p))
    (hr : 2 ≤ R) (hq : R^2 = Q) (hcost : (primorial w:ℝ) * tax k l ≤ Q * Sift.den w)
    (hlo : 1 ≤ quad w z l) (ht : 0 < T) :
    (∑ t ∈ Icc 1 T, worth w (Q^200) (fun n => (total x (zone w z l) z R l n t)^2)) / T ≤
      3 * (Q:ℝ)^200 * Sift.den w * quad w z l ^ k := by
  have hd := Sift.den_pos w
  have hq' : 1 ≤ (Q:ℝ) := Nat.one_le_cast.mpr (by rw [← hq]; exact one_le_pow₀ (by omega))
  have hqk : 1 ≤ quad w z l ^ k := one_le_pow₀ hlo
  have hcost' : (primorial w:ℝ) * (R:ℝ)^10 * tax k l ≤ (Q:ℝ)^200 * Sift.den w * quad w z l ^ k := by
    have hpow : (R:ℝ)^10 = (Q:ℝ)^5 := by rw [← hq, Nat.cast_pow, ← pow_mul]
    rw [hpow, mul_right_comm]
    calc
      _ ≤ (Q * Sift.den w : ℝ) * (Q:ℝ)^5 := by gcongr
      _ = (Q:ℝ)^6 * Sift.den w := by ring
      _ ≤ (Q:ℝ)^200 * Sift.den w := by gcongr; norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hqk
  rw [div_le_iff₀ (Nat.cast_pos.mpr ht), mul_comm _ (T:ℝ)]
  refine le_trans (sum_le_card_nsmul _ _ _ fun t _ => H.worth_total hx hr (Q^200) t) ?_
  simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [hcost']

private theorem strict (hx : ∀ p ∈ zone w z l, Marks p k (fun i => primorial w*i) (x p))
    (hr : 2 ≤ R) (hq : R^2 = Q) (he : R = z^(spanPower k l))
    (hl : 10000000000000 ≤ l) (hcost : (primorial w:ℝ) * tax k l ≤ Q * Sift.den w)
    (hlo : 1 ≤ quad w z l) (ht : 0 < T)
    (hp : ∀ j : Fin k, (Q:ℝ)^200 * model w z k l / 40 ≤
        gainSum (Q^150) (Q^200) (fun i => primorial w*i) T j (fun n t => (total x (zone w z l) z R l n t)^2)) :
    let f := fun n t => (total x (zone w z l) z R l n t)^2
    log (↑(Q^200) : ℝ) * ((∑ t ∈ Icc 1 T, worth w (Q^200) (fun n => f n t)) / T) <
      ∑ j : Fin k, gainSum (Q^150) (Q^200) (fun i => primorial w*i) T j f := by
  have hh := H.weight_upper hx hr hq hcost hlo ht
  have hq0 : 0 < Q := hq ▸ pow_pos (by omega) _
  have hqp : 0 < quad w z l := zero_lt_one.trans_le hlo
  have h := mul_lt_mul_of_pos_right (H.favorable hl he hq)
    (show 0 < (Q:ℝ)^200 * quad w z l^(k-1) by positivity)
  have hk := H.width_pos
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (log_natCast_nonneg _)) ?_
  refine lt_of_lt_of_le ?_ (sum_le_sum (fun j _ => hp j))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, model,
    show quad w z l ^ k = quad w z l ^ (k-1) * quad w z l by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
  linarith only [h]

end SiteScale

private theorem charts {P : Finset ℕ} (hk : 1 ≤ k)
    (hp : ∀ p ∈ P, p.Prime ∧ w < p ∧ k < p) (hw : 4*k ≤ w) :
    ∃ x : Chart k, ∀ p ∈ P, Marks p k (fun i => primorial w*i) (x p) := by
  have h (p : ℕ) (h : p ∈ P) : ∃ y, Marks p k (fun i => primorial w*i) y := by
    obtain ⟨ha,hb,_⟩ := hp p h
    exact marks hk (hw.trans_lt hb) <|
      ha.coprime_iff_not_dvd.mpr (fun he => hb.not_ge (ha.dvd_primorial_iff.mp he))
  choose! x hx using h
  exact ⟨x,hx⟩

/-- Choose the scale last, with the dimension and all error tolerances fixed. -/
private theorem weights {ε : ℝ} (he : 0 < ε) (Y : ℕ)
    (k l : ℕ) (hl : 10000000000000 ≤ l) (hk : 2^l ≤ k) :
    ∃ w V X T : ℕ, Y ≤ V ∧ primorial w*k*T ≤ V ∧ 2*w ≤ V ∧ 0 < T ∧
      (primorial w:ℝ)*k*T ≤ ε * log V ∧ V ≤ X ∧
      ∃ f : ℕ → ℕ → ℝ, (∀ n t, 0 ≤ f n t) ∧
        log X * ((∑ t ∈ Icc 1 T, worth w X (fun n => f n t)) / T) <
          ∑ j : Fin k, gainSum V X (fun i => primorial w*i) T j f := by
  have hk0 : 0 < k := (Nat.two_pow_pos l).trans_le hk
  have hl0 : 0 < l := by omega
  obtain ⟨w,hw1,hw2,hw3,hw⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop (4*k)).and
    ((eventually_ge_atTop ((budget k)^2)).and (prod_estimates k l)))).exists
  let B := SiteScale.rate w k l
  have hd := Sift.den_pos w
  have hb : 0 < B := by unfold B SiteScale.rate spanPower; positivity
  have hlog : Tendsto (fun Q : ℕ => log Q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ Q : ℕ in atTop, Y ≤ Q ∧ 2*w ≤ Q ∧ 1 ≤ B * log Q ∧
      (primorial w:ℝ) * tax k l ≤ Q * Sift.den w := by
    filter_upwards [eventually_ge_atTop Y, eventually_ge_atTop (2*w),
      hlog.eventually_ge_atTop (1/B),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((primorial w:ℝ)*tax k l / Sift.den w)] with Q hY hw h1 h2
    exact ⟨hY,hw, (div_le_iff₀' hb).mp h1, (div_le_iff₀ hd).mp h2⟩
  have hn : 0 < spanPower k l := by unfold spanPower; positivity
  have ht : Tendsto (fun z : ℕ => (z^(spanPower k l))^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_pow_atTop hn.ne')
  obtain ⟨z,hz,⟨hY,h2w,hb',hcost⟩,⟨T,hT,hrow,hsmall,hmin⟩,hp⟩ :=
    ((eventually_ge_atTop w).and (ht.eventually (hbig.and
      ((dilation (primorial w) k he).and (profit hk0 hl0 hw3))))).exists
  let R := z^(spanPower k l)
  let Q := R^2
  have H : SiteScale w z k l := ⟨hw z hz, hw1, by omega, hz, hl0, hk⟩
  have hr : 1 < R := Nat.one_lt_pow hn.ne' (hw1.trans hz)
  have hq : 1 ≤ Q := one_le_pow₀ hr.le
  have hqv : Q ≤ Q^150 := Nat.le_self_pow (by decide) _
  obtain ⟨x,hx⟩ := charts hk0 H.zone_primes hw2
  refine ⟨w,Q^150,Q^200,T,hY.trans hqv,hrow,h2w.trans hqv,hT,hsmall,
    Nat.pow_le_pow_right hq (by decide), fun n t => (total x (zone w z l) z R l n t)^2,
    fun _ _ => sq_nonneg _,?_⟩
  exact H.strict hx hr rfl rfl hl hcost (hb'.trans (H.levels_min (R := R) rfl rfl).1)
    hT (hp H rfl rfl hr hx (fun j => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ j.isLt.le)).trans hrow) hT hmin)

end Erdos5.Av

namespace Erdos5

/-- The normalized consecutive prime gaps have a subsequence tending to zero. -/
theorem zero_gap_limit : ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop (𝓝 0) := by
  apply Av.gap_zero
  intro ε he Y
  obtain ⟨l,hl⟩ := exists_gt (10000000000000 : ℕ)
  obtain ⟨k,hk⟩ := exists_gt (2^l : ℕ)
  exact ⟨k, Av.weights he Y k l hl.le hk.le⟩

end Erdos5
