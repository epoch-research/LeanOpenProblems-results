import Submission.PtUpper
import Submission.PtCount
import Submission.PtProfit

/-!
# Forcing a pair at the selected sites

The bound for the extra sieve is uniform in the placement of the sites. A
short enough window makes the loss from possible intervening primes smaller
than the excess of the prime gain over the total weight.
-/

open Filter Finset Real
noncomputable section
namespace Erdos5.Av

private lemma balance {k C X Y L D E A : ℝ} (_hk : 0 ≤ k) (hX : 0 ≤ X)
    (_hL : 0 ≤ L) (hd : 0 ≤ D) (ha : 0 < A)
    (hY : k*Y ≤ X/16) (hs : k*C*L ≤ A/4) (he : (1+k+k*L)*E ≤ X*D/2) :
    2*X*D + E + k*(2*Y*D + E + (C*X*D*L/A + L*E)) ≤ 3*X*D := by
  have hm : k * (C*X*D*L/A) ≤ X*D/4 := by
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hX hd)]
  linarith only [he,hm, mul_le_mul_of_nonneg_right hY hd,mul_nonneg hX hd]

variable {k l w z X Y L V M T Q R : ℕ} {x : Chart k} {W : ℕ → ℕ}

private theorem small_error {E D : ℝ} (hq : 2 ≤ Q) (hk : k ≤ Q) (hl : L ≤ Q^150)
    (he : 0 ≤ E) (hd : 0 ≤ D) (hb : E ≤ (Q:ℝ)^6*D) :
    (1+(k:ℝ)+k*L)*E ≤ (Q:ℝ)^200 * D / 2 := by
  have hq2 : 2 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (Q:ℝ) := by linarith
  have h1 : (1:ℝ)+(k:ℝ)+k*L ≤ 3*(Q:ℝ)^151 := by
    have h2 : (k:ℝ) ≤ Q := Nat.cast_le.mpr hk
    have h3 : (L:ℝ) ≤ (Q:ℝ)^150 := by exact_mod_cast hl
    have h4 : (k:ℝ)*L ≤ (Q:ℝ)^151 := by
      rw [show 151 = 150+1 from rfl, pow_succ, mul_comm _ (L:ℝ)]
      gcongr
    linarith only [h2,h4,hq1,le_self_pow₀ hq1 (by decide : 151 ≠ 0)]
  calc
    _ ≤ 3*(Q:ℝ)^151 * ((Q:ℝ)^6 * D) := by gcongr
    _ = 6 * (Q:ℝ)^157 * D / 2 := by ring
    _ ≤ (Q:ℝ)^43 * (Q:ℝ)^157 * D / 2 := by
      have h6 : (6:ℝ) ≤ (Q:ℝ)^43 := le_trans (by norm_num : (6:ℝ) ≤ 2^43) (by gcongr)
      gcongr
    _ = _ := by rw [← pow_add]

private lemma gain_strict (H : SiteScale w z k l) (hl : 10000000000000 ≤ l)
    (he : R = z^(spanPower k l)) (hq : R^2 = Q)
    (hp : ∀ j : Fin k, (Q:ℝ)^200 * model w z k l / 40 ≤
        intGain (Q^150) (Q^200) W M T j (fun n t => (total x (zone w z l) z R l n t)^2)) :
    log (↑(Q^200) : ℝ) * (3 * (Q:ℝ)^200 * (Sift.den w * quad w z l ^ k)) <
      ∑ j : Fin k, intGain (Q^150) (Q^200) W M T j (fun n t => (total x (zone w z l) z R l n t)^2) := by
  have hz : 0 < log z := log_pos (Nat.one_lt_cast.mpr (H.size.trans H.base))
  have hd := Sift.den_pos w
  have hqp := lt_of_lt_of_le (by positivity) (level_bounds H.size H.base H.len).2.1
  have hz0 : 0 < z := (by decide : 0 < 2).trans_le (H.size.trans H.base)
  have hq0 : 0 < Q := by rw [← hq, he]; positivity
  have h := mul_lt_mul_of_pos_right (H.favorable hl he hq)
    (show 0 < (Q:ℝ)^200 * quad w z l^(k-1) by positivity)
  refine lt_of_lt_of_le ?_ (sum_le_sum (fun j _ => hp j))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, model,
    show quad w z l ^ k = quad w z l ^ (k-1) * quad w z l by
      rw [← pow_succ, Nat.sub_add_cancel H.width_pos]]
  linarith only [h]

theorem sites_found (k l : ℕ) (hl : 10000000000000 ≤ l) (hk : 2^l ≤ k) :
    ∃ d : ℝ, 0 < d ∧ ∀ M : ℕ, 0 < M → ∀ᶠ w : ℕ in atTop, ∀ᶠ z : ℕ in atTop,
    let R := z^(spanPower k l)
    let Q := R^2
    let X := Q^200
    ∀ {W : ℕ → ℕ} {x : Chart k} {T : ℕ},
      (∀ p ∈ zone w z l, Marks p k W (x p)) → (∀ i : Fin k, primorial w ∣ W i.val) →
      (∀ i j : Fin k, W i.val = W j.val → i = j) →
      0 < T → (log (log Q))^((budget k)^2+3) ≤ sqrt T →
      (∀ t ∈ times M T, ∀ i : Fin k, (↑(W i.val*t):ℝ) ≤ 2*d * log X) →
      Found k (X/(16*k)) X M T W := by
  obtain ⟨C,hC,hc⟩ := extra_bound k l
  have hk' : 0 < k := (Nat.two_pow_pos l).trans_le hk
  have hl' : 0 < l := by omega
  let N := spanPower k l
  have hn : 0 < N := by unfold N spanPower; positivity
  let d := 1 / (3200*(k*C+1)*N)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro M hm
  filter_upwards [interval_profit hk' hl' hm, prod_estimates k l,
    eventually_ge_atTop 2,eventually_gt_atTop k] with w hp hprod hw hwk
  have hden := Sift.den_pos w
  let B := SiteScale.rate w k l
  have hb : 0 < B := by unfold B SiteScale.rate spanPower; positivity
  have ht : Tendsto (fun z : ℕ => (z^N)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_pow_atTop hn.ne')
  have hlog : Tendsto (fun Q : ℕ => log Q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hp, eventually_ge_atTop w, ht.eventually_ge_atTop (32*k),
    ht.eventually (hlog.eventually_ge_atTop (1/B)),
    ht.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((primorial w:ℝ)*tax k l / Sift.den w))]
    with z hprofit hz hbig hlog' hcost
  let R := z^N
  let Q := R^2
  let X := Q^200
  let V := Q^150
  let Y := X/(16*k)
  let L := ⌊2*d*log X⌋₊
  intro R' Q' X' W x T hx hW hi hT hmin hloc
  have H : SiteScale w z k l := ⟨hprod z hz,hw,hwk,hz,hl',hk⟩
  have hr : 1 < R := Nat.one_lt_pow hn.ne' (hw.trans hz)
  have hzlog := log_pos (Nat.one_lt_cast.mpr (hw.trans hz))
  have hL : (L:ℝ) ≤ 2*d*log X := Nat.floor_le (mul_nonneg (by positivity) (log_natCast_nonneg X))
  have hsmall : ((k:ℝ)*C+1) * L ≤ log z / 4 := by
    refine (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (k:ℝ)*C+1)).trans_eq ?_
    rw [show X = ((z^N)^2)^200 from rfl, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      log_pow,log_pow,log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    unfold d
    field_simp
    ring
  have hsc : k*C*(L:ℝ) ≤ log z / 4 := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hq : 2 ≤ Q := (show 2 ≤ R from hr).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hqv : Q ≤ V := Nat.le_self_pow (by decide) _
  have hwq : w ≤ Q := hz.trans ((Nat.le_self_pow hn.ne' _).trans (Nat.le_self_pow (by decide) _))
  have hLV : L ≤ V := by
    have hlz : (L:ℝ) ≤ z := by
      linarith only [log_le_self (Nat.cast_nonneg z),hsmall,
        (show 0 ≤ k*C*(L:ℝ) by positivity),Nat.cast_nonneg (α := ℝ) z]
    exact ((Nat.cast_le.mp hlz).trans ((Nat.le_self_pow hn.ne' _).trans (Nat.le_self_pow (by decide) _))).trans hqv
  have hY : V + L ≤ Y := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 16*k)).mpr
    calc
      _ ≤ (V+V)*(16*k) := by gcongr
      _ = V * (32*k) := by ring
      _ ≤ V * Q := Nat.mul_le_mul_left _ hbig
      _ ≤ X := by unfold V X; rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hlc (t) (ht : t ∈ times M T) (i : Fin k) : W i.val*t ≤ L := Nat.le_floor (hloc t ht i)
  let D := Sift.den w * quad w z l ^ k
  let E := (primorial w:ℝ)*R^10*tax k l
  have hquad : 1 ≤ quad w z l := ((div_le_iff₀' hb).mp hlog').trans (H.levels_min (R := R) rfl rfl).1
  have hD : 0 < D := mul_pos hden (pow_pos (zero_lt_one.trans_le hquad) _)
  have ht0 := tax_nn k l
  have hE : 0 ≤ E := by unfold E; positivity
  have hEe : E ≤ (Q:ℝ)^6 * D := by
    have hpow : (R:ℝ)^10 = (Q:ℝ)^5 := by unfold Q; rw [Nat.cast_pow (α := ℝ) R 2, ← pow_mul]
    unfold E D
    rw [hpow, mul_right_comm]
    calc
      _ ≤ ((Q:ℝ) * Sift.den w) * (Q:ℝ)^5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hden).mp hcost) (by positivity)
      _ = (Q:ℝ)^6 * Sift.den w := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hquad)
  have hvR : R ≤ V := (Nat.le_self_pow (by decide : 2 ≠ 0) R).trans hqv
  have hRbig : (z^(2^l))^12 ≤ R := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (show 0 < z by omega)
    refine (Nat.mul_le_mul_right _ hk).trans ?_
    exact (show k*12 ≤ 100000*k by omega).trans (Nat.le_mul_of_pos_right _ hl')
  let f := fun n t => (total x (zone w z l) z R l n t)^2
  have hupper (t : ℕ) (Z : ℕ) : worth w Z (fun n => f n t) ≤ 2 * Z * D + E := by
    exact (H.worth_total hx hr Z t).trans_eq (by unfold E D; ring)
  refine count_found (f := f) (A := 3 * (Q:ℝ)^200 * D) hT (hwq.trans hqv) hY hLV hW hi hlc
    (fun _ _ => sq_nonneg _) ?_ ?_
  · intro t ht
    have hu := hc (X := X) H hRbig hvR hx (hlc t ht)
    have hy : (k:ℝ) * Y ≤ X / 16 := by
      have hm : (16:ℝ)*k*Y ≤ X := by exact_mod_cast Nat.mul_div_le X (16*k)
      linarith only [hm]
    have hE' := small_error hq ((by omega : k ≤ 32*k).trans hbig) hLV hE hD.le hEe
    have hb' := balance (Nat.cast_nonneg k) (Nat.cast_nonneg X) (Nat.cast_nonneg L) hD.le hzlog hy hsc
      (by simpa only [X, Nat.cast_pow] using hE')
    refine (add_le_add (hupper t X) (mul_le_mul_of_nonneg_left (add_le_add (hupper t Y) hu) (Nat.cast_nonneg k))).trans ?_
    simpa only [f, X, D, E, Nat.cast_pow, mul_assoc] using hb'
  · have hlast : (M+1)*T ∈ times M T := mem_Ioc.mpr ⟨by rw [Nat.succ_mul]; omega, le_rfl⟩
    exact gain_strict H hl rfl rfl (hprofit H rfl rfl hr hx (fun i => (hlc _ hlast i).trans hLV) hT hmin)

end Erdos5.Av
