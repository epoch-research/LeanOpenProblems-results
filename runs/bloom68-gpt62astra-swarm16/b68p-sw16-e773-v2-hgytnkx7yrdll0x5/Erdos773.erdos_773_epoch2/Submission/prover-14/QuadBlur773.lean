import Submission.QuadShift773
import Submission.BilinPivot773
import Submission.BilinMajor773

/-!
# Detecting the physical pure quadratic coefficient by blurring an integer interval

Averaging small signed translates keeps a large quadratic mean large. On expanding the
square this is exactly a weighted bilinear test with carrier `2*C`. Its two side lengths
are the original radius `R` and a blur radius of order `δ*R` (not a second radius `R`).
For the true rectangular atom we slice first; the other radius may even be zero.
-/

noncomputable section
namespace Erdos773.QuadBlur
open Filter SplitMajor SplitPhase
open Finset hiding box

/-- The one-variable quadratic with a free linear term, in positive turns. -/
def chirp (C L : ℝ) (x : ℤ) : ℂ := turn (C*(x : ℝ)^2 + L*x)

private theorem turn_add (s t : ℝ) : turn (s+t) = turn s * turn t := by
  simp only [turn, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem chirp_add (C L : ℝ) (x h : ℤ) :
    chirp C L (x+h) = chirp C L x * chirp C L h * turn (2*C*(x : ℝ)*h) := by
  simp only [chirp, ← turn_add, Int.cast_add]
  congr 1
  ring

private theorem mean_const (H : ℕ) (z : ℂ) : boxMean H (fun _ => z) = z := by
  have hc : ((box H).card : ℂ) ≠ 0 := by rw [card_box]; exact_mod_cast (by omega : 2*H+1 ≠ 0)
  rw [boxMean, sum_const, nsmul_eq_mul, div_eq_iff hc, mul_comm]

/-- The blur estimate compares the complex means before taking their individual norms. -/
theorem blur_error (R H : ℕ) (f : ℤ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖boxMean R (fun x => boxMean H (fun h => f (x+h))) - boxMean R f‖ ≤
      2*(H : ℝ)/(2*(R : ℝ)+1) := by
  rw [boxMean_comm R H (fun x h => f (x+h))]
  have step (h : ℤ) (hh : h ∈ box H) : ‖boxMean R (fun x => f (x+h)) - boxMean R f‖ ≤
      2*(H : ℝ)/(2*(R : ℝ)+1) := (QuadShift.shift_boxMean R h f hf).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_le_of_mem_box hh)
      (by norm_num)) (by positivity))
  simpa only [mean_const] using norm_boxMean_sub_le (g := fun _ => boxMean R f) step

private theorem large_test {R H : ℕ} {C L δ : ℝ} (hδ : 0 < δ)
    (hH : (H : ℝ) ≤ δ*R/4) (h : δ ≤ ‖boxMean R (chirp C L)‖) :
    δ/2 ≤ ‖Bilin.test R H (2*C) (chirp C L) (chirp C L)‖ := by
  have he : Bilin.test R H (2*C) (chirp C L) (chirp C L) =
      boxMean R (fun x => boxMean H (fun k => chirp C L (x+k))) := by
    simp only [Bilin.test, chirp_add]
  have hu (x : ℤ) : ‖chirp C L x‖ ≤ 1 := (Circle.norm_coe _).le
  have hdif := blur_error R H (chirp C L) hu
  rw [← he, norm_sub_rev] at hdif
  have hbound : 2*(H : ℝ)/(2*(R : ℝ)+1) ≤ δ/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hH, hδ, mul_nonneg hδ.le (Nat.cast_nonneg R)])
  linarith only [hdif.trans hbound, h,
    norm_le_norm_sub_add (boxMean R (chirp C L)) (Bilin.test R H (2*C) (chirp C L) (chirp C L))]

/-- Finite inverse for a true integer quadratic mean. The output denominator is twice
that of the bilinear carrier, and the extra inverse power of `δ` in the residual pays
for the short blur radius. No sign or size restriction is imposed on either coefficient. -/
theorem approx_chirp {R : ℕ} {C L δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : 51200/δ^6 ≤ (R : ℝ)) (h : δ ≤ ‖boxMean R (chirp C L)‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 64/δ^2 ∧ ∃ a : ℤ,
      |(q : ℝ)*C-a| * (R : ℝ)^2 ≤ 131072/δ^7 := by
  let H := ⌊δ*(R : ℝ)/4⌋₊
  let d := (δ/2)^2/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    dsimp only [d]; linarith only [pow_le_one₀ hδ.le hδ1 (n := 2)]
  have hr := (div_le_iff₀ (pow_pos hδ 6)).mp hR
  have lo (j : ℕ) (hj : j ≤ 6) : 51200 ≤ (R : ℝ)*δ^j :=
    hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hδ1 hj) (Nat.cast_nonneg R))
  have hHhi : (H : ℝ) ≤ δ*R/4 := Nat.floor_le (by positivity)
  have hHlo : δ*R/8 ≤ (H : ℝ) := by
    linarith only [Nat.lt_floor_add_one (δ*(R : ℝ)/4), lo 1 (by decide)]
  have hside : 100/d^3 ≤ (R : ℝ) := by
    apply (div_le_iff₀ (pow_pos hd 3)).mpr
    dsimp only [d]; linarith only [hr]
  have hdiam : 8 ≤ d*(2*(H : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hHlo hd.le
    dsimp only [d] at hm ⊢
    linarith only [hm, lo 3 (by decide)]
  have hu (x : ℤ) : ‖chirp C L x‖ ≤ 1 := (Circle.norm_coe _).le
  obtain ⟨y, _, A, hA, hc, hh⟩ := Bilin.pivot (half_pos hδ) (fun x _ => hu x)
    (fun x _ => hu x) (large_test hδ hHhi h)
  obtain ⟨q, hq, hqd, z, hz⟩ := Bilin.approx_of_dense_boxMean hd hd1 hside hdiam y A hA hc hh
  refine ⟨2*q, by omega, ?_, z, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (sq_pos_of_pos hδ)]
    have hqd' := (le_div_iff₀ hd).mp hqd
    dsimp only [d] at hqd'
    linarith only [hqd']
  · have hs : δ*(R : ℝ)^2/8 ≤ (R : ℝ)*H := by
      linarith only [mul_le_mul_of_nonneg_left hHlo (Nat.cast_nonneg R)]
    have he := (le_div_iff₀ (pow_pos hd 3)).mp ((mul_le_mul_of_nonneg_left hs
      (abs_nonneg ((q : ℝ)*(2*C)-z))).trans hz)
    rw [Nat.cast_mul, Nat.cast_ofNat, show 2*(q : ℝ)*C = q*(2*C) by ring,
      le_div_iff₀ (pow_pos hδ 7)]
    dsimp only [d] at he
    linarith only [he]

/-- The absolute value of the rectangular mean can only be large if a genuine
one-dimensional quadratic is large on the original first box. -/
theorem large_slice {R V : ℕ} {c : Coeff} {δ : ℝ}
    (h : δ ≤ ‖boxMean R (fun x => boxMean V (c.atom x))‖) :
    ∃ y ∈ box V, δ ≤ ‖boxMean R (chirp c.C (c.A+c.D*y))‖ := by
  rw [boxMean_comm R V c.atom] at h
  obtain ⟨y, hy, hm⟩ := (box V).exists_max_image
    (fun y => ‖boxMean R (fun x => c.atom x y)‖) ⟨0, by simp [box]⟩
  have hrow := h.trans (norm_boxMean_le hm)
  let k := turn (c.C*(y : ℝ)^2 + c.E*y)
  have fac (x : ℤ) : c.atom x y = k * chirp c.C (c.A+c.D*y) x := by
    change turn _ = turn _ * turn _
    rw [← turn_add]
    dsimp only [Coeff.eval]
    congr 1
    ring
  have eqn : boxMean R (fun x => c.atom x y) = k * boxMean R (chirp c.C (c.A+c.D*y)) := by
    simp only [fac, boxMean, ← mul_sum, mul_div_assoc]
  rw [eqn, norm_mul, show ‖k‖ = 1 from Circle.norm_coe _, one_mul] at hrow
  exact ⟨y, hy, hrow⟩

/-- An explicit power saving for every positive major-arc exponent. -/
def blurGain (b : ℝ) : ℝ := min b 1 / 8

theorem blurGain_pos {b : ℝ} (hb : 0 < b) : 0 < blurGain b :=
  div_pos (lt_min hb zero_lt_one) (by norm_num)

theorem blurGain_room {b : ℝ} (hb : 0 < b) : 7*blurGain b < b ∧ 7*blurGain b < 1 := by
  unfold blurGain
  constructor
  · linarith only [min_le_left b 1, hb]
  · linarith only [min_le_right b 1]

private theorem eventually_budget (K : ℝ) (k : ℕ) {g s : ℝ} (hgap : g*k < s) :
    ∀ᶠ N : ℕ in atTop, K/((N : ℝ)^(-g))^k ≤ (N : ℝ)^s := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ)^(s-g*k)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_ge_atTop K] with N hN hK
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  rw [Real.rpow_neg hn.le, inv_pow, div_inv_eq_mul, ← Real.rpow_mul_natCast hn.le]
  calc
    _ ≤ (N : ℝ)^(s-g*k)*(N : ℝ)^(g*k) :=
      mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]

/-- Uniform one-dimensional detector: only the radius, not the free linear term or
any upper bound on the radius, enters the hypotheses. -/
theorem detect_chirp (b : ℝ) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℕ, N ≤ R → ∀ C L : ℝ,
      (N : ℝ)^(-blurGain b) ≤ ‖boxMean R (chirp C L)‖ → Weyl.Major N 2 b C := by
  obtain ⟨hgb, hgw⟩ := blurGain_room hb
  have hg := blurGain_pos hb
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_budget 51200 6 (g := blurGain b) (s := 1) (by norm_num; linarith only [hgw, hg]),
    eventually_budget 64 2 (g := blurGain b) (s := b) (by norm_num; linarith only [hgb, hg]),
    eventually_budget 131072 7 (g := blurGain b) (s := b) (by norm_num; linarith only [hgb])]
      with N hN hwidth hden herr
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hδ := Real.rpow_pos_of_pos hn (-blurGain b)
  have hδ1 : (N : ℝ)^(-blurGain b) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hN) (neg_nonpos.mpr hg.le)
  rw [Real.rpow_one] at hwidth
  intro R hNR C L h
  have hnr : (N : ℝ) ≤ R := by exact_mod_cast hNR
  obtain ⟨q, hq, hd, a, he⟩ := approx_chirp hδ hδ1 (hwidth.trans hnr) h
  have ha : Weyl.BoxApprox ((N : ℝ)^b) ((R : ℝ)^2) C := ⟨q, hq, hd.trans hden, a, he.trans herr⟩
  exact Weyl.major_of_boxApprox (Q := (N : ℝ)^b) (c := 1) (m := 1) (d := 0) (F := 1) hn (by decide)
    (by decide) zero_le_one (sq_nonneg (R : ℝ)) (by simpa using pow_le_pow_left₀ hn.le hnr 2)
    (by simp) (by simp) (by simpa using ha)

/-- A large mean of the true signed-integer atom detects its pure physical quadratic
coefficient. There is no lower bound on the other radius `V`, nor any aspect constraint. -/
theorem detect_C (b : ℝ) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ R V : ℕ, N ≤ R → ∀ c : Coeff,
      (N : ℝ)^(-blurGain b) ≤ ‖boxMean R (fun x => boxMean V (c.atom x))‖ →
        Weyl.Major N 2 b c.C := by
  filter_upwards [detect_chirp b hb] with N hN
  intro R V hR c h
  obtain ⟨y, _, hy⟩ := large_slice h
  exact hN R hR c.C (c.A+c.D*y) hy

end Erdos773.QuadBlur
end
