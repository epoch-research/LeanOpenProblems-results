import Submission.Core

/-! Strict supporting slopes for the quadratic heights within each layer. -/

namespace E97

open Finset

private theorem sum_bound {α : Type} {f : α → ℝ} {b : ℝ} (V : Finset α) (n : ℕ)
    (hV : V.card ≤ n) (hb : 0 ≤ b) (hf : ∀ i, f i ≤ b) :
    (∑ i ∈ V, f i) ≤ n * b := calc
  _ ≤ ∑ _i ∈ V, b := sum_le_sum fun i _ => hf i
  _ = (V.card : ℝ) * b := by simp
  _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hV) hb

/-- For different occupied sets the curvature dominates both the linear slope
correction and the possible losses in the two sums of squares. -/
private theorem separated_gap {c b d q r : ℝ} (hc : 9/10 ≤ c)
    (hd : 1 - 4 * smallS ≤ |d|) (hb : 0 ≤ b) (hb' : b ≤ 2 * smallS)
    (hq : -(8 * smallS) ≤ q) (hr : -(4 * smallS ^ 2) ≤ r) :
    0 < c / 2 * d ^ 2 - b * d + q + r := by
  have hquad : (1 - 4 * smallS) * |d| ≤ d ^ 2 := calc
    _ ≤ |d| * |d| := mul_le_mul_of_nonneg_right hd (abs_nonneg d)
    _ = _ := by rw [← sq, sq_abs]
  have hlin : b * d ≤ 2 * smallS * |d| :=
    (mul_le_mul_of_nonneg_left (le_abs_self d) hb).trans
      (mul_le_mul_of_nonneg_right hb' (abs_nonneg d))
  have hcurv := mul_le_mul_of_nonneg_right hc (sq_nonneg d)
  dsimp only [smallS] at hd hq hr hlin hquad
  linarith only [hcurv, hlin, hquad, hd, hq, hr]

variable {ι σ : Type} [DecidableEq ι]

theorem exists_slopes (D : Pattern ι σ) (P : Params ι) (B : Bounds P) :
    ∃ m : σ → ℝ, GoodSlope D P m := by
  let c := P.u.re
  let kG := kap P.u P.g
  let kH := kap P.u ((P.g⁻¹)^2)
  let X (p : σ) := ∑ i ∈ D.U p, P.x i
  let Z (p : σ) := ∑ i ∈ D.F p, P.z i
  let T := phase D P
  let q (p : σ) := kG * ∑ i ∈ D.U p, P.x i ^ 2
  let r (p : σ) := ∑ i ∈ D.F p, P.z i ^ 2
  let w (p : σ) := P.z (D.skipLabel p)
  refine ⟨fun s => c * T s + 2 * kH * w s, ?_⟩
  intro s t hl hne
  let d := T t - T s
  change (c * T s + 2 * kH * w s) * d <
    c / 2 * T t ^ 2 + q t + kH * r t - (c / 2 * T s ^ 2 + q s + kH * r s)
  suffices h : 0 < c / 2 * d ^ 2 - 2 * kH * w s * d + (q t - q s) + kH * (r t - r s) by
    apply sub_pos.mp
    calc
      0 < _ := h
      _ = _ := by dsimp only [d]; ring
  by_cases hU : D.U t = D.U s
  · -- Adding the missing label gives the same full set for both peers.
    obtain ⟨hs, ht, hdiff, hswap⟩ := D.peers s t hl.symm hU.symm hne
    have swap_sum (f : ι → ℝ) :
        f (D.skipLabel s) + (∑ i ∈ D.F s, f i) =
        f (D.skipLabel t) + (∑ i ∈ D.F t, f i) := by
      simpa only [sum_insert hs, sum_insert ht] using
        congrArg (fun V : Finset ι => ∑ i ∈ V, f i) hswap
    have hd : d = w s - w t := by
      have hx : X t = X s := by dsimp only [X]; rw [hU]
      have hz : w s + Z s = w t + Z t := swap_sum P.z
      change X t + Z t - (X s + Z s) = w s - w t
      linarith only [hx, hz]
    have hr : r t - r s = w s ^ 2 - w t ^ 2 := by
      have hz : w s ^ 2 + r s = w t ^ 2 + r t := swap_sum fun i => P.z i ^ 2
      linarith only [hz]
    have hq : q t = q s := by dsimp only [q]; rw [hU]
    have hw : w s ≠ w t := fun he => hdiff (B.zinj he)
    rw [hd, hr, hq]
    calc
      0 < (c / 2 - kH) * (w s - w t) ^ 2 :=
        mul_pos B.gap (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))
      _ = _ := by ring
  · have nF (p : σ) : (D.F p).card ≤ 4 := by
      rw [D.sizeF p]; cases D.layer p <;> decide
    have nU (p : σ) : (D.U p).card ≤ 8 := by
      rw [D.sizeU p]; cases D.layer p <;> decide
    have hS : 0 ≤ smallS := by norm_num [smallS]
    have hZ (p : σ) : 0 ≤ Z p ∧ Z p ≤ 4 * smallS :=
      ⟨sum_nonneg fun i _ => (P.zpos i).le, sum_bound _ 4 (nF p) hS B.zle⟩
    -- Each full-label sum is in [0,4S], so it can cost at most 4S in separation.
    have hd : 1 - 4 * smallS ≤ |d| := by
      have hsep : 1 ≤ |X t - X s| := B.sep _ _ hU
      change 1 - 4 * smallS ≤ |X t + Z t - (X s + Z s)|
      rw [le_abs] at hsep ⊢
      rcases hsep with h | h
      · left; linarith only [h, (hZ t).1, (hZ s).2]
      · right; linarith only [h, (hZ s).1, (hZ t).2]
    apply separated_gap B.cosine hd
    · exact mul_nonneg (mul_nonneg (by norm_num) P.kHpos.le) (P.zpos _).le
    · have hw : kH * w s ≤ 1 * smallS := mul_le_mul B.kHle (B.zle _) (P.zpos _).le zero_le_one
      linarith only [hw]
    · have hqt : 0 ≤ q t := mul_nonneg P.kGpos.le (sum_nonneg fun i _ => sq_nonneg (P.x i))
      have hqs : q s ≤ 8 * smallS := by
        dsimp only [q]; rw [mul_sum]
        exact sum_bound _ 8 (nU s) hS B.kx
      linarith only [hqs, hqt]
    · have hr0 (p : σ) : 0 ≤ r p := sum_nonneg fun i _ => sq_nonneg (P.z i)
      have hrs : r s ≤ 4 * smallS ^ 2 := sum_bound _ 4 (nF s) (sq_nonneg _)
        (fun i => pow_le_pow_left₀ (P.zpos i).le (B.zle i) 2)
      have hrt : 0 ≤ kH * r t := mul_nonneg P.kHpos.le (hr0 t)
      have hrs' : kH * r s ≤ 1 * (4 * smallS ^ 2) := mul_le_mul B.kHle hrs (hr0 s) zero_le_one
      linarith only [hrs', hrt]

end E97
