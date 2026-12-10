import Submission.E773.GramPacketBounds
import Submission.E773.GramAssembly
import Submission.E773.GramStar
import Submission.E773.GramRep

/-! # The finite precision estimate for matched, real chirp expansions

The cutoff in this estimate is a height of the atom-pair tests. After splitting
at accuracy `1/D`, all errors, including deletion of the diagonal and of
unclean trades, are uniform in the projection budgets except for their squared
product. The parity term is clipped below at zero *before* squaring.
-/

noncomputable section
namespace E773.Gram
open Finset

/-- The height for the two original atom tests, in units of the reciprocal
precision `D`. -/
abbrev testDegree : ℕ := 2000000

/-- Sufficient physical scale, including room for the lifted minor-arc test. -/
abbrev gramDegree : ℕ := 300000000

private lemma scale_ratio {x y d C : ℝ} {a b : ℕ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hd : 0 < d) (hdy : d ≤ y) (hab : a+1 ≤ b) (hC : 0 ≤ C) :
    C*x^a/y^b ≤ C/d := by
  apply (div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le hy) _) hd).mpr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  calc x^a * d ≤ y^a * y := mul_le_mul (pow_le_pow_left₀ hx hxy _) hdy hd.le (by positivity)
       _ = y^(a+1) := (pow_succ _ _).symm
       _ ≤ y^b := pow_le_pow_right₀ hy hab

private lemma square_clip (s t : ℝ) (ht : 0 ≤ t) :
    (max s 0)^2 ≤ 2*((max 0 (s-t))^2+t^2) := by
  have hl : max s 0 ≤ max 0 (s-t) + t := by
    apply max_le
    · linarith only [le_max_right 0 (s-t)]
    · exact add_nonneg (le_max_left 0 _) ht
  exact (pow_le_pow_left₀ (le_max_right _ _) hl 2).trans add_sq_le

private lemma square_error {W d : ℝ} (hd : 1 ≤ d) :
    (W * (4098/d))^2 ≤ 4098^2 * W^2/d := by
  have hd' := zero_lt_one.trans_le hd
  rw [mul_pow, div_pow]
  have he : W^2 * 4098^2 /d^2 ≤ W^2 * 4098^2 /d :=
    div_le_div_of_nonneg_left (by positivity) hd' (by nlinarith only [hd, sq_nonneg (d-1)])
  rw [← mul_div_assoc, mul_comm (4098^2:ℝ)]
  exact he

/-- A uniform finite bound whose only analytic hypotheses are the two original
atom-pair inverse tests, at a common specified height. -/
theorem gram_numeric {Y D H : ℕ} (hD : 2 ≤ D) (hH : 1 ≤ H)
    (hY : 2 * packetHeight H D < Y) (hdy : D ≤ Y) (hcard : D ≤ (palette Y).card)
    (hThin : ∀ b c : Pair, 1 / (D : ℝ) ≤ ‖avgOff Y (fun m n => thin Y m n b c)‖ →
      (∃ r, fits Y H b r) ∧ (∃ s, fits Y H c s) ∧ Maj Y H 2 (tau b - tau c))
    (hParity : ∀ b : Pair, 1 / (D : ℝ) ≤ ‖parityTarget Y b‖ →
      (∃ r, fits Y H b r) ∧ Maj Y H 2 (tau b))
    {B₁ B₂ : ℝ} (g k : Wave) (sg : Supported Y g) (sk : Supported Y k)
    (rg : ∀ z, (g z).im = 0) (rk : ∀ z, (k z).im = 0)
    (ag : ChirpRep Y g B₁) (ak : ChirpRep Y k B₂) :
    (1/30 : ℝ) * (max (parPair Y g k) 0)^2 - 20000000 * (B₁*B₂)^2/(D:ℝ) ≤
      (tradeForm Y g k g k).re := by
  have hYpos : 0 < Y := by omega
  have hPal : (palette Y).Nonempty := card_pos.mp (by omega)
  have hDpos : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD₁ : (1:ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hY₁ : (1:ℝ) ≤ Y := by exact_mod_cast hYpos
  have hDY : (D:ℝ) ≤ Y := by exact_mod_cast hdy
  have hHK : H ≤ packetHeight H D := by
    have h := Nat.mul_le_mul_left H (show 1 ≤ D by omega)
    have h' : H ≤ H*D := by simpa using h
    exact h'.trans (Nat.le_self_pow (by decide) _)
  have hsum : (H:ℝ) + (packetHeight H D:ℝ) + 1 ≤ Y := by
    exact_mod_cast (by omega : H + packetHeight H D + 1 ≤ Y)
  have hmax : ((max H (packetHeight H D) : ℕ) : ℝ) + 1 ≤ Y := by
    exact_mod_cast (by rw [max_eq_right hHK]; omega : max H (packetHeight H D) + 1 ≤ Y)
  have hcross (b c : Pair) := packet_cross_bound hD hH hY hPal hThin b c
  have hcross' (b c : Pair) : ‖avgOff Y (fun m n => thin Y m n b c) -
      avgAll Y (fun m n => pDense Y H m n b c)‖ ≤ 3402/(D:ℝ) := by
    refine (hcross b c).trans ?_
    have h₁ := scale_ratio (C:=3200) (a:=4) (b:=97) (by positivity) hsum hY₁ hDpos hDY
      (by decide) (by norm_num)
    have h₂ : (200:ℝ)/(palette Y).card ≤ 200/D :=
      div_le_div_of_nonneg_left (by norm_num) hDpos (by exact_mod_cast hcard)
    calc _ ≤ 2/(D:ℝ) + 3200/D + 200/D := add_le_add (add_le_add_right h₁ _) h₂
         _ = _ := by ring
  have hmean' (m : ℕ) (hm : m ∈ palette Y) (b : Pair) :
      ‖pMean Y H m b - parityTarget Y b‖ ≤ 4098/(D:ℝ) := by
    refine (packet_mean_bound hD hH hY hParity m hm b).trans ?_
    have h := scale_ratio (C:=4096) (a:=3) (b:=98) (by positivity) hmax hY₁ hDpos hDY
      (by decide) (by norm_num)
    calc _ ≤ 2/(D:ℝ) + 4096/D := add_le_add_right h _
         _ = _ := by ring
  obtain ⟨p, q, hp, hq, ep, eq, hpar⟩ := exists_expansions_of_chirpRep sg sk
    (fun z _ => rg z) (fun z _ => rk z) ag ak
  have hraw := mixedRaw_lower hYpos (card_ne_zero.mpr hPal) p q hcross' hmean'
  have hstar := Expansion.norm_tradeForm_sub_starRaw_le p q Y (by simpa only [ep] using rg)
    (by simpa only [eq] using rk)
  change ‖tradeForm Y (p.wave Y) (q.wave Y) (p.wave Y) (q.wave Y) -
      mixedRaw Y (p.wave Y) (q.wave Y)‖ ≤ _ at hstar
  rw [ep, eq, hpar] at hraw
  rw [ep, eq] at hstar
  let W := p.size*q.size
  have s₀ (t : Expansion) : 0 ≤ t.size := sum_nonneg fun _ _ => norm_nonneg _
  have hW : 0 ≤ W := mul_nonneg (s₀ p) (s₀ q)
  have hWB : W ≤ B₁ * B₂ := mul_le_mul hp hq (s₀ q) ((s₀ p).trans hp)
  have hclean : 80*W^2/(Y:ℝ)^99 ≤ 80*W^2/(D:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hDpos
      (hDY.trans (by simpa only [pow_one] using pow_le_pow_right₀ hY₁ (by decide : 1 ≤ 99)))
  have hdrop := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hstar.trans hclean))
  rw [Complex.sub_re] at hdrop
  change (1/15:ℝ) * (max 0 (parPair Y g k - W*(4098/(D:ℝ))))^2 - W^2*(3402/(D:ℝ)) ≤ _ at hraw
  have hclip := square_clip (parPair Y g k) (W*(4098/(D:ℝ))) (by positivity)
  have herr := square_error (W:=W) hD₁
  have hbudget : 20000000 * W^2/(D:ℝ) ≤ 20000000 * (B₁*B₂)^2/D :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hWB 2)
      (by norm_num)) hDpos.le
  have h0 : 0 ≤ W^2 / (D:ℝ) := by positivity
  simp only [div_eq_mul_inv] at hraw herr hdrop h0 hbudget hclip ⊢
  linarith only [hbudget,hclip,herr,hraw,hdrop,h0]

/-- Prime-cardinality and parameter-height room at the common test degree. -/
theorem gram_scale {D Y : ℕ} (hD : 2 ≤ D) (hdeep : D^gramDegree ≤ Y)
    (hpal : Y ≤ D * (palette Y).card) :
    2*packetHeight (D^testDegree) D < Y ∧ D ≤ Y ∧ D ≤ (palette Y).card := by
  have h₁ : 1 ≤ D := by omega
  have key : 2 * packetHeight (D^testDegree) D < D^gramDegree := calc
    2 * packetHeight (D^testDegree) D ≤ (D^testDegree * D)^129 * D := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hD
    _ = D^((testDegree+1)*129+1) := by rw [pow_succ _ ((testDegree+1)*129), pow_mul, pow_succ _ testDegree]
    _ < _ := pow_lt_pow_right₀ hD (by decide)
  have hsq : D^2 ≤ Y := (pow_le_pow_right₀ h₁ (by decide : 2 ≤ gramDegree)).trans hdeep
  have hDY : D ≤ Y := (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans hsq
  exact ⟨key.trans_le hdeep,hDY,Nat.le_of_mul_le_mul_left (by simpa only [pow_two] using hsq.trans hpal) h₁⟩

end E773.Gram
