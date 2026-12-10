import Submission.ShadowPrepareLaw
import Submission.ShadowPrepareEnergy
import Submission.ShadowMoment

/-! A fixed max/average ratio suffices for the exponent test. We apply the
finite first-mass estimate (itself from the clean list moment and the two
rich-turn estimates). Choose its list cutoff and star tolerance *before*
letting the degree grow. No lower bound on individual degrees is needed. -/

namespace Shadow713.Prepare
open Finset SimpleGraph Filter Support Moment
noncomputable section

/-- If the degree sum is at least `nd` and the maximum degree is at most
`D*d`, then for `d` sufficiently large (depending only on `D`), `d³ ≤ K*n`. -/
theorem comparable_bound {D : ℝ} (hD : 0 < D) : ∃ T K : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (d : ℝ), 0 < n → T ≤ d → J.Free G → (∀ v, (deg G v : ℝ) ≤ D*d) → n*d ≤ mass G → d^3 ≤ K*n := by
  let δ := 1/(32*D^3)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s,hs⟩ := exists_nat_gt (32*momentConstant*D^3)
  have hM := momentConstant_pos
  have hs' : (0:ℝ) < s := lt_trans (by positivity) hs
  let A := (4/(s:ℝ))*momentConstant
  have ha : A*D^3 ≤ 1/8 := by
    dsimp [A]; rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hs' (by norm_num)]; linarith only [hs]
  have hb : 4*δ*D^3 = 1/8 := by dsimp [δ]; field_simp; norm_num
  let B := 4*D*(starCut δ)^2 + 3*D^2
  refine ⟨max 1 (4*B),2*(s+A),?_⟩
  intro n G d hn hd hG hcap hmass
  have hd1 := (le_max_left _ _).trans hd
  have hd' : 0 < d := zero_lt_one.trans_le hd1
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hlow : 4*D*(starCut δ)^2*d + 3*D^2*d^2 ≤ d^3/4 := calc
    _ ≤ 4*D*(starCut δ)^2*d^2 + 3*D^2*d^2 := by
      gcongr; nlinarith only [mul_le_mul_of_nonneg_right hd1 hd'.le]
    _ = B*d^2 := by dsimp [B]; ring
    _ ≤ (d/4)*d^2 := mul_le_mul_of_nonneg_right (by linarith only [(le_max_right _ _).trans hd]) (sq_nonneg _)
    _ = _ := by ring
  have hcoef : (A + 4*δ)*D^3 ≤ 1/4 := by linarith only [ha,hb]
  have hl := walk_lower G hd' (by simpa only [Fintype.card_fin] using hmass)
  have hw := walk_le_paths G (mul_pos hD hd').le hcap
  have hp := paths_le_tail G s
  have ht := tail3_finite hG δ (D*d) s (Nat.cast_pos.mp hs') hδ (mul_pos hD hd').le hcap
  simp only [Fintype.card_fin] at hl hw hp ht
  change _ ≤ A * _ + _ at ht
  have hh : (n:ℝ)*d^3 ≤ (s+A)*(n:ℝ)^2 + n*((A+4*δ)*D^3*d^3) + n*(4*D*(starCut δ)^2*d + 3*D^2*d^2) := by
    linarith only [hl,hw,hp,ht]
  apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hn'
  linarith only [hh,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hd'.le 3)) hn'.le,
    mul_le_mul_of_nonneg_left hlow hn'.le]

/-- Pinning under the equivalent, without a universal almost-regularization
or a prior extremal upper bound at exponent `4/3`. -/
theorem law_pins {a c : ℝ} (hc : 0 < c) (h : Law a c) : a = 4/3 ∧ 1/2 ≤ c := by
  suffices heq : a = 4/3 by subst a; exact ⟨rfl,high_coefficient h⟩
  apply le_antisymm _ (high_exponent h)
  by_contra! ha
  obtain ⟨D,hD,hw⟩ := capped_witnesses h c (by linarith)
  obtain ⟨T,K,hK⟩ := comparable_bound (div_pos hD hc)
  have tend (b : ℝ) (hb : 0 < b) : Tendsto (fun n : ℕ ↦ (n:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := ((tend (a-1) (by linarith)).const_mul_atTop hc).eventually_ge_atTop T
  have hk := ((tend ((a-1)*3-1) (by linarith)).const_mul_atTop (pow_pos hc 3)).eventually_gt_atTop K
  obtain ⟨n,⟨G,hG,hcap,hm⟩,ht,hk,hn⟩ := (hw.and (ht.and (hk.and (eventually_gt_atTop (0:ℕ))))).exists
  let d := c*(n:ℝ)^(a-1)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : n*d = c*(n:ℝ)^a := by dsimp [d]; rw [Real.rpow_sub_one hn'.ne']; field_simp
  have hcap' (v : Fin n) : (deg G v : ℝ) ≤ (D/c)*d := (hcap v).trans_eq (by dsimp [d]; field_simp)
  have hbd := hK n G d hn ht hG hcap' (he ▸ hm)
  change K < c^3*(n:ℝ)^((a-1)*3-1) at hk
  rw [Real.rpow_sub_one hn'.ne',← mul_div_assoc,show (n:ℝ)^((a-1)*3) = ((n:ℝ)^(a-1))^3 from Real.rpow_mul_natCast hn'.le _ 3,
    ← mul_pow] at hk
  exact (not_lt_of_ge hbd) ((lt_div_iff₀ hn').mp hk)

end
end Shadow713.Prepare
