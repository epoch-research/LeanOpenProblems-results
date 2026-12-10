import Submission.Erdos571.DualReg
import Submission.Erdos571.DualLarge
import Submission.Erdos571.DualCensusBad
import Submission.Erdos571.DualSmall
import Submission.Erdos571.DualLift

/-! # Edge-marked transfer via direct poles and a subdivided middle

The two cyclic-moment alternatives force the *same* marked dual frame.
For `s` middle slots per old edge, the exact degree exponent is
`1/(s+2-δ)`. All constants are chosen before the host.
-/
namespace E571Work.Dual
open Finset Matrix
noncomputable section
open scoped Classical

private def ratioBound (U E : Type) [Fintype U] [Fintype E] (s b B : ℕ) : ℝ :=
  1 + Large.threshold U E s b * (((2*(s+1)).choose 2 : ℝ) * (1+(b:ℝ)*B))

private lemma ratioBound_ge (U E : Type) [Fintype U] [Fintype E] (s b B : ℕ) :
    1 ≤ ratioBound U E s b B := by
  have ht := Large.threshold_pos (U:=U) (E:=E) s b
  unfold ratioBound; apply le_add_of_nonneg_right; positivity

private lemma W_one_le {V M : Type} [Fintype V] (H : Host V M) {D : ℝ}
    (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) : W H 1 ≤ D * W H 0 := by
  have h (v : V) : ((adjM H)^2) v v = H.G.degree v := by
    rw [sq]; exact H.G.adjMatrix_mul_self_apply_self v
  simp only [W, mul_one, Matrix.trace, Matrix.diag_apply, h]
  simpa [nV, mul_comm] using sum_le_sum (s := univ) (fun v _ ↦ hD v)

private lemma moment_of_free {U E V M : Type} [Fintype U] [Fintype E] [Fintype V] [Fintype M]
    (F : Frame U E) (s : ℕ) (H : Host V M) {D : ℝ} {b B : ℕ} (hD₀ : 0 ≤ D)
    (hD : ∀ v, (H.G.degree v : ℝ) ≤ D) (hb : Bounded H b B) (hfree : ¬Fit (dual F s) H) :
    W H (s+1) ≤ ratioBound U E s b B * D * W H s := by
  have hW : 0 ≤ W H s := by rw [← μ_sum_sq H (walkFormula H) s]; positivity
  have hR := ratioBound_ge U E s b B
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · calc W H 1 ≤ D*W H 0 := W_one_le H hD
         _ ≤ ratioBound U E 0 b B * D * W H 0 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (mul_nonneg hD₀ hW)]
  · have ht := Large.threshold_pos (U:=U) (E:=E) s b
    have h := le_of_not_gt (fun hl ↦ hfree (fit_dual_of_large F hs H hb (walkFormula H) hl))
    have hb' := totalBad_le_of_bounded H (k:=s+1) (by omega) hb hD
    simp only [Nat.add_one_sub_one] at hb'
    apply h.trans (mul_le_mul_of_nonneg_left hb' ht.le |>.trans ?_)
    unfold ratioBound
    nlinarith only [mul_nonneg hD₀ hW]

/-- The numeric threshold in the light-fibre case, with the cost of thinning
and the small-window constant absorbed in the initial degree multiplier. -/
private lemma cut_scale {s : ℕ} {A B C d n δ : ℝ} (hδ : δ < 1)
    (hA : 0 < A) (_hB : 0 < B) (hn : 0 < n) (hd : 0 < d)
    (hC : 1 ≤ C) (hbig : A*B < C) (hscale : C * n^(1/((s:ℝ)+2-δ)) ≤ d) :
    B * d^(1+δ) < d^(s+3)/(A*n) := by
  let z := (s:ℝ)+2-δ
  have hz : 1 < z := by dsimp only [z]; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hz₀ : 0 < z := by linarith
  have hC₀ : 0 ≤ C := le_trans (by norm_num) hC
  have hnz : (n^(1/z))^z = n := by rw [← Real.rpow_mul hn.le,one_div_mul_cancel hz₀.ne', Real.rpow_one]
  have hs' := Real.rpow_le_rpow (mul_nonneg hC₀ (Real.rpow_nonneg hn.le (1/z))) hscale hz₀.le
  rw [Real.mul_rpow hC₀ (Real.rpow_nonneg hn.le _), hnz] at hs'
  have hmass : A*B*n < d^z := (mul_lt_mul_of_pos_right hbig hn).trans_le <|
    (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hC hz.le) hn.le).trans hs'
  apply (lt_div_iff₀ (mul_pos hA hn)).mpr
  calc
    _ = d^(1+δ)*(A*B*n) := by ring
    _ < d^(1+δ)*d^z := mul_lt_mul_of_pos_left hmass (Real.rpow_pos_of_pos hd _)
    _ = d^(s+3) := by rw [← Real.rpow_add hd]; norm_cast; rw [← Real.rpow_natCast]; congr 1; dsimp only [z]; push_cast; ring

theorem marked_transfer {U E : Type} [Fintype U] [Fintype E] (F : Frame U E) {δ : ℝ}
    (h₀ : 0 ≤ δ) (h₁ : δ < 1) (old : Robust F δ) (s : ℕ) :
    Robust (dual F s) (1 / ((s:ℝ)+2-δ)) := by
  have hden : 1 < (s:ℝ)+2-δ := by linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hpos : 0 < (s:ℝ)+2-δ := by linarith
  apply robust_of_regular_with_floor _ (one_div_pos.mpr hpos) ((div_lt_one hpos).mpr hden)
  intro b B K _ _ hK
  let R := ratioBound U E s b B
  have hR : 1 ≤ R := ratioBound_ge ..
  obtain ⟨L,A,dmin,hA,hmin,hcut⟩ := small_cut s b B K R hK hR
  obtain ⟨B',hB',hlift⟩ := fit_dual_of_cut F h₀ old s b B L K hK
  let C := 1 + dmin + A*B'
  have hAB : 0 < A*B' := mul_pos hA hB'
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  refine ⟨C,by linarith,?_⟩
  intro V M _ _ _ H d hb hr hscale hdC
  have hmin' : dmin ≤ d := by dsimp only [C] at hdC; linarith
  have hd1 := hC.trans hdC
  have hd : 0 < d := by linarith
  have hdeg v := (hr v).2
  have hdeg₀ v : 0 < H.G.degree v := by exact_mod_cast (hd.trans_le (hr v).1)
  have hD : 0 ≤ K*d := mul_nonneg (by linarith) hd.le
  by_contra hfree
  have hmom := moment_of_free F s H hD hdeg hb hfree
  have hw (j : ℕ) (hj : j ≤ s+1) : W H j ≤ nV V * (R*K*d)^j := by
    have hh : W H (s+1) ≤ R*(K*d)*W H ((s+1)-1) := by simpa only [Nat.add_one_sub_one] using hmom
    simpa only [mul_assoc] using W_le_of_last_ratio H hdeg₀ (by omega : 0<s+1) hh hj
  have hm := markMoment_of_markFormula H hb hdeg (markFormula H)
  obtain ⟨P,Q,X,hX,hmass⟩ := hcut H hb hr hmin' (fun j hj ↦ (μ_sum_sq H (walkFormula H) j).le.trans (hw j hj))
    (fun i ↦ (hm (s+1) i).trans <| (mul_le_mul_of_nonneg_left (hw (s+1) le_rfl) (by positivity)).trans_eq (by ring))
  have hn : 0 < nV V := by dsimp [nV]; exact_mod_cast Fintype.card_pos
  exact hfree (hlift H hb hd1 hdeg P Q X hX ((cut_scale h₁ hA hB' hn hd hC (by dsimp [C]; linarith) hscale).trans_le hmass))

end
end E571Work.Dual
