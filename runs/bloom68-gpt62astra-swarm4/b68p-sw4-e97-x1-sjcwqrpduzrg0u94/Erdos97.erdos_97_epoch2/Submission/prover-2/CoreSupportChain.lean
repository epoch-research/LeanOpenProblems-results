import Submission.CoreSupportBox

/-! # Strict support along each of the two sector chains

Increasing heights and nondecreasing slopes let us concatenate a pair of strict
mutual supporting inequalities. Thus there is no quadratic table of pairs.
-/
namespace E97Core
noncomputable section
open SupportCert SupportAux
namespace SupportAux

private structure Link (z : Row → ℝ) (b c : Row) : Prop where
  slope : supportEta b ≤ supportEta c
  rise : (supportSite z b).im < (supportSite z c).im
  leftSupport : supportEval b (supportSite z c) < supportEval b (supportSite z b)
  rightSupport : supportEval c (supportSite z b) < supportEval c (supportSite z c)

private theorem Link.join {z : Row → ℝ} {a b c : Row} (u : Link z a b) (v : Link z b c) :
    Link z a c := by
  refine ⟨u.slope.trans v.slope, u.rise.trans v.rise, ?_, ?_⟩
  · refine lt_trans ?_ u.leftSupport
    have h := v.leftSupport
    have d := mul_nonneg (sub_nonneg.mpr u.slope) (sub_nonneg.mpr v.rise.le)
    unfold supportEval at h ⊢
    linarith only [h,d]
  · refine lt_trans ?_ v.rightSupport
    have h := u.rightSupport
    have d := mul_nonneg (sub_nonneg.mpr v.slope) (sub_nonneg.mpr u.rise.le)
    unfold supportEval at h ⊢
    linarith only [h,d]

private theorem actual_lt {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1 / (R : ℝ)) (b c : Row)
    (hg : 8*K*H < gap b c*R) : supportEval b (supportSite z c) < supportEval b (supportSite z b) := by
  have eg : midVal b b - midVal b c = (gap b c:ℝ) / ((K:ℝ)*H) := by
    simp only [midVal, supportEta, sx, sy, gap, Int.cast_add, Int.cast_mul, Int.cast_sub]
    field_simp [hpK.ne', hpH.ne']; ring
  have hg' : 8/(R:ℝ) < midVal b b - midVal b c := by
    rw [eg, div_lt_div_iff₀ hpR (mul_pos hpK hpH)]
    rw [← mul_assoc]
    exact_mod_cast hg
  have h1 := (abs_le.mp (eval_close hx b c)).2
  have h2 := (abs_le.mp (eval_close hx b b)).1
  simp only [div_eq_mul_inv] at hg' h1 h2
  linarith only [hg',h1,h2, inv_pos.mpr hpR]

private theorem link_step {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1 / (R : ℝ))
    (i : ℕ) (hi : i+1 < 337) (hb : block i = block (i+1)) : Link z (ordered i) (ordered (i+1)) := by
  let b := ordered i
  let c := ordered (i+1)
  change Link z b c
  obtain ⟨h1,h2,h3,h4⟩ := links (⟨i,by omega⟩ : Fin 336) hb
  refine ⟨?_, ?_, actual_lt hx b c h3, actual_lt hx c b h4⟩
  · apply div_le_div_of_nonneg_right _ hpH.le
    exact_mod_cast h1
  · have hg : 4/(R:ℝ) < sy c - sy b := by
      rw [sy, sy, ← sub_div, div_lt_div_iff₀ hpR hpK]; exact_mod_cast h2
    have h1 := (abs_le.mp (coords_close hx b).2).2
    have h2 := (abs_le.mp (coords_close hx c).2).1
    simp only [div_eq_mul_inv] at hg h1 h2
    linarith only [hg,h1,h2,inv_pos.mpr hpR]

private theorem span {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1 / (R : ℝ))
    {i j : ℕ} (hij : i < j) (hj : j < 337) (hb : block i = block j) : Link z (ordered i) (ordered j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst i; exact link_step hx j hj hb
    · have hmiddle : block i = block j ∧ block j = block (j+1) := by
        unfold block at hb ⊢; split_ifs at * <;> omega
      exact (ih (by omega) (by omega) hmiddle.1).join (link_step hx j hj hmiddle.2)

end SupportAux

/-- At rotation zero the parity condition amounts to lying in the same sector. -/
theorem support_same {z : Row → ℝ} (hx : ∀ i, |z i - x0 i| ≤ 1 / (R : ℝ))
    (b c : Row) (hsector : sector (baseVert b) = sector (baseVert c)) (hne : c ≠ b) :
    supportEval b (supportSite z c) < supportEval b (supportSite z b) := by
  have hs (d : Row) : sector (baseVert d) = block (rank d) := by
    simpa only [order_rank] using sector_order (⟨rank d,rank_lt d⟩ : Row)
  have hb := (hs b).symm.trans (hsector.trans (hs c))
  have ne : rank b ≠ rank c := by
    intro h; exact hne (by simpa only [order_rank] using congrArg ordered h.symm)
  rcases lt_or_gt_of_ne ne with hl | hl
  · simpa only [order_rank] using (span hx hl (rank_lt c) hb).leftSupport
  · simpa only [order_rank] using (span hx hl (rank_lt b) hb.symm).rightSupport

end
end E97Core
