import Submission.ArDefs

/-! Arithmetic meaning of equality and opposition of leading-unit residues. -/

namespace E126Aux

private lemma plus_vp_aux {p a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) :
    (redPlus a b).factorization p = if a.factorization p = b.factorization p then
      (ordCompl[p] a + ordCompl[p] b).factorization p else 0 := by
  unfold redPlus
  rw [Nat.factorization_div (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)),
    Finsupp.tsub_apply, Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
  split_ifs with h
  · have hab : a + b = (ordProj[p] a) * ((ordCompl[p] a) + (ordCompl[p] b)) := by
      rw [mul_add, Nat.ordProj_mul_ordCompl_eq_self a, h, Nat.ordProj_mul_ordCompl_eq_self b]
    have hn := add_pos (Nat.ordCompl_pos p ha.ne') (Nat.ordCompl_pos p hb.ne')
    rw [hab, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn.ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp, h, min_self]
    omega
  · have hsmall {x y : ℕ} (hx : 0<x) (hy : 0<y) (hlt : x.factorization p < y.factorization p) :
        (x + y).factorization p ≤ x.factorization p := by
      by_contra! hbig
      have hd := (hp.pow_dvd_iff_le_factorization hy.ne').2 (Nat.succ_le_of_lt hlt)
      have ha' := (Nat.dvd_add_iff_left hd).2 <| (hp.pow_dvd_iff_le_factorization (add_pos hx hy).ne').2 hbig
      exact (Nat.not_succ_le_self _) <| (hp.pow_dvd_iff_le_factorization hx.ne').1 ha'
    rcases lt_or_gt_of_ne h with hab | hab
    · rw [min_eq_left hab.le]; exact Nat.sub_eq_zero_of_le (hsmall ha hb hab)
    · rw [min_eq_right hab.le, add_comm]; exact Nat.sub_eq_zero_of_le (hsmall hb ha hab)

private lemma minus_vp_aux {p a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hne : a ≠ b) :
    (redMinus a b).factorization p = if a.factorization p = b.factorization p then
      (Nat.dist (ordCompl[p] a) (ordCompl[p] b)).factorization p else 0 := by
  unfold redMinus
  have h₁ := Nat.gcd_dvd_left a b
  have h₂ := Nat.gcd_dvd_right a b
  have hd : a.gcd b ∣ a.dist b := Nat.dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)
  rw [Nat.factorization_div hd,
    Finsupp.tsub_apply, Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
  split_ifs with h
  · have hab : Nat.dist a b = (ordProj[p] a) * (Nat.dist (ordCompl[p] a) (ordCompl[p] b)) := by
      simp only [Nat.dist, Nat.mul_add, Nat.mul_sub, Nat.ordProj_mul_ordCompl_eq_self a]
      rw [h, Nat.ordProj_mul_ordCompl_eq_self b]
    have hn : Nat.dist (ordCompl[p] a) (ordCompl[p] b) ≠ 0 := by
      intro hn; rw [hn, mul_zero] at hab; exact hne (Nat.eq_of_dist_eq_zero hab)
    rw [hab, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn, Finsupp.add_apply,
      Nat.factorization_pow_self hp, h, min_self]
    omega
  · have hsmall {x y : ℕ} (hx : 0<x) (hy : 0<y) (hne' : x ≠ y)
        (hlt : x.factorization p < y.factorization p) : (Nat.dist x y).factorization p ≤ x.factorization p := by
      by_contra! hbig
      have hd := (hp.pow_dvd_iff_le_factorization hy.ne').2 (Nat.succ_le_of_lt hlt)
      have hf := (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne').ne').2 hbig
      apply Nat.not_succ_le_self (x.factorization p)
      apply (hp.pow_dvd_iff_le_factorization hx.ne').1
      rcases le_total x y with hxy | hyx
      · rw [Nat.dist_eq_sub_of_le hxy] at hf
        exact (Nat.dvd_sub_iff_right hxy hd).1 hf
      · rw [Nat.dist_eq_sub_of_le_right hyx] at hf
        exact (Nat.dvd_sub_iff_left hyx hd).1 hf
    rcases lt_or_gt_of_ne h with hab | hab
    · rw [min_eq_left hab.le]; exact Nat.sub_eq_zero_of_le (hsmall ha hb hne hab)
    · rw [min_eq_right hab.le, Nat.dist_comm]; exact Nat.sub_eq_zero_of_le (hsmall hb ha hne.symm hab)

private lemma units_ne_aux {p a b : ℕ} (hne : a ≠ b) (h : a.factorization p = b.factorization p) :
    ordCompl[p] a ≠ ordCompl[p] b := by
  intro heq
  apply hne
  calc
    a = (ordProj[p] a) * (ordCompl[p] a) := (Nat.ordProj_mul_ordCompl_eq_self a p).symm
    _ = (ordProj[p] b) * (ordCompl[p] b) := congrArg₂ (· * ·) (congrArg (p ^ ·) h) heq
    _ = b := Nat.ordProj_mul_ordCompl_eq_self b p

private lemma cast_eq_iff_dist_dvd (x y m : ℕ) :
    (x : ZMod m) = y ↔ m ∣ Nat.dist x y := by
  rcases le_total x y with h | h
  · rw [eq_comm, Nat.dist_eq_sub_of_le h, ← sub_eq_zero, ← Nat.cast_sub h, ZMod.natCast_eq_zero_iff]
  · rw [Nat.dist_eq_sub_of_le_right h, ← sub_eq_zero, ← Nat.cast_sub h, ZMod.natCast_eq_zero_iff]

private lemma cast_eq_neg_iff_add_dvd (x y m : ℕ) :
    (x : ZMod m) = -y ↔ m ∣ x+y := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

theorem arCode_eq_iff {p k a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hab : a ≠ b) :
    arCode p k a = arCode p k b ↔ k < (redMinus a b).factorization p - trim p := by
  simp only [arCode, Prod.mk.injEq, cast_eq_iff_dist_dvd, minus_vp_aux hp ha hb hab]
  split_ifs with h
  · rw [hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne (units_ne_aux hab h)).ne']
    simp only [h, true_and]
    omega
  · simp [h]

theorem arCode_opp_iff {p k a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) :
    arCode p k a = arOpp p k (arCode p k b) ↔ k < plusDepth p a b := by
  simp only [arCode, arOpp, Prod.mk.injEq, cast_eq_neg_iff_add_dvd, plusDepth, plus_vp_aux hp ha hb]
  split_ifs with h
  · rw [hp.pow_dvd_iff_le_factorization (add_pos (Nat.ordCompl_pos p ha.ne') (Nat.ordCompl_pos p hb.ne')).ne']
    simp only [h, true_and]
    omega
  · simp [h]

private lemma dist_two_dvd_iff (x y : ℕ) : 2 ∣ Nat.dist x y ↔ 2 ∣ x + y := by
  unfold Nat.dist; omega

theorem trim_diff {p a b : ℕ} (hp : p.Prime) (ha : 0<a) (hb : 0<b) (hab : a ≠ b) :
    (((redMinus a b).factorization p - trim p : ℕ) : ℝ) - (plusDepth p a b : ℝ) =
      ((redMinus a b).factorization p : ℝ) - ((redPlus a b).factorization p : ℝ) := by
  by_cases htwo : p = 2
  · subst p
    simp only [plusDepth, trim, if_true, plus_vp_aux hp ha hb, minus_vp_aux hp ha hb hab]
    split_ifs with h
    · have hsame := dist_two_dvd_iff (ordCompl[2] a) (ordCompl[2] b)
      rw [hp.dvd_iff_one_le_factorization (Nat.dist_pos_of_ne (units_ne_aux hab h)).ne',
          hp.dvd_iff_one_le_factorization (add_pos (Nat.ordCompl_pos _ ha.ne')
            (Nat.ordCompl_pos _ hb.ne')).ne'] at hsame
      by_cases hlow : 1 ≤ (Nat.dist (ordCompl[2] a) (ordCompl[2] b)).factorization 2
      · rw [Nat.cast_sub hlow, Nat.cast_sub (hsame.1 hlow)]; ring
      · have hl : (Nat.dist (ordCompl[2] a) (ordCompl[2] b)).factorization 2 = 0 := by omega
        have hr : (ordCompl[2] a + ordCompl[2] b).factorization 2 = 0 := by omega
        simp [hl, hr]
    · simp
  · simp [plusDepth, trim, htwo]

private lemma arCode_nonself {p k a : ℕ} (hp : p.Prime) (ha : 0<a) :
    arCode p k a ≠ arOpp p k (arCode p k a) := by
  intro h
  have hu := congrArg Prod.snd h
  change ((ordCompl[p] a : ℕ) : ZMod (p ^ (k+1+trim p))) = - (ordCompl[p] a : ℕ) at hu
  have hd := (cast_eq_neg_iff_add_dvd _ _ _).1 hu
  rw [← mul_two] at hd
  have hc := (Nat.coprime_ordCompl hp ha.ne').pow_left (k+1+trim p)
  have hle : p ^ (k+1+trim p) ≤ 2 := Nat.le_of_dvd (by decide) (hc.dvd_of_dvd_mul_left hd)
  by_cases he : p=2
  · subst p
    simp only [trim, if_true] at hle
    have hh : 2^2 ≤ 2^(k+1+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hh : p^1 ≤ p^(k+1+trim p) := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_one] at hh
    have := hp.two_le
    omega

theorem high_share {q k a x y : ℕ} (hq : q.Prime) (ha : 0<a) (hx : 0<x) (hy : 0<y)
    (hxk : k < plusDepth q a x) (hyk : k < plusDepth q a y) :
    levScore (arCode q k) (arOpp q k) x y = 1 := by
  obtain heq : arOpp q k (arCode q k x) = arOpp q k (arCode q k y) :=
    ((arCode_opp_iff hq ha hx).2 hxk).symm.trans ((arCode_opp_iff hq ha hy).2 hyk)
  have hxyeq := (arOpp_involutive q k).injective heq
  simp [levScore, hxyeq, arCode_nonself hq hy]

end E126Aux
