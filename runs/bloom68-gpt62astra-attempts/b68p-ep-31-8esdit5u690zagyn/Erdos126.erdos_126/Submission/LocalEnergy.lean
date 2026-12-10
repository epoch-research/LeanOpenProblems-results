import Submission.SignedCount

namespace Erdos126Aux

private def levelTag (p e x : ℕ) : ℕ × ZMod (p ^ e) :=
  (x.factorization p, (ordCompl[p] x : ℕ))

private def oppositeTag {m : ℕ} (t : ℕ × ZMod m) : ℕ × ZMod m := (t.1, -t.2)

private def levelSign (p e x y : ℕ) : ℤ :=
  (if levelTag p e x = levelTag p e y then 1 else 0) -
    (if levelTag p e x = oppositeTag (levelTag p e y) then 1 else 0)

private lemma gcd_dist_right (x y : ℕ) : (Nat.dist x y).gcd y = x.gcd y := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.gcd_self_sub_left h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.gcd_sub_self_left h]

/-- When the second shell is higher, the valuations of both the distance and the sum
are the first shell. Indeed, taking the gcd with `y` takes the minimum with its shell. -/
private lemma val_dist_eq_add_of_lt {p x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hlt : x.factorization p < y.factorization p) :
    (Nat.dist x y).factorization p = (x + y).factorization p := by
  have hxy : x ≠ y := ne_of_apply_ne (fun n : ℕ => n.factorization p) hlt.ne
  have h (n : ℕ) (hn : n ≠ 0) (hg : n.gcd y = x.gcd y) :
      n.factorization p = x.factorization p := by
    have he := congrArg (fun z : ℕ => z.factorization p) hg
    simp only [Nat.factorization_gcd hn hy.ne', Nat.factorization_gcd hx.ne' hy.ne',
      Finsupp.inf_apply] at he
    change min (n.factorization p) (y.factorization p) =
        min (x.factorization p) (y.factorization p) at he
    omega
  exact (h _ (Nat.dist_pos_of_ne hxy).ne' (gcd_dist_right x y)).trans
    (h _ (by omega) (Nat.gcd_add_self_left y x)).symm

private lemma residue_eq_iff (u v m : ℕ) :
    (u : ZMod m) = (v : ZMod m) ↔ m ∣ Nat.dist u v := by
  rcases le_total u v with h | h
  · rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le h]
  · rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h,
      Nat.dist_eq_sub_of_le_right h]

private lemma residue_eq_neg_iff (u v m : ℕ) :
    (u : ZMod m) = -(v : ZMod m) ↔ m ∣ u + v := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

/-- Count the levels of a nonzero integer when the cutoff reaches its valuation. -/
private lemma count_powers {p n L : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hL : n.factorization p ≤ L) :
    (∑ i ∈ Finset.range L, if p ^ (i + 1) ∣ n then (1 : ℤ) else 0) = n.factorization p := by
  have hr : (Finset.range L).filter (fun i => i + 1 ≤ n.factorization p) =
      Finset.range (n.factorization p) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [hp.pow_dvd_iff_le_factorization hn, Finset.sum_boole, hr, Finset.card_range]

/-- If `d` is the full gcd of the pair and `g` its valuation, bounding `n / d`
bounds the valuation of the shell-reduced integer `u = n / p ^ g`. -/
private lemma count_reduced_levels {p Q d g n u : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hprod : p ^ g * u = n) (hd : d ∣ n) (hg : d.factorization p = g) (hle : n / d ≤ Q) :
    (∑ i ∈ Finset.range (Nat.log p Q), if p ^ (i + 1) ∣ u then (1 : ℤ) else 0) =
      (n.factorization p : ℤ) - g := by
  have hu : u ≠ 0 := right_ne_zero_of_mul (hprod.trans_ne hn.ne')
  have hval : n.factorization p = g + u.factorization p := by
    rw [← hprod, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same]
  have hdiv : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have hcut := Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hdiv.ne').trans hle)
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, hg, hval, Nat.add_sub_cancel_left] at hcut
  rw [count_powers hp hu hcut, hval]
  omega

/-- The signed levels up to `log_p Q` give the exact integer valuation difference. -/
private lemma sum_levelSign {p Q x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hQ : primSum x y ≤ Q) :
    (∑ i ∈ Finset.range (Nat.log p Q), levelSign p (i + 1) x y) =
      ((Nat.dist x y).factorization p : ℤ) - (x + y).factorization p := by
  by_cases h : x.factorization p = y.factorization p
  · let g := x.factorization p
    let u := ordCompl[p] x
    let v := ordCompl[p] y
    have hxu : p ^ g * u = x := Nat.ordProj_mul_ordCompl_eq_self x p
    have hyv : p ^ g * v = y := by
      change p ^ (x.factorization p) * v = y
      rw [h]
      exact Nat.ordProj_mul_ordCompl_eq_self y p
    have hg : (x.gcd y).factorization p = g := by
      simp only [Nat.factorization_gcd hx.ne' hy.ne', Finsupp.inf_apply, ← h, inf_idem, g]
    have hdist : p ^ g * Nat.dist u v = Nat.dist x y := by
      rw [← Nat.dist_mul_left, hxu, hyv]
    have hsum : p ^ g * (u + v) = x + y := by rw [mul_add, hxu, hyv]
    have hd : x.gcd y ∣ Nat.dist x y := by
      rw [← gcd_dist_right x y]
      exact Nat.gcd_dvd_left _ _
    have hle : Nat.dist x y / x.gcd y ≤ primSum x y :=
      Nat.div_le_div_right (by unfold Nat.dist; omega)
    have hD := count_reduced_levels hp (Nat.dist_pos_of_ne hxy) hdist hd hg (hle.trans hQ)
    have hS := count_reduced_levels hp (add_pos hx hy) hsum
      (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)) hg hQ
    have he (e : ℕ) : levelSign p e x y =
        (if p ^ e ∣ Nat.dist u v then (1 : ℤ) else 0) -
          (if p ^ e ∣ u + v then 1 else 0) := by
      simp only [levelSign, levelTag, oppositeTag, Prod.mk.injEq, and_iff_right h,
        residue_eq_iff, residue_eq_neg_iff, u, v]
    simp only [he, Finset.sum_sub_distrib, hD, hS]
    omega
  · have hval : (Nat.dist x y).factorization p = (x + y).factorization p := by
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact val_dist_eq_add_of_lt hx hy hlt
      · simpa only [Nat.dist_comm y x, add_comm y x] using val_dist_eq_add_of_lt hy hx hgt
    simp [levelSign, levelTag, oppositeTag, h, hval]

/-- Summing the signed local energy of `p` over ordered distinct pairs loses at most
one `log Q` per element of `C`. -/
theorem local_energy (C : Finset ℕ) (p Q : ℕ) (hp : p.Prime) (hQ : 0 < Q)
    (hc : ∀ x ∈ C, 0 < x) (hcQ : ∀ x ∈ C, ∀ y ∈ C, primSum x y ≤ Q) :
    -(C.card : ℝ) * Real.log (Q : ℝ) ≤ ∑ xy ∈ C.offDiag, energy p xy.1 xy.2 := by
  let L := Nat.log p Q
  have hlevel (e : ℕ) : -(C.card : ℤ) ≤ ∑ xy ∈ C.offDiag, levelSign p e xy.1 xy.2 := by
    apply signed_level_bound C (levelTag p e) oppositeTag
    intro t
    simp [oppositeTag]
  have hZ : -(C.card : ℤ) * L ≤ ∑ xy ∈ C.offDiag,
      (((Nat.dist xy.1 xy.2).factorization p : ℤ) - (xy.1 + xy.2).factorization p) := calc
    -(C.card : ℤ) * L = ∑ _i ∈ Finset.range L, -(C.card : ℤ) := by simp [mul_comm]
    _ ≤ ∑ i ∈ Finset.range L, ∑ xy ∈ C.offDiag, levelSign p (i + 1) xy.1 xy.2 :=
      Finset.sum_le_sum fun i _ => hlevel (i + 1)
    _ = ∑ xy ∈ C.offDiag, ∑ i ∈ Finset.range L, levelSign p (i + 1) xy.1 xy.2 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro xy hxy
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
      exact sum_levelSign hp (hc _ hx) (hc _ hy) hne (hcQ _ hx _ hy)
  have hR : -(C.card : ℝ) * L ≤ ∑ xy ∈ C.offDiag,
      (((Nat.dist xy.1 xy.2).factorization p : ℝ) - (xy.1 + xy.2).factorization p) := by
    exact_mod_cast hZ
  have hlog : (L : ℝ) * Real.log (p : ℝ) ≤ Real.log (Q : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) L)
    exact_mod_cast Nat.pow_log_le_self p hQ.ne'
  calc
    -(C.card : ℝ) * Real.log (Q : ℝ) ≤ -(C.card : ℝ) * (L * Real.log (p : ℝ)) :=
      mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (Nat.cast_nonneg _))
    _ = (-(C.card : ℝ) * L) * Real.log (p : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ _ := by
      simpa only [energy, Finset.sum_mul] using
        mul_le_mul_of_nonneg_right hR (Real.log_natCast_nonneg p)

end Erdos126Aux
