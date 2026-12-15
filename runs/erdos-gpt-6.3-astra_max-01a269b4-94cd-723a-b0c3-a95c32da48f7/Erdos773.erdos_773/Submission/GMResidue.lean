import Submission.GMData

/-! # Low angular modes on residue classes of the square shell

Any two residue classes can be matched by a translation in `box m`, except for
points in two thin square bands. On the common interior the normalized direction
and the inverse-square weight both vary slowly.
-/
noncomputable section
open Filter Finset
namespace E773.GM

private lemma norm_emb_ge {r : ℕ} {x : ZZ} (hx : x ∈ shell r) : (r:ℝ) ≤ ‖emb x‖ := by
  have h : (r:ℝ) ≤ ((max x.1.natAbs x.2.natAbs : ℕ) : ℝ) := by
    exact_mod_cast (mem_shell.mp hx).1
  simp only [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs] at h
  refine h.trans (max_le ?_ ?_)
  · simpa [emb] using Complex.abs_re_le_norm (emb x)
  · simpa [emb] using Complex.abs_im_le_norm (emb x)

private lemma norm_emb_le {m : ℕ} {h : ZZ} (hh : h ∈ box m) : ‖emb h‖ ≤ 2*(m:ℝ) := by
  obtain ⟨h₁,h₂⟩ := mem_box.mp hh
  unfold emb
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast, two_mul]
  exact add_le_add (by exact_mod_cast mem_bs_abs.mp h₁) (by exact_mod_cast mem_bs_abs.mp h₂)

/-- The power map on the unit circle has Lipschitz constant at most `|j|`. -/
private lemma unit_zpow_diff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (j : ℤ) :
    ‖a^j - b^j‖ ≤ |(j:ℝ)| * ‖a-b‖ := by
  have hn (n : ℕ) : ‖a^n - b^n‖ ≤ (n:ℝ) * ‖a-b‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (b^n*a) _).trans ?_
      rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_pow, ha, hb, one_pow, one_mul, mul_one]
      exact add_le_add ih le_rfl
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using hn n
  · have hne (c : ℂ) (hc : ‖c‖ = 1) : c^n ≠ 0 := norm_ne_zero_iff.mp (by simp [hc])
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_sub_inv (hne a ha) (hne b hb),
      norm_div, norm_mul, norm_sub_rev (b^n)]
    simpa [ha, hb] using hn n

/-- Compare directions without making a choice of branch for the angle difference. -/
private lemma mode_diff {r : ℝ} (hr : 0 < r) {u v : ℂ} (hu : r ≤ ‖u‖) (j : ℤ) :
    ‖Vdc.mode j u - Vdc.mode j v‖ ≤ |(j:ℝ)| * (2 * ‖u-v‖ / r) := by
  let f (z : ℂ) := Complex.exp (z.arg * Complex.I)
  have hf (z : ℂ) : ‖f z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hm (z : ℂ) : Vdc.mode j z = (f z)^j := by
    unfold Vdc.mode f
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  rw [hm, hm]
  refine (unit_zpow_diff (hf u) (hf v) j).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  apply (le_div_iff₀' hr).mpr
  have hid : (‖u‖:ℂ) * (f u - f v) = (u-v) - ((‖u‖ - ‖v‖ : ℝ):ℂ) * f v := by
    rw [mul_sub, Complex.ofReal_sub, sub_mul]
    unfold f
    rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
    ring
  calc
    _ ≤ ‖u‖ * ‖f u - f v‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = ‖(u-v) - ((‖u‖ - ‖v‖ : ℝ):ℂ) * f v‖ := by
      rw [← hid, norm_mul, Complex.norm_of_nonneg (norm_nonneg _)]
    _ ≤ ‖u-v‖ + ‖((‖u‖ - ‖v‖ : ℝ):ℂ) * f v‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul, hf, mul_one, Complex.norm_real, Real.norm_eq_abs, two_mul]
      exact add_le_add le_rfl (abs_norm_sub_norm_le _ _)

private lemma inv_sq_diff {r : ℝ} (hr : 0 < r) {u v : ℂ} (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    |1/‖u‖^2 - 1/‖v‖^2| ≤ 2 * ‖u-v‖ / r^3 := by
  have hu' := hr.trans_le hu
  have hv' := hr.trans_le hv
  have hd : |‖u‖⁻¹ - ‖v‖⁻¹| ≤ ‖u-v‖/r^2 := by
    rw [inv_sub_inv hu'.ne' hv'.ne', abs_div, abs_of_pos (mul_pos hu' hv'), abs_sub_comm, sq]
    exact div_le_div₀ (norm_nonneg _) (abs_norm_sub_norm_le u v) (mul_pos hr hr)
      (mul_le_mul hu hv hr.le (norm_nonneg _))
  have hs : |‖u‖⁻¹ + ‖v‖⁻¹| ≤ r⁻¹ + r⁻¹ := by
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add (inv_anti₀ hr hu) (inv_anti₀ hr hv)
  rw [one_div, one_div, ← inv_pow, ← inv_pow, sq_sub_sq, abs_mul]
  refine (mul_le_mul hs hd (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

private lemma atom_bound {r : ℕ} (hr : 0 < r) {x : ZZ} (hx : x ∈ shell r) :
    atom x ≤ 1/(r:ℝ)^2 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (norm_emb_ge hx) _)

private lemma norm_modeTerm_le {r : ℕ} (hr : 0 < r) {x : ZZ} (hx : x ∈ shell r) (j : ℤ) :
    ‖modeTerm j x‖ ≤ 1/(r:ℝ)^2 := by
  rw [modeTerm, norm_mul, Vdc.norm_mode, mul_one, Complex.norm_of_nonneg (by unfold atom; positivity)]
  exact atom_bound hr hx

private lemma modeTerm_shift_le {r m : ℕ} (hr : 0 < r) {h x : ZZ} (hh : h ∈ box m)
    (hx : x ∈ shell r) (hy : x+h ∈ shell r) (j : ℤ) :
    ‖modeTerm j x - modeTerm j (x+h)‖ ≤ 4*(m:ℝ)*(1+|(j:ℝ)|)/(r:ℝ)^3 := by
  have hr' : 0 < (r:ℝ) := by positivity
  have hd : ‖emb x - emb (x+h)‖ ≤ 2*(m:ℝ) := by
    rw [show emb x - emb (x+h) = -emb h by simp [emb]; ring, norm_neg]
    exact norm_emb_le hh
  have ha := inv_sq_diff hr' (norm_emb_ge hx) (norm_emb_ge hy)
  have hm := mode_diff hr' (v := emb (x+h)) (norm_emb_ge hx) j
  unfold modeTerm
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((atom (x+h):ℂ) * Vdc.mode j (emb x)) _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Vdc.norm_mode, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg (by unfold atom; positivity)]
  refine (add_le_add ha (mul_le_mul (atom_bound hr hy) hm (norm_nonneg _) (by positivity))).trans ?_
  calc
    _ ≤ 2 * (2*(m:ℝ)) / (r:ℝ)^3 + 1/(r:ℝ)^2 * (|(j:ℝ)| * (2 * (2*(m:ℝ)) / (r:ℝ))) := by
      gcongr
    _ = _ := by ring

private lemma neg_mem_box {m : ℕ} {h : ZZ} (hh : h ∈ box m) : -h ∈ box m := by
  simpa [mem_box_max] using hh

private lemma rad_shift (x : ZZ) {m : ℕ} {h : ZZ} (hh : h ∈ box m) :
    max (x+h).1.natAbs (x+h).2.natAbs ≤ max x.1.natAbs x.2.natAbs + m := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (mem_box_max.mp hh)
  exact max_le ((Int.natAbs_add_le x.1 h.1).trans (Nat.add_le_add (le_max_left _ _) h₁))
    ((Int.natAbs_add_le x.2 h.2).trans (Nat.add_le_add (le_max_right _ _) h₂))

private lemma card_band {r m a : ℕ} (hr : 0 < r) (ha : a+m ≤ 2*r) :
    (box (a+m) \ box a).card ≤ 20*r*m := by
  have h : box a ⊆ box (a+m) := fun _ hx =>
    mem_box_max.mpr ((mem_box_max.mp hx).trans (Nat.le_add_right _ _))
  rw [card_sdiff_of_subset h, card_box, card_box, Nat.sub_le_iff_le_add]
  nlinarith [Nat.mul_le_mul_right m ha, Nat.mul_le_mul_right m (show 1 ≤ r from hr)]

/-- Only two bands of width `m` can leave the shell under translation by `h`. -/
private lemma card_boundary {r m : ℕ} (hr : 0 < r) (hm : m ≤ r) {h : ZZ} (hh : h ∈ box m) :
    ((shell r).filter fun x => x+h ∉ shell r).card ≤ 40*r*m := by
  let a := r-1
  let b := 2*r-m-1
  have hsub : ((shell r).filter fun x => x+h ∉ shell r) ⊆
      (box (a+m) \ box a) ∪ (box (b+m) \ box b) := by
    intro x hx
    have h₁ := rad_shift x hh
    have h₂ := rad_shift (x+h) (neg_mem_box hh)
    rw [add_neg_cancel_right] at h₂
    simp only [mem_filter, mem_shell] at hx
    simp only [Finset.mem_union, Finset.mem_sdiff, mem_box_max]
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_band hr (a:=a) (m:=m) (by omega))
    (card_band hr (a:=b) (m:=m) (by omega))).trans_eq ?_
  ring

private lemma card_shell_le {r : ℕ} (hr : 0 < r) : (shell r).card ≤ 25*r^2 := by
  refine (card_le_card (shell_subset_box r)).trans ?_
  rw [card_box]
  calc
    _ ≤ (5*r)^2 := by gcongr; omega
    _ = _ := by ring

private lemma norm_sum_bound {α : Type*} {s : Finset α} {F : α → ℂ} {B : ℝ}
    (h : ∀ x ∈ s, ‖F x‖ ≤ B) : ‖∑ x ∈ s, F x‖ ≤ (s.card:ℝ) * B := by
  simpa only [sum_const, nsmul_eq_mul] using norm_sum_le_of_le s (n:=fun _ => B) h

section Translation
variable {r m : ℕ} [NeZero m]

private def shellClass (r : ℕ) (z : GU.Pair m) :=
  (shell r).filter fun x => GU.ofInt m x = z

private def overlap (r : ℕ) (z : GU.Pair m) (h : ZZ) :=
  (shellClass r z).filter fun x => x+h ∈ shell r

private lemma cls_eq (r : ℕ) (j : ℤ) (z : GU.Pair m) :
    clsSum r 1 j z = ∑ x ∈ shellClass r z, modeTerm j x := by
  simp [clsSum, shellClass]

/-- The discarded portion of one class costs at most the weight of both boundary bands. -/
private lemma boundary_cost (hr : 0 < r) (hm : m ≤ r) {h : ZZ} (hh : h ∈ box m)
    (j : ℤ) (z : GU.Pair m) :
    ‖clsSum r 1 j z - ∑ x ∈ overlap r z h, modeTerm j x‖ ≤ 40*(m:ℝ)/(r:ℝ) := by
  let T := (shellClass r z).filter fun x => x+h ∉ shell r
  have hsub : T ⊆ (shell r).filter fun x => x+h ∉ shell r := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, ht⟩
  have hc : (T.card : ℝ) ≤ 40*(r:ℝ)*(m:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_boundary hr hm hh)
  have he : (∑ x ∈ overlap r z h, modeTerm j x) + ∑ x ∈ T, modeTerm j x = clsSum r 1 j z := by
    rw [cls_eq]
    exact sum_filter_add_sum_filter_not (shellClass r z) (fun x => x+h ∈ shell r) (modeTerm j)
  rw [← he, add_sub_cancel_left]
  refine (norm_sum_bound (B:=1/(r:ℝ)^2) fun x hx =>
    norm_modeTerm_le hr (mem_filter.mp (hsub hx)).1 j).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  field_simp

omit [NeZero m] in
/-- Translation exactly matches the two classes on their common interior. -/
private lemma interior_cost (hr : 0 < r) {h : ZZ} (hh : h ∈ box m)
    (j : ℤ) {z w : GU.Pair m} (hw : z + GU.ofInt m h = w) :
    ‖(∑ x ∈ overlap r z h, modeTerm j x) - ∑ y ∈ overlap r w (-h), modeTerm j y‖ ≤
      100*(m:ℝ)*(1+|(j:ℝ)|)/(r:ℝ) := by
  have he : (∑ x ∈ overlap r z h, modeTerm j (x+h)) =
      ∑ y ∈ overlap r w (-h), modeTerm j y := by
    refine sum_equiv (Equiv.addRight h) ?_ (fun _ _ => rfl)
    intro x
    change x ∈ overlap r z h ↔ x+h ∈ overlap r w (-h)
    have hadd : GU.ofInt m (x+h) = GU.ofInt m x + GU.ofInt m h := by
      apply Prod.ext <;> simp [GU.ofInt]
    have heq : GU.ofInt m (x+h) = w ↔ GU.ofInt m x = z := by
      rw [hadd, ← hw, add_right_cancel_iff]
    simp only [overlap, shellClass, mem_filter, add_neg_cancel_right, heq]
    tauto
  have hsub : overlap r z h ⊆ shell r := (filter_subset _ _).trans (filter_subset _ _)
  have hc : ((overlap r z h).card : ℝ) ≤ 25*(r:ℝ)^2 := by
    exact_mod_cast (card_le_card hsub).trans (card_shell_le hr)
  rw [← he, ← sum_sub_distrib]
  refine (norm_sum_bound (B:=4*(m:ℝ)*(1+|(j:ℝ)|)/(r:ℝ)^3) fun x hx =>
    modeTerm_shift_le hr hh (hsub hx) (mem_filter.mp hx).2 j).trans ?_
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  field_simp
  ring

private lemma cls_diff (hr : 0 < r) (hm : m ≤ r) (j : ℤ) (z w : GU.Pair m) :
    ‖clsSum r 1 j z - clsSum r 1 j w‖ ≤ 180*(m:ℝ)*(1+|(j:ℝ)|)/(r:ℝ) := by
  let h := liftPair m (w-z)
  have hh : h ∈ box m := by
    simp only [h, liftPair, mem_box_max, Int.natAbs_natCast, max_le_iff]
    exact ⟨(ZMod.val_lt _).le, (ZMod.val_lt _).le⟩
  have hw : z + GU.ofInt m h = w := by
    have hred (a : GU.Pair m) : GU.ofInt m (liftPair m a) = a := by simp [GU.ofInt, liftPair]
    rw [hred]
    abel
  let S (v : GU.Pair m) (d : ZZ) := ∑ x ∈ overlap r v d, modeTerm j x
  have h₁ := boundary_cost hr hm hh j z
  have h₂ := interior_cost hr hh j hw
  have h₃ := boundary_cost hr hm (neg_mem_box hh) j w
  rw [norm_sub_rev] at h₃
  refine (norm_sub_le_norm_sub_add_norm_sub _ (S z h) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ (S w (-h)) _).trans
    (add_le_add h₂ h₃))).trans ?_
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (abs_nonneg (j:ℝ))]

/-- Average the pairwise estimate over the target residue class. -/
private lemma residue_finite (hr : 0 < r) (hm : m ≤ r) (j : ℤ) (z : GU.Pair m) :
    ‖clsSum r 1 j z - modeSum r j / (m:ℂ)^2‖ ≤ 180*(m:ℝ)*(1+|(j:ℝ)|)/(r:ℝ) := by
  have hs : (∑ w : GU.Pair m, clsSum r 1 j w) = modeSum r j := by
    simp only [cls_eq, shellClass, modeSum, sum_fiberwise]
  have he : (∑ w : GU.Pair m, (clsSum r 1 j z - clsSum r 1 j w)) / (m:ℂ)^2 =
      clsSum r 1 j z - modeSum r j / (m:ℂ)^2 := by
    rw [sum_sub_distrib, sub_div, hs]
    exact congrArg (fun t => t - modeSum r j / (m:ℂ)^2) (GU.avgPairs_const m (clsSum r 1 j z))
  rw [← he, norm_div, norm_pow, Complex.norm_natCast]
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)).mpr
  refine (norm_sum_bound (B:=180*(m:ℝ)*(1+|(j:ℝ)|)/(r:ℝ)) fun w _ =>
    cls_diff hr hm j z w).trans_eq ?_
  rw [card_univ, GU.card_pair, Nat.cast_pow, mul_comm]

end Translation

/-- Low angular modes have the same mass on every mild residue class, up to tiny error. -/
theorem lowResidue [Scale] : LowResidue := by
  intro j m inst z hm hj
  have ht : Tiny (rpowH (1/4) / rH) := by
    rw [div_eq_mul_inv, ← rpowH_one, ← rpowH_neg, ← rpowH_add]
    exact tiny_rpowH (by norm_num)
  have hb := ((mild_const 180).mul hm).mul_tiny (tiny_inv_rH.add ht)
  apply hb.mono (vc_nonneg _)
  to_ev
  filter_upwards [R_pos, vn_le.mp hm.lt_rH.le, hj] with i hr hm' hj'
  refine (residue_finite hr hm' (j i) (z i)).trans ?_
  rw [mul_div_assoc, add_div, one_div]
  gcongr

end E773.GM
