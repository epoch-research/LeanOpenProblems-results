import Submission.Graph

/-! Bounds for the translation kernel and its realization by pinned residue pairings. -/

noncomputable section
namespace E821.Band
open Finset
open scoped BigOperators Classical

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The smoothing shift supplies at most the product on `I`, disjoint from the
untouched slots. Neither term of `move` therefore needs more than one full product. -/
theorem move_bound (B h Y : ℕ) (hY : ∀ p ∈ b.P, p ≤ Y)
    (s : b.Labels ι) (T I : Finset ι) (w : ℕ) (hw : w ∈ b.shifts B I s) :
    b.move h T I s w < (h + 1) * (Y + 1) ^ (Fintype.card ι + 1) + 1 := by
  have hp (S : Finset ι) : b.prod S s ≤ (Y + 1) ^ (Fintype.card ι + 1) := by
    refine (prod_le_pow_card S (fun i => (s i).val) (Y + 1) fun i _ =>
      Nat.le_succ_of_le (hY _ (s i).property)).trans ?_
    exact Nat.pow_le_pow_right (Nat.succ_pos Y) (Nat.le_succ_of_le (card_le_univ S))
  have hw' : w ≤ b.prod I s := by
    unfold shifts at hw
    split at hw
    · rw [mem_singleton.mp hw]; exact Nat.zero_le _
    · exact (mem_Icc.mp hw).2.trans
        ((Nat.div_le_self _ _).trans (Nat.log2_self_le (b.prod_pos I s).ne'))
  have hd : Disjoint I (T ∪ I)ᶜ := disjoint_compl_right.mono_left subset_union_right
  rw [move, add_mul, one_mul]
  refine Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left _ (hp _)) ?_)
  refine (Nat.mul_le_mul_right _ hw').trans ?_
  rw [← b.prod_mul hd]
  exact hp _

omit [Fintype ι] in
lemma coeff_sum_bound (B : ℕ) (I : Finset ι) (s : b.Labels ι) :
    ∑ w ∈ b.shifts B I s, ‖b.coeff B I s w‖ ≤ (B : ℝ)^40 + 1 := by
  by_cases hi : I = ∅
  · simp only [shifts, coeff, if_pos hi, sum_singleton, norm_one]
    exact le_add_of_nonneg_left (by positivity)
  simp only [shifts, coeff, if_neg hi]
  set R := rad B (b.prod I s)
  calc
    _ ≤ ∑ _w ∈ Icc 1 R, (B : ℝ)^40 / R := by
      refine sum_le_sum fun w _ => ?_
      have hf := filt_bound (B^20) R w
      rw [Nat.cast_pow, ← pow_mul] at hf
      exact hf
    _ ≤ (B : ℝ)^40 := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      by_cases hr : R = 0
      · rw [hr, Nat.cast_zero, zero_mul]; positivity
      · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr)]
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

private lemma norm_expect_bound {α : Type} {S : Finset α} {F : α → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x ∈ S, ‖F x‖ ≤ C) : ‖𝔼 x ∈ S, F x‖ ≤ C := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rwa [expect_empty, norm_zero]
  exact (RCLike.norm_expect_le (K := ℝ)).trans (expect_le hs hf)

/-- Uniform bound on the coefficient of a prescribed shift. -/
theorem arc_bound (l m B h : ℕ) (t : ℝ) (s z : b.Labels ι) (d : ℕ) :
    ‖b.arc l m B h t s z d‖ ≤ (2 : ℝ)^m * ((B : ℝ)^40 + 1) := by
  simp only [arc, block]
  refine norm_expect_bound (by positivity) fun T _ => ?_
  refine norm_expect_bound (by positivity) fun U hU => ?_
  calc
    _ ≤ ∑ _I ∈ U.powerset, ((B : ℝ)^40 + 1) := by
      refine norm_sum_le_of_le _ fun I _ => ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      split
      · rw [norm_mul]
        have hL : ‖(b.L : ℂ)⁻¹ ^ (T ∪ I).card‖ ≤ 1 := by
          rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos b.Lpos]
          exact pow_le_one₀ (inv_nonneg.mpr b.Lpos.le) (inv_le_one_of_one_le₀ b.mass)
        refine (mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_
        refine le_trans (norm_sum_le_of_le _ ?_) (b.coeff_sum_bound B I s)
        intro w _
        split
        · rw [norm_mul, wave, norm_e, mul_one]
        · rw [norm_zero]; exact norm_nonneg _
      · rw [norm_zero]; positivity
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, (mem_avoid.mp hU).2, Nat.cast_pow, Nat.cast_ofNat]

/-- Both summands of the move vanish on the untouched primes. -/
private lemma move_hit (h : ℕ) (T I : Finset ι) (s : b.Labels ι) (w : ℕ) :
    b.hit (b.primes s (T ∪ I)ᶜ) (b.move h T I s w) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  have hiT : i ∈ Tᶜ := compl_subset_compl.mpr subset_union_left hi
  rw [Pi.natCast_apply, ZMod.natCast_eq_zero_iff, move]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_prod_of_mem _ hiT) h)
    (dvd_mul_of_dvd_right (dvd_prod_of_mem _ hi) w)

/-- The resampling density cancels the weight of the common slots. The union of
active primes contributes the full first product and only the new part of the second. -/
private lemma join_weight {l : ℕ} {A : Finset ι} {s z : b.Labels ι}
    (hc : b.cool l A s z) (hs : b.same A s z) :
    (b.L : ℂ) ^ Fintype.card ι * ((b.labels ι).w s : ℂ) * ((b.labels ι).w z : ℂ) *
        (b.join l A s z : ℂ) * (b.cardP (b.active s ∪ b.active z) : ℂ) =
      (b.L : ℂ)⁻¹ ^ A.card := by
  have hL : (b.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b.Lpos.ne'
  have hp (S : Finset ι) (u : b.Labels ι) : (b.prod S u : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (b.prod_pos S u).ne'
  have hz : b.prod Aᶜ s = b.prod Aᶜ z := b.prod_congr fun i hi => hs i (mem_compl.mp hi)
  rw [Pins.cardP_active_union b hs hc.2.2, b.prod_active _ hc.1.1, b.prod_primes _ hc.2.1.1,
    join, if_pos hc, link, if_pos hs, hz, iid_W, iid_W, ← b.prod_union_comp A z,
    ← card_add_card_compl A]
  push_cast
  rw [pow_add, inv_pow]
  field_simp [hp]

/-- Summing the CRT kernel over its shifts gives the pinned edge operator. -/
theorem crtTest_pair (l m B h D : ℕ) (θ t : ℝ) (f g : b.Labels ι → b.Res → ℂ)
    (hD : ∀ (s : b.Labels ι) (T I : Finset ι) (w : ℕ),
      w ∈ b.shifts B I s → b.move h T I s w < D) :
    b.crtTest l m B h D θ t f g = (b.L : ℂ) ^ Fintype.card ι *
      b.applyEdges l m B h θ t (b.join l) (b.paired l f g) := by
  rw [crtTest, applyEdges, Law.c, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Law.c, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc]
  -- Move the sum over shifts inside the two slot averages and the subset expansion.
  simp only [arc, block, expect_mul, mul_expect, ← expect_sum_comm, sum_mul]
  refine expect_congr rfl fun T _ => expect_congr rfl fun U _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  by_cases hc : b.cool l (T ∪ I) s z ∧ b.same (T ∪ I) s z
  · -- For each smoothing variable there is exactly one contributing shift.
    simp only [if_pos hc, mul_sum, sum_mul, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w hw => ?_
    rw [sum_ite_eq, if_pos (mem_range.mpr (hD s T I w hw)), amp, paired,
      ← Pins.rawpair_mul_cardP b (f s) (g z) hc.2 hc.1 (b.move_hit h T I s w),
      ← b.join_weight hc.1 hc.2]
    ac_rfl
  · have hj : b.join l (T ∪ I) s z = 0 := by
      unfold join link
      split_ifs <;> tauto
    simp [hc, hj]

end E821.Band
