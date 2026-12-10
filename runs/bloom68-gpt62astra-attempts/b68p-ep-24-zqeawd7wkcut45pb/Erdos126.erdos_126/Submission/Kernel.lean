import Submission.Base

/-!
# A prime-power kernel on reduced sums and differences

Label a positive integer by its valuation at `p` and its prime-free part modulo `p^j`.
Divisibility of the reduced difference means equality of labels, whereas divisibility
of the reduced sum means equality after negating the residue.
-/

namespace Erdos126

noncomputable section

private def residue (p j n : ℕ) : ZMod (p ^ j) := (ordCompl[p] n : ℕ)

private def label (p j n : ℕ) : ℕ × ZMod (p ^ j) := (n.factorization p, residue p j n)

private def opposite {q : ℕ} (t : ℕ × ZMod q) : ℕ × ZMod q := (t.1, -t.2)

private lemma opposite_involutive {q : ℕ} : Function.Involutive (opposite (q := q)) :=
  fun ⟨v, u⟩ => by simp [opposite]

private lemma residue_mul (p j a b : ℕ) :
    residue p j (a * b) = residue p j a * residue p j b := by
  simp only [residue, Nat.ordCompl_mul, Nat.cast_mul]

private lemma residue_isUnit {p j n : ℕ} (hp : p.Prime) (hj : 0 < j) (hn : n ≠ 0) :
    IsUnit (residue p j n) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp hj).2 (Nat.not_dvd_ordCompl hp hn)

/-- Compare the signed congruence of a coprime pair with the labels after a common scaling.
Multiplication by the prime-free part of `g` can be canceled in the residue ring. -/
private lemma signed_congruence {p j g b c : ℕ} (hp : p.Prime) (hj : 0 < j) (hg : g ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b.Coprime c) (s : ZMod (p ^ j)) (hs : IsUnit s) :
    (b : ZMod (p ^ j)) = s * c ↔
      (b * g).factorization p = (c * g).factorization p ∧
      residue p j (b * g) = s * residue p j (c * g) := by
  rw [Nat.factorization_mul hb hg, Nat.factorization_mul hc hg, Finsupp.add_apply,
    Finsupp.add_apply, add_left_inj, residue_mul, residue_mul, ← mul_assoc,
    (residue_isUnit hp hj hg).mul_left_inj]
  by_cases hd : p ∣ b ↔ p ∣ c
  · have hnb : ¬p ∣ b := fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h (hd.mp h) hbc
    have hnc : ¬p ∣ c := fun h => hnb (hd.mpr h)
    simp [residue, Nat.factorization_eq_zero_of_not_dvd hnb,
      Nat.factorization_eq_zero_of_not_dvd hnc]
  · apply iff_of_false
    · intro he
      have hu : IsUnit (b : ZMod (p ^ j)) ↔ IsUnit (c : ZMod (p ^ j)) := by
        rw [he, hs.mul_left_iff]
      exact hd (by simpa [ZMod.isUnit_natCast_iff_not_dvd_pow hp hj] using hu.not)
    · rintro ⟨hv, -⟩
      exact hd (by rw [hp.dvd_iff_one_le_factorization hb, hp.dvd_iff_one_le_factorization hc, hv])

private lemma dvd_dist_iff_cast_eq (q b c : ℕ) :
    q ∣ Nat.dist b c ↔ (b : ZMod q) = (c : ZMod q) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total b c with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private lemma label_criteria {p j x y : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hx : 0 < x) (hy : 0 < y) :
    (p ^ j ∣ normDiff x y ↔ label p j x = label p j y) ∧
    (p ^ j ∣ normSum x y ↔ label p j x = opposite (label p j y)) := by
  obtain ⟨g, b, c, hg, hbc, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have hb : b ≠ 0 := left_ne_zero_of_mul hx.ne'
  have hc : c ≠ 0 := left_ne_zero_of_mul hy.ne'
  have he : (b * g).gcd (c * g) = g := by rw [Nat.gcd_mul_right, hbc.gcd_eq_one, one_mul]
  constructor
  · rw [normDiff, he, Nat.dist_mul_right, Nat.mul_div_cancel _ hg, dvd_dist_iff_cast_eq]
    simpa [label, Prod.ext_iff] using signed_congruence hp hj hg.ne' hb hc hbc 1 isUnit_one
  · rw [normSum, he, ← add_mul, Nat.mul_div_cancel _ hg, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_add, add_eq_zero_iff_eq_neg]
    simpa [label, opposite, Prod.ext_iff] using
      signed_congruence hp hj hg.ne' hb hc hbc (-1) (by simp)

private lemma label_ne_opposite {p j n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hj : (2 : ℕ).factorization p < j) : label p j n ≠ opposite (label p j n) := by
  intro h
  have he : residue p j n = -residue p j n := congrArg Prod.snd h
  have hzero : (2 : ZMod (p ^ j)) * residue p j n = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact he
  have htwo := (residue_isUnit hp (Nat.zero_le _ |>.trans_lt hj) hn.ne').mul_left_eq_zero.mp hzero
  have hdvd := (ZMod.natCast_eq_zero_iff 2 (p ^ j)).mp (by simpa using htwo)
  exact hj.not_ge ((hp.pow_dvd_iff_le_factorization (by decide : (2 : ℕ) ≠ 0)).mp hdvd)

/-- On each orbit of the involution the excess of equal-label pairs over
opposite-label pairs is nonnegative: the two fibers contribute a squared difference. -/
private lemma sum_label_kernel_nonneg {L : Type*} [DecidableEq L] (B : Finset ℕ)
    (ℓ : ℕ → L) (σ : L → L) (hi : Function.Involutive σ) :
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, ((if ℓ x = ℓ y then (1 : ℝ) else 0) -
      (if ℓ x = σ (ℓ y) then 1 else 0)) := by
  let C := B.image ℓ ∪ (B.image ℓ).image σ
  have hmaps : ∀ x ∈ B, ℓ x ∈ C := fun _ hx =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem ℓ hx)
  have hclosed {t : L} (ht : t ∈ C) : σ t ∈ C := by
    rcases Finset.mem_union.mp ht with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ h)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      rw [hi u]
      exact Finset.mem_union_left _ hu
  let N : L → ℝ := fun t => (B.filter (fun x => ℓ x = t)).card
  let f : L → ℝ := fun t => N t * (N t - N (σ t))
  have hperm : (∑ t ∈ C, f (σ t)) = ∑ t ∈ C, f t :=
    Finset.sum_bij' (fun t _ => σ t) (fun t _ => σ t) (fun _ ht => hclosed ht)
      (fun _ ht => hclosed ht) (fun t _ => hi t) (fun t _ => hi t) (fun _ _ => rfl)
  have hpos : 0 ≤ ∑ t ∈ C, (f t + f (σ t)) := by
    apply Finset.sum_nonneg
    intro t _
    dsimp only [f]
    rw [hi t]
    nlinarith [sq_nonneg (N t - N (σ t))]
  rw [Finset.sum_add_distrib, hperm] at hpos
  rw [Finset.sum_comm]
  calc
    0 ≤ ∑ t ∈ C, f t := by linarith
    _ = ∑ y ∈ B, (N (ℓ y) - N (σ (ℓ y))) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, N, f] using
        Finset.sum_fiberwise_of_maps_to' hmaps (fun t => N t - N (σ t))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      simp [N, Finset.sum_sub_distrib]

theorem kernel_nonneg (B : Finset ℕ) {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hB : ∀ x ∈ B, 0 < x) : 0 ≤ ∑ x ∈ B, ∑ y ∈ B, kernel p j x y := by
  classical
  calc
    0 ≤ ∑ x ∈ B, ∑ y ∈ B, ((if label p j x = label p j y then (1 : ℝ) else 0) -
        (if label p j x = opposite (label p j y) then 1 else 0)) :=
      sum_label_kernel_nonneg B (label p j) opposite opposite_involutive
    _ = _ := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hd, hs⟩ := label_criteria hp hj (hB x hx) (hB y hy)
      simp only [kernel, hd, hs]

theorem kernel_block {p k a x y j : ℕ} (hp : p.Prime) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hj : (2 : ℕ).factorization p < j) (hjk : j ≤ k)
    (hxk : p^k ∣ normSum a x) (hyk : p^k ∣ normSum a y) : kernel p j x y = 1 := by
  have hj' : 0 < j := lt_of_le_of_lt (Nat.zero_le _) hj
  have hpow := Nat.pow_dvd_pow p hjk
  have hax := (label_criteria hp hj' ha hx).2.mp (hpow.trans hxk)
  have hay := (label_criteria hp hj' ha hy).2.mp (hpow.trans hyk)
  have he : label p j x = label p j y := opposite_involutive.injective (hax.symm.trans hay)
  obtain ⟨hd, hs⟩ := label_criteria hp hj' hx hy
  have hn : ¬p^j ∣ normSum x y := fun h => label_ne_opposite hp hy hj (he.symm.trans (hs.mp h))
  simp [kernel, hd.mpr he, hn]

end

end Erdos126
