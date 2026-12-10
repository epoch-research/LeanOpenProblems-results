import Submission.SmoothMove184

/-! Accounting and termination of smoothing. Each insertion is charged to one
present key. Ordinary keys alone pay for hubs, including insertions that do not
increase the size of `Z`. -/
namespace EG184.Smoothing

set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} (J : Scene V t)

/-- `n k` is the number of charges to `k` so far. Its exponential invariant
starts with the same absolute bound at the creation of *each* key. -/
structure Account (Z H : Finset V) (n : Key V → ℕ) : Prop where
  zsub : Z ⊆ J.U
  hsub : H ⊆ Z ∩ J.core
  unused : ∀ i, i ∉ J.keys H → n i = 0
  cap : ∀ i, n i ≤ t^202
  decay : ∀ i ∈ J.keys H, J.W Z H i * Real.exp ((n i : ℝ) / rate t) ≤ (volume t)^3
  hcost : H.card ≤ ∑ i ∈ J.keys ∅, n i
  zcost : Z.card ≤ ∑ i ∈ J.keys H, n i

private theorem initial : Account J ∅ ∅ (fun _ => 0) := by
  refine ⟨Finset.empty_subset _, Finset.empty_subset _, fun _ _ => rfl, fun _ => Nat.zero_le _,
    fun i _ => ?_, by simp, by simp⟩
  simpa using W_upper J ∅ ∅ i

private noncomputable def bump {α : Type*} (n : α → ℕ) (k i : α) := n i + if i = k then 1 else 0

private theorem sum_bump {α : Type*} (s : Finset α) (n : α → ℕ) (k : α) :
    (∑ i ∈ s, bump n k i) = (∑ i ∈ s, n i) + if k ∈ s then 1 else 0 := by
  simp only [bump, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem book (ht : 10000 ≤ t) {Z H Z' H' : Finset V} {k : Key V} {n : Key V → ℕ}
    (A : Account J Z H n) (M : Move J Z H k Z' H') : Account J Z' H' (bump n k) := by
  have hmono := keys_mono J M.moreH
  have hk' := hmono M.present
  refine ⟨M.zsub, M.hsub, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi₀ : i ∉ J.keys H := fun h => hi (hmono h)
    have hne : i ≠ k := by rintro rfl; exact hi hk'
    simp [bump, hne, A.unused i hi₀]
  · intro i
    by_cases h : i = k
    · subst i
      have hn := trigger_lt ht (W_lower J M.pos) (A.decay k M.present)
      simpa [bump] using Nat.succ_le_of_lt hn
    · simpa [bump, h] using A.cap i
  · intro i hi
    by_cases h : i = k
    · subst i
      simpa [bump] using exp_increment M.cut (A.decay k M.present)
    · simp only [bump, if_neg h, Nat.add_zero]
      by_cases old : i ∈ J.keys H
      · exact (mul_le_mul_of_nonneg_right (M.old i old) (Real.exp_nonneg _)).trans (A.decay i old)
      · simp only [A.unused i old, Nat.cast_zero, zero_div, Real.exp_zero, mul_one]
        exact W_upper J Z' H' i
  · rw [sum_bump]
    have hH := M.chargeH
    by_cases hk₀ : k ∈ J.keys ∅
    · rw [if_pos hk₀] at hH ⊢
      exact hH.trans (Nat.add_le_add_right A.hcost 1)
    · simp only [if_neg hk₀, Nat.add_zero] at hH ⊢
      exact hH.trans A.hcost
  · rw [sum_bump, if_pos hk']
    exact M.chargeZ.trans (Nat.add_le_add_right (A.zcost.trans (Finset.sum_le_sum_of_subset hmono)) _)

/-- Continue charging until all tests pass. Every move increases `|Z| + |H|`,
even a right charge for which the port was already in `Z`. -/
private theorem finish (ht : 10000 ≤ t) (Z H : Finset V) (n : Key V → ℕ) (A : Account J Z H n) :
    ∃ Zf Hf nf, Account J Zf Hf nf ∧ Calm J Zf Hf := by
  by_cases hc : Calm J Z H
  · exact ⟨Z, H, n, A, hc⟩
  · obtain ⟨k, Z', H', M⟩ := move_of_not_calm J (by omega) A.zsub A.hsub hc
    exact finish ht Z' H' _ (book J ht A M)
termination_by 2*J.U.card - (Z.card + H.card)
decreasing_by
  have hz := Finset.card_le_card M.zsub
  have hh := Finset.card_le_card (M.hsub.trans (Finset.inter_subset_left.trans M.zsub))
  have hg := M.grows
  omega

theorem calm_account (ht : 10000 ≤ t) : ∃ Z H n, Account J Z H n ∧ Calm J Z H :=
  finish J ht ∅ ∅ _ (initial J)

private theorem keys_card (H : Finset V) :
    (J.keys H).card ≤ J.cl.card * (J.cl.card + H.card) := by
  unfold Scene.keys
  rw [Finset.card_product]
  exact Nat.mul_le_mul_left _ ((Finset.card_union_le ..).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

private theorem initial_card : (J.keys ∅).card ≤ t^6 := calc
  _ ≤ J.cl.card * J.cl.card := by simpa using keys_card J ∅
  _ ≤ t^3 * t^3 := Nat.mul_le_mul J.few J.few
  _ = _ := (pow_add t 3 3).symm

variable {J} {Z H : Finset V} {n : Key V → ℕ}

private theorem charges (A : Account J Z H n) (s : Finset (Key V)) :
    (∑ i ∈ s, n i) ≤ s.card * t^202 :=
  Finset.sum_le_card_nsmul _ _ _ (fun i _ => A.cap i)

theorem Account.hubs_le (A : Account J Z H n) : H.card ≤ t^208 := calc
  H.card ≤ _ := A.hcost
  _ ≤ _ := charges A _
  _ ≤ t^6 * t^202 := Nat.mul_le_mul_right _ (initial_card J)
  _ = _ := (pow_add t 6 202).symm

theorem Account.key_count (A : Account J Z H n) (ht : 2 ≤ t) : (J.keys H).card ≤ t^220 := by
  have htpos : 0 < t := by omega
  have hsum : J.cl.card + H.card ≤ t^208 * t := calc
    _ ≤ t^208 + t^208 := Nat.add_le_add (J.few.trans (Nat.pow_le_pow_right htpos (by decide))) A.hubs_le
    _ = t^208 * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ ht
  calc
    _ ≤ _ := keys_card J H
    _ ≤ t^3 * (t^208 * t) := Nat.mul_le_mul J.few hsum
    _ = t^212 := by ring
    _ ≤ t^220 := Nat.pow_le_pow_right htpos (by decide)

theorem Account.small (A : Account J Z H n) (ht : 2 ≤ t) : Z.card ≤ t^440 := calc
  Z.card ≤ _ := A.zcost
  _ ≤ _ := charges A _
  _ ≤ t^220 * t^202 := Nat.mul_le_mul_right _ (A.key_count ht)
  _ = t^422 := (pow_add t 220 202).symm
  _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end EG184.Smoothing
