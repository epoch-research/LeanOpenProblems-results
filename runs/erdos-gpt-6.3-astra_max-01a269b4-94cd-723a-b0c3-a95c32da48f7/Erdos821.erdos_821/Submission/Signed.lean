import Submission.Forecast

/-! Cancellation of the common prediction in the signed flow. -/
namespace E821.Band
open Finset
open scoped BigOperators

private lemma sub_expect_bound {α : Type} {S : Finset α} {f : α → ℂ} {x : ℂ} {C : ℝ}
    (hs : S.Nonempty) (hf : ∀ i ∈ S, ‖x - f i‖ ≤ C) : ‖x - 𝔼 i ∈ S, f i‖ ≤ C := by
  rw [← expect_const hs x, ← expect_sub_distrib]
  exact (RCLike.norm_expect_le (K := ℝ)).trans (expect_le hs hf)

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι] {P : ℝ} {l m B h Z : ℕ}

omit [Fintype ι] in
private lemma signed_prediction (U : Finset ι) (hu : U.Nonempty) (x v : ℂ) :
    x - v = ∑ I ∈ U.powerset, (-1 : ℂ)^I.card * (if I = ∅ then x else v) := by
  have hz := (prod_one_add (f := fun _ => (-1 : ℂ)) U).symm
  simp only [prod_const, add_neg_cancel, zero_pow (card_pos.mpr hu).ne'] at hz
  trans ∑ I ∈ U.powerset, (-1 : ℂ)^I.card * ((if I = ∅ then x else v) - v)
  · rw [sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro I _ hi; simp [hi]
  · simp only [mul_sub, sum_sub_distrib, ← sum_mul, hz, zero_mul, sub_zero]

theorem signed_flow (ok : b.RiskOK ι P l B h Z) (hm : 0 < m)
    (hc : l+m ≤ Fintype.card ι) (hs : (2:ℝ)^m ≤ P)
    (J : Finset ℕ) (hj : J ⊆ Ico Z (2*Z)) (F G : ℕ → ℂ)
    (hf : ∀ n, ‖F n‖ ≤ P^4) (hg : ∀ n, ‖G n‖ ≤ P^4) (v : ℂ)
    (he : ∀ I : Finset ι, I.Nonempty → I.card ≤ m →
      ‖(∑ u ∈ J, b.field l F u * b.reading B h l G I u) - v‖ ≤ (Z:ℝ)/P^40) :
    ‖(∑ u ∈ J, b.field l F u * b.field l G (u+h)) - v -
      ∑ u ∈ J, b.flow l m B h F G (b.pigment (ι:=ι) l h) u‖ ≤ (Z:ℝ)/P^38 := by
  have hp : 0 < P := by linarith [ok.big]
  have hz : 0 < Z := ok.hZ
  simp only [flow, block, ← expect_sum_comm]
  refine sub_expect_bound (slots_ne ι (l:=l) (by omega)) fun T hT => ?_
  have ht := mem_slots.mp hT
  refine sub_expect_bound (avoid_ne T (m:=m) (by rwa [ht])) fun U hU => ?_
  obtain ⟨hd, hu⟩ := mem_avoid.mp hU
  rw [sum_comm, signed_prediction U (card_pos.mp (by rwa [hu])) _ v]
  simp only [← mul_sum, ← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ _I ∈ U.powerset, ((Z:ℝ)/P^40 + Z/P^40) := by
      refine norm_sum_le_of_le _ fun I hI => ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_sub_rev]
      have hi := mem_powerset.mp hI
      have dis := hd.mono_right hi
      have H := b.strand_est ok T I dis J hj F G hf hg
      simp only [b.pure_reading B h F G T I dis, ht] at H
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (H.trans ?_) ?_)
      · grow [show 1 ≤ P by linarith [ok.big]]
      · by_cases h0 : I = ∅
        · subst I; simp only [if_true, reading_empty, sub_self, norm_zero]; positivity
        · rw [if_neg h0]
          exact he I (nonempty_iff_ne_empty.mpr h0) ((card_le_card hi).trans hu.le)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, hu, Nat.cast_pow, Nat.cast_ofNat, ← two_mul]
      grow [hs, show 2 ≤ P by linarith [ok.big]]

end E821.Band
