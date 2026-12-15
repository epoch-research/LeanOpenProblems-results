import Submission.Experiment
/-! Changing the anchor for one or several dyadic levels. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {b l u v : ℕ} {I : Finset SP} {z : Path} {g : Pred}

theorem R_nn (I : Finset SP) (hg : Good l g) (z : Path) (f : Tests b) (M : Mask) (u : ℕ) :
    0 ≤ R I l u z f g M := by
  refine expect_nonneg fun i _ ↦ expect_nonneg fun t ht ↦ expect_nonneg fun s _ ↦ ?_
  split
  · exact le_rfl
  exact sum_nonneg fun x _ ↦ mul_nonneg ((hg i t ht).1 x) ((f i).lo _)

/-- Keep nonnegativity with the squared gap estimate so it can be averaged repeatedly. -/
private def SqGap (p q r : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ (Real.sqrt p - Real.sqrt q)^2 ≤ r

private theorem gap_sum {α : Type*} {S : Finset α} {p q r : α → ℝ}
    (h : ∀ a ∈ S, SqGap (p a) (q a) (r a)) :
    SqGap (∑ a ∈ S, p a) (∑ a ∈ S, q a) (∑ a ∈ S, r a) := by
  have hp := sum_nonneg fun a ha ↦ (h a ha).1
  have hq := sum_nonneg fun a ha ↦ (h a ha).2.1
  refine ⟨hp, hq, le_trans ?_ (sum_le_sum fun a ha ↦ (h a ha).2.2)⟩
  have ep : (∑ a ∈ S, Real.sqrt (p a)^2) = ∑ a ∈ S, p a :=
    sum_congr rfl fun a ha ↦ Real.sq_sqrt (h a ha).1
  have eq : (∑ a ∈ S, Real.sqrt (q a)^2) = ∑ a ∈ S, q a :=
    sum_congr rfl fun a ha ↦ Real.sq_sqrt (h a ha).2.1
  have hc := Real.sum_mul_le_sqrt_mul_sqrt S (fun a ↦ Real.sqrt (p a)) (fun a ↦ Real.sqrt (q a))
  rw [ep, eq] at hc
  simp_rw [sub_sq, mul_assoc]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ep, eq, Real.sq_sqrt hp, Real.sq_sqrt hq]
  linarith only [hc]

private theorem gap_expect {α : Type*} {S : Finset α} {p q r : α → ℝ} (hs : S.Nonempty)
    (h : ∀ a ∈ S, SqGap (p a) (q a) (r a)) :
    SqGap (𝔼 a ∈ S, p a) (𝔼 a ∈ S, q a) (𝔼 a ∈ S, r a) := by
  obtain ⟨hp,hq,hr⟩ := gap_sum h
  have hd : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  simp only [expect_eq_sum_div_card]
  refine ⟨div_nonneg hp hd.le, div_nonneg hq hd.le, ?_⟩
  rw [Real.sqrt_div hp, Real.sqrt_div hq, ← sub_div, div_pow, Real.sq_sqrt hd.le]
  exact (div_le_div_iff_of_pos_right hd).mpr hr

private theorem gap_weight {p q w T : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w) (hT : w ≤ T) :
    SqGap (p*w) (q*w) (T * (Real.sqrt p - Real.sqrt q)^2) := by
  refine ⟨mul_nonneg hp hw, mul_nonneg hq hw, ?_⟩
  rw [Real.sqrt_mul hp, Real.sqrt_mul hq, ← sub_mul, mul_pow, Real.sq_sqrt hw, mul_comm]
  exact mul_le_mul_of_nonneg_right hT (sq_nonneg _)

private theorem block_mix (u : ℕ) (z : Path) (f : Tests b) (M : Mask) (i : SP)
    (p : F i → ℝ) (t : ℕ) :
    (𝔼 s ∈ blk u t, if M i s then 0 else mix p (f i) (pos z i s)) =
      ∑ x, p x * (𝔼 s ∈ blk u t, if M i s then 0 else f i (x + pos z i s)) := by
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun s _ ↦ ?_
  by_cases hm : M i s <;> simp [hm, mix]

theorem R_compare (hI : I.Nonempty) (hu : u ≤ v) (hv : v ≤ l)
    (hg : Good l g) (z : Path) (f : Tests b) (M : Mask) {T : ℝ}
    (hT : ∀ i ∈ I, ∀ t ∈ times l, ∀ x : F i,
      (𝔼 s ∈ blk u t, if M i s then 0 else f i (x + pos z i s)) ≤ T) :
    (Real.sqrt (R I l v z f g M) - Real.sqrt (R I l u z f g M))^2 ≤
      T * (𝔼 i ∈ I, cost l v g i) := by
  -- Couple both scores using the same test time s, changing only the anchor t to t'.
  let V (i : SP) (t s : ℕ) := if M i s then 0 else mix (g i t) (f i) (pos z i s)
  have rv : R I l v z f g M =
      𝔼 i ∈ I, 𝔼 t ∈ times l, 𝔼 t' ∈ blk v t, 𝔼 s ∈ blk u t', V i t s := by
    refine expect_congr rfl fun i _ ↦ expect_congr rfl fun t _ ↦ ?_
    exact (avg_blk_nested hu t (V i t)).symm
  have ru : R I l u z f g M =
      𝔼 i ∈ I, 𝔼 t ∈ times l, 𝔼 t' ∈ blk v t, 𝔼 s ∈ blk u t', V i t' s := by
    refine expect_congr rfl fun i _ ↦ ?_
    exact (avg_blk hv fun t' ↦ 𝔼 s ∈ blk u t', V i t' s).symm
  suffices h : SqGap (R I l v z f g M) (R I l u z f g M) (T * (𝔼 i ∈ I, cost l v g i)) from h.2.2
  rw [rv, ru]
  simp_rw [cost, mul_expect]
  refine gap_expect hI fun i hi ↦ gap_expect (times_ne l) fun t ht ↦
    gap_expect (blk_ne v t) fun t' ht' ↦ ?_
  have ht'l := blk_times hv ht ht'
  dsimp only [V]
  rw [block_mix, block_mix, hell, mul_sum]
  refine gap_sum fun x _ ↦ gap_weight ((hg i t ht).1 x) ((hg i t' ht'l).1 x) ?_ (hT i hi t' ht'l x)
  refine expect_nonneg fun s _ ↦ ?_
  split
  · exact le_rfl
  exact (f i).lo _

private theorem test_le_peak (u : ℕ) (z : Path) (f : Tests b) (i : SP) (t : ℕ) (x : F i) :
    (𝔼 s ∈ blk u t, f i (x + pos z i s)) ≤ peak u z f i t :=
  le_sup' (fun y : F i ↦ 𝔼 s ∈ blk u t, f i (y + pos z i s)) (mem_univ x)

private theorem gap_young (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    b^2 ≤ (1+ε)*a^2 + (1+ε⁻¹)*(a-b)^2 := by
  apply le_of_mul_le_mul_left _ he
  rw [mul_add, ← mul_assoc ε (1+ε⁻¹), mul_add ε 1, mul_inv_cancel₀ he.ne']
  linear_combination sq_nonneg ((1+ε)*a - b)

/-- In applications to the positive high-incidence bound: ignore the high peaks. -/
theorem R_compare_upper (hI : I.Nonempty) (hu : u ≤ v) (hv : v ≤ l)
    (hg : Good l g) (z : Path) (f : Tests b) {T L : ℝ} (ht : 0 ≤ T)
    (htail : ∀ t ∈ times l, (𝔼 i ∈ I, if T < peak u z f i t then peak u z f i t else 0) ≤ L)
    {ε : ℝ} (he : 0 < ε) :
    R I l u z f g clear ≤ (1+ε)*R I l v z f g clear +
      (1+ε⁻¹) * T * (𝔼 i ∈ I, cost l v g i) + L := by
  let M : Mask := fun i s ↦ decide (T < peak u z f i s)
  -- The mask removes whole u-blocks, as the peak is constant on each one.
  have mask_avg (i : SP) (t : ℕ) (w : ℕ → ℝ) :
      (𝔼 s ∈ blk u t, if M i s then 0 else w s) =
        if T < peak u z f i t then 0 else (𝔼 s ∈ blk u t, w s) := by
    have hm (s : ℕ) (hs : s ∈ blk u t) : M i s = true ↔ T < peak u z f i t := by
      simp only [M, decide_eq_true_eq, peak, blk_eq hs]
    split
    · rename_i hp
      exact expect_eq_zero fun s hs ↦ if_pos ((hm s hs).mpr hp)
    · rename_i hp
      exact expect_congr rfl fun s hs ↦ if_neg (mt (hm s hs).mp hp)
  have hc := R_compare hI hu hv hg z f M (T := T) (by
    intro i _ t _ x
    rw [mask_avg]
    split
    · exact ht
    · rename_i hp
      exact (test_le_peak u z f i t x).trans (le_of_not_gt hp))
  have rv : R I l v z f g M ≤ R I l v z f g clear := by
    refine expect_le_expect fun i _ ↦ expect_le_expect fun t ht' ↦ expect_le_expect fun s _ ↦ ?_
    simp only [clear, Bool.false_eq_true, ↓reduceIte]
    split
    · exact sum_nonneg fun x _ ↦ mul_nonneg ((hg i t ht').1 x) ((f i).lo _)
    exact le_rfl
  have ru : R I l u z f g clear ≤ R I l u z f g M + L := by
    unfold R
    rw [expect_comm I (times l), expect_comm I (times l), ← sub_le_iff_le_add', ← expect_sub_distrib]
    refine expect_le (times_ne l) fun t ht' ↦ ?_
    rw [← expect_sub_distrib]
    refine le_trans ?_ (htail t ht')
    refine expect_le_expect fun i _ ↦ ?_
    simp only [clear, Bool.false_eq_true, ↓reduceIte]
    rw [mask_avg]
    split
    · rename_i hp
      rw [sub_zero]
      unfold mix
      rw [expect_sum_comm]
      simp_rw [← mul_expect]
      calc
        _ ≤ ∑ x, g i t x * peak u z f i t := sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (test_le_peak u z f i t x) ((hg i t ht').1 x)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left (ht.trans hp.le) (hg i t ht').2
    · exact (sub_self _).le
  have hy := gap_young (Real.sqrt (R I l v z f g M)) (Real.sqrt (R I l u z f g M)) he
  rw [Real.sq_sqrt (R_nn I hg z f M u), Real.sq_sqrt (R_nn I hg z f M v)] at hy
  refine ru.trans (add_le_add (hy.trans ?_) le_rfl)
  rw [mul_assoc (1+ε⁻¹)]
  exact add_le_add (mul_le_mul_of_nonneg_left rv (by positivity))
    (mul_le_mul_of_nonneg_left hc (by positivity))
end Moat
