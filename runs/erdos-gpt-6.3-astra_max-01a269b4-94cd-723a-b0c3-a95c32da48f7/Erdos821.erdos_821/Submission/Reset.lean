import Submission.CRT

/-! Resetting active residues and damping the remaining coordinates. -/

noncomputable section
namespace E821.Band
open Finset

variable (b : Band) {ι : Type} [Fintype ι]

private lemma part_zero_of_put {S E : Finset b.Pr} (g : b.Res → ℂ)
    (hg : ∀ x y, g (Law.put S x y) = g x) (hd : ¬ Disjoint E S) :
    b.q.part E g = 0 := by
  have hP : b.q.P S g = g := by
    funext x
    simp only [Law.P, hg, Law.c_const]
  calc
    _ = b.q.part E (b.q.P S g) := by rw [hP]
    _ = b.q.altP E (Eᶜ ∪ S) g := by
      simp only [q, Law.part, Law.altP, Law.P_P, union_right_comm _ _ S]
    _ = 0 := b.q.altP_eq_zero (fun h => hd (disjoint_union_right.mp h).2) g

/-- No component of the profile can excite an active prime. -/
lemma profile_disj (l : ℕ) (f : b.Labels ι → b.Res → ℂ) (s : b.Labels ι)
    {E : Finset b.Pr} (hd : ¬ Disjoint E (b.active s)) : b.profile l f s E = 0 := by
  unfold profile
  refine b.part_zero_of_put _ ?_ hd
  intro x y
  unfold cut
  split
  · have hz : Law.zeros (0 : b.Res) (b.active s)ᶜ (Law.put (b.active s) x y) =
        Law.zeros (0 : b.Res) (b.active s)ᶜ x := by
      apply congrArg Finset.card
      refine filter_congr fun p hp => ?_
      simp only [Law.put, if_neg (mem_compl.mp hp)]
    simp only [dampS, Law.dampOn, hz, Law.put_twice]
  · rfl

/-- The density imposing the zero values on `S` has mean one. -/
private lemma reset_pin_mean (S : Finset b.Pr) : b.q.r (b.pin S) = 1 := by
  let W (p : b.Pr) (a : ZMod p.val) : ℝ :=
    if p ∈ S then (if a = 0 then (p.val : ℝ) else 0) else 1
  have hw (x : b.Res) : b.pin S x = ∏ p, W p (x p) := by
    simp only [W, prod_ite_mem, univ_inter, prod_ite_zero, pin, hit, cardP, Nat.cast_prod]
    congr 1
  simp only [Law.r, q, Law.pi, hw, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun p a => (b.unif p).w a * W p a)]
  refine prod_eq_one fun p _ => ?_
  by_cases hp : p ∈ S
  · simp [W, hp, mul_ite, unif, (b.pr p).ne_zero]
  · simp [W, hp, Law.one]

/-- Restriction to zero in `S` costs at most the reciprocal of its probability. -/
private lemma ms_reset_le (S : Finset b.Pr) (g : b.Res → ℂ) :
    b.q.ms (fun x => g (Law.put S x 0)) ≤ (b.cardP S : ℝ) * b.q.ms g := by
  unfold Law.ms
  rw [← Law.r_put b.unif S (fun x => ‖g x‖ ^ 2), ← Law.r_mul]
  refine b.q.mono fun x => ?_
  calc
    _ = b.q.r (fun y => b.pin S y * ‖g (Law.put S x 0)‖ ^ 2) := by
      rw [Law.r_mul', b.reset_pin_mean, one_mul]
    _ ≤ _ := by
      rw [← Law.r_mul]
      refine b.q.mono fun y => ?_
      by_cases hy : b.hit S y
      · have he : Law.put S x y = Law.put S x 0 := by
          funext p
          by_cases hp : p ∈ S
          · simp [Law.put, hp, hy p hp]
          · simp [Law.put, hp]
        rw [pin, if_pos hy, he]
      · rw [pin, if_neg hy, zero_mul]
        positivity

/-- Group components by their support after deleting `S`, before restricting to zero. -/
private lemma part_reset (S E : Finset b.Pr) (g : b.Res → ℂ) :
    b.q.part E (fun x => g (Law.put S x 0)) =
      fun x => (∑ F : Finset b.Pr with F \ S = E, b.q.part F g) (Law.put S x 0) := by
  by_cases hd : Disjoint E S
  · have hf : (univ.filter fun F : Finset b.Pr => F \ S = E) =
        (univ.filter fun F : Finset b.Pr => Disjoint F (Eᶜ \ S) ∧ E ⊆ F) := by
      refine filter_congr fun F _ => ?_
      grind [Finset.mem_compl, Finset.disjoint_left]
    rw [hf, ← Law.altP_eq_sum_part]
    funext x
    rw [Law.part_apply, Law.altP_apply]
    refine sum_congr rfl fun J hJ => ?_
    have hJS : Disjoint J S := hd.mono_left (mem_powerset.mp hJ)
    have hput (y : b.Res) : Law.put S (Law.put (Eᶜ ∪ J) x y) 0 =
        Law.put (Eᶜ \ S ∪ J) (Law.put S x 0) y := by
      funext p
      by_cases hp : p ∈ S
      · simp [Law.put, hp, disjoint_right.mp hJS hp]
      · simp [Law.put, hp]
    simp only [Law.P, hput]
  · have hf : (univ.filter fun F : Finset b.Pr => F \ S = E) = ∅ := by
      refine filter_eq_empty_iff.mpr fun F _ hF => hd ?_
      rw [← hF]
      exact disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2
    rw [b.part_zero_of_put _ (fun x y => by rw [Law.put_twice]) hd, hf, sum_empty]
    rfl

private lemma levels_reset_le (S : Finset b.Pr) (g : b.Res → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hN : 1 ≤ 2 * t ^ S.card) :
    b.levels t (fun x => g (Law.put S x 0)) ≤ 2 * (b.cardP S : ℝ) * b.levels t g := by
  have hpow (F : Finset b.Pr) : t ^ (F \ S).card ≤ 2 * t ^ F.card := by
    have hlo : 1 ≤ 2 * t ^ (F ∩ S).card := by
      rcases le_total t 1 with h|h
      · exact hN.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ht h (card_le_card inter_subset_right)) (by norm_num))
      · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)
    rw [← card_sdiff_add_card_inter F S, pow_add, mul_left_comm (2 : ℝ)]
    exact le_mul_of_one_le_right (pow_nonneg ht _) hlo
  unfold levels
  conv_rhs => rw [mul_sum, ← sum_fiberwise univ (fun F : Finset b.Pr => F \ S)]
  refine sum_le_sum fun E _ => ?_
  rw [b.part_reset]
  refine (mul_le_mul_of_nonneg_left (b.ms_reset_le S _) (pow_nonneg ht _)).trans ?_
  rw [Law.ms_sum_part, mul_sum, mul_sum]
  refine sum_le_sum fun F hF => ?_
  rw [← (mem_filter.mp hF).2]
  refine (mul_le_mul_of_nonneg_right (hpow F)
    (mul_nonneg (Nat.cast_nonneg _) (b.q.ms_nonneg _))).trans_eq ?_
  ring

/-- For a nonzero profile component all its coordinates lie in the damped set. -/
private lemma profile_term (l : ℕ) (f : b.Labels ι → b.Res → ℂ) (s : b.Labels ι)
    (t : ℝ) (E : Finset b.Pr) :
    b.q.r (fun x => b.dent t E x * ‖b.profile l f s E x‖ ^ 2) =
      Law.term b.unif (0 : b.Res) t (b.active s)ᶜ (b.cut l s (f s)) E := by
  rw [Law.term, ← profile]
  by_cases hd : Disjoint E (b.active s)
  · rw [inter_eq_right.mpr (subset_compl_iff_disjoint_right.mpr hd)]
    simp only [dent, mul_assoc, Law.r_mul]
  · simp [b.profile_disj l f s hd]

/-- Weighted squared norm of a profile after resetting and damping. -/
theorem profile_weighted_le [DecidableEq ι] (l : ℕ) (f : b.Labels ι → b.Res → ℂ)
    (s : b.Labels ι) {t : ℝ} (ht : 1 / 2 ≤ t) (hu : t ≤ 2) (hN : 1 ≤ 2 * t ^ Fintype.card ι) :
    ∑ E : Finset b.Pr, b.q.r (fun x => b.dent t E x * ‖b.profile l f s E x‖ ^ 2) ≤
      2 * Real.exp (10 * b.L) * b.prod univ s * b.levels t (f s) := by
  have ht₀ : 0 ≤ t := by linarith
  by_cases hg : b.generic l s
  · simp only [b.profile_term, cut, if_pos hg, dampS]
    refine (Law.dampOn_weighted_le b.unif (0 : b.Res) (b.active s)ᶜ
      (fun x => f s (Law.put (b.active s) x 0)) ht hu).trans ?_
    have hdeg : 1 ≤ 2 * t ^ (b.active s).card := by
      rwa [active, card_image_of_injective _ hg.1, card_univ]
    have hreset := b.levels_reset_le (b.active s) (f s) ht₀ hdeg
    rw [b.prod_active s hg.1] at hreset
    have hmass : ∑ p ∈ (b.active s)ᶜ, (b.unif p).w 0 ≤ b.L := by
      rw [← b.sum_mass]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => (b.unif p).pos _
    calc
      _ ≤ Real.exp (10 * b.L) * (2 * (b.prod univ s : ℝ) * b.levels t (f s)) :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmass (by norm_num)))
          hreset (b.levels_nn ht₀ _) (Real.exp_pos _).le
      _ = _ := by ring
  · simp [profile, b.cut_bad _ hg, Law.part_apply, Law.P]
    exact mul_nonneg (by positivity) (b.levels_nn ht₀ _)

end E821.Band
