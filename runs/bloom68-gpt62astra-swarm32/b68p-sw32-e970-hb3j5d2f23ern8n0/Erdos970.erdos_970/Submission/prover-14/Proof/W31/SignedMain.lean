import Submission.Proof.W31.Paths
import Submission.Proof.W31.OrdinaryStep

/-! # The exact normalized independent main of the unsmoothed Rosser weights -/
namespace Pass31
open Finset

noncomputable def ordinaryMain (s : State) : ℝ :=
  ∑ ps ∈ s.paths, (-1 : ℝ)^ps.length / (ps.prod : ℝ)

/-- The normalized signed path sum has the exact recurrence, even without `s.Good`. -/
theorem ordinaryMain_rec (s : State) : ordinaryMain s = 1 - s.recipTransfer ordinaryMain := by
  classical
  rw [ordinaryMain, sum_paths s]
  simp only [List.length_nil, pow_zero, List.prod_nil, Nat.cast_one, div_one]
  rw [sub_eq_add_neg, State.recipTransfer, ← sum_neg_distrib]
  apply congrArg ((1 : ℝ) + ·)
  apply sum_congr rfl
  intro p _
  rw [ordinaryMain, sum_div, ← sum_neg_distrib]
  apply sum_congr rfl
  intro ps _
  simp [pow_succ, div_div, mul_comm, neg_div]

noncomputable def ordinaryAbsolute (s : State) : ℝ := s.E * ordinaryMain s

theorem ordinaryAbsolute_rec (s : State) : ordinaryAbsolute s = s.E - s.transfer ordinaryAbsolute := by
  change s.E * ordinaryMain s = s.E - s.transfer (fun v ↦ v.E * ordinaryMain v)
  rw [State.transfer_level_mul, ordinaryMain_rec s, mul_sub, mul_one]

/-- The absolute count is the alternating sum of the passed endpoint levels. -/
theorem ordinaryAbsolute_eq_pathSum (s : State) : ordinaryAbsolute s =
    ∑ ps ∈ s.paths, (-1 : ℝ)^ps.length * (endState s ps).E := by
  rw [ordinaryAbsolute, ordinaryMain, mul_sum]
  apply sum_congr rfl
  intro ps _
  rw [endState_E]; ring

/-- Any main satisfying the exact signed-prime recursion agrees with the passed path sum. -/
theorem eq_ordinaryMain_of_good_rec {M : State → ℝ}
    (hM : ∀ s, s.Good → M s = 1 - s.recipTransfer M) : ∀ s, s.Good → M s = ordinaryMain s := by
  suffices hh : ∀ w : ℕ, ∀ s : State, s.w = w → s.Good → M s = ordinaryMain s from
    fun s hs ↦ hh s.w s rfl hs
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro s hsw hs
    rw [hM s hs, ordinaryMain_rec]; congr 1
    exact sum_congr rfl fun p hp ↦ congrArg (· / (p:ℝ)) (ih p (by simpa only [← hsw] using (mem_kids.mp hp).1) _ rfl (good_child hp))

end Pass31
