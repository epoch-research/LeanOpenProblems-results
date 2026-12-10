import Submission.Interfaces
import Submission.PaletteWords

/-! # The quadratic palette for all sufficiently large lengths -/

namespace VDW

open Finset Filter PaletteProof
open scoped Classical

/-- A label is good on a row precisely when its prime does not divide the
shared leading coefficient of that row. The same threshold `n ≥ 64` works
independently of all the types and maps in `PaletteGoal`. -/
theorem quadratic_palette : PaletteGoal := by
  unfold PaletteGoal
  filter_upwards [eventually_ge_atTop (64 : ℕ)] with n hn
  intro V X Z _ _ pt z rad p hZ hw hinj hp shape
  let w (v : V) (j : Fin (K n)) := z (pt v j)
  let r (v : V) (j : Fin (K n)) := rad (pt v j)
  let d : Params w r := paramsOfShape shape
  have hk (a : Z) : K n < p a := (length_lt_prime_floor hn).trans_le (hp a).2.1
  refine ⟨fun v a ↦ ¬p a ∣ d.A v, {
    wcount := hw.trans (coarse_budget hn)
    ecount := middle_count hn d p (fun a ↦ ⟨(hp a).1, hk a, (hp a).2.2⟩) hZ hw
    fcount := fine_count hn d hZ hw
    bad := ?_
    emult := ?_
    fmult := ?_ }⟩
  · intro v
    apply le_trans (Nat.mul_le_mul_left 64 (card_le_card ?_))
      (bad_mass hn (d.Apos v) (d.Ale v) (w v) p hinj (fun a ↦ ⟨(hp a).1, (hp a).2.1⟩))
    intro j hj
    simpa only [mem_filter, mem_univ, true_and, not_not, reduceRadius, w] using hj
  · intro v e he
    apply le_trans (card_le_card ?_) (middle_mult d p (fun a ↦ ⟨(hp a).1, hk a⟩) v e he)
    intro j hj
    simpa only [mem_filter, mem_univ, true_and] using hj
  · intro v y
    apply le_trans (card_le_card ?_) (fine_mult d v y)
    intro j hj
    simpa only [mem_filter, mem_univ, true_and] using hj

end VDW
