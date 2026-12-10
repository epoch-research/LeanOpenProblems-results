import Submission.Upper.Goals
import Submission.Upper.MomInequalities

/-! # Moment dichotomy for finite simple graphs -/

open TuranLift

/-- Either all moments through `k = h+1` have the required degree-scale bound,
or the bad ordered pairs are fewer than the specified fraction of the top moment. -/
theorem momentDichotomy : TuranLift.MomentDichotomy := by
  intro h m
  by_cases h0 : h = 0
  · subst h
    refine ⟨1, ?_⟩
    intro V _ G _ D hd
    left
    simpa using MomProof.small_of_step G 0 1 D (by decide) (by simpa using MomProof.mom_one_le G D hd)
  · let k := h+1
    let C := max 1 (m*(k+k)^2)
    refine ⟨C^k, ?_⟩
    intro V _ G _ D hd
    by_cases hlarge : m * bad G k < mom G k
    · exact Or.inr ⟨Nat.pos_of_ne_zero h0, hlarge⟩
    · left
      apply MomProof.small_of_step G h C D (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
      calc
        mom G k ≤ m * bad G k := Nat.le_of_not_lt hlarge
        _ ≤ m * ((k+k)^2 * (D * mom G h)) := Nat.mul_le_mul_left _ (MomProof.bad_le G h D hd)
        _ = (m*(k+k)^2*D) * mom G h := by ac_rfl
        _ ≤ (C*D) * mom G h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..))
