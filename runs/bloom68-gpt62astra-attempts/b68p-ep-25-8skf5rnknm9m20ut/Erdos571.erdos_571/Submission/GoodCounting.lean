import Submission.GCUnion

/-! Good ordered paths in an almost regular host without a route. -/
namespace E571
open SimpleGraph Finset Function GC

theorem goodCounting : GoodCounting := by
  classical
  intro ex rt P m K hK
  let L := m+3
  let A := 2^L
  let U := (L+1)*(L+1)*K^L
  -- Pay for all lengths, positions, and extensions before setting the thresholds.
  let big := U*(2*A)
  have hU : 0 < U := by dsimp [U]; positivity
  have hbig : 0 < big := by dsimp [big, A]; positivity
  obtain ⟨F, D, fam⟩ := build_family ex rt P m K big hK hbig m le_rfl
  refine ⟨2*A, F, max D (2*L), ?_⟩
  intro V _ _ G _ col hc d hd hpos hdeg hnr
  obtain ⟨g, hf, hcuts⟩ := fam G col hc d ((le_max_left ..).trans hd) hpos (fun v ↦ (hdeg v).2) hnr
  refine ⟨g, hf, ?_⟩
  let X := Fintype.card V * d^L
  let bad := paths G L \ tame G g m
  have est : U*((2*A)*bad.card) ≤ U*X := calc
    _ = big*bad.card := (mul_assoc ..).symm
    _ ≤ _ := bad_bound G g hK (fun v ↦ (hdeg v).2) hcuts
  have hb : 2*(A*bad.card) ≤ X := by
    rw [← mul_assoc]; exact Nat.le_of_mul_le_mul_left est hU
  have hD : 2*L ≤ d := (le_max_right ..).trans hd
  have lower : X ≤ A*(paths G L).card := calc
    _ ≤ Fintype.card V * (2*(d-L))^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) L)
    _ = A*(Fintype.card V*(d-L)^L) := by rw [mul_pow]; dsimp [A]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left A (paths_lower G (fun v ↦ (hdeg v).1) L le_rfl)
  have partition : (paths G L).card ≤ bad.card + (tame G g m).card := card_le_card_sdiff_add_card
  have total : X ≤ A*bad.card + A*(tame G g m).card := by
    rw [← mul_add]; exact lower.trans (Nat.mul_le_mul_left _ partition)
  change X ≤ (2*A)*(tame G g m).card
  rw [mul_assoc]; omega

end E571
