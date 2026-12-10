import Submission.R970.Label3

/-! A light client for a caller that has a CRT phase but does not import any graph or f375 estimates. -/
namespace Erdos970.Label3

theorem card_zmod_lane {u H d : ℕ} (a : ℤ) (Q : ℝ) {ps : List ℕ} {Y : ℝ}
    (hs : Rosser.PrimeSegment ps) (hp : Marks3.Parent H ps Y d) :
    (laneAnnularAt u H Q (((u:ℤ)-a : ℤ) : ZMod d).val
      (fun p : ℕ => (((u:ℤ)-a : ℤ) : ZMod p).val) d).card = (Marks3.annular a H Q d).card := by
  let z := (u:ℤ)-a
  have rep (m : ℕ) (hm : 0 < m) : (z : ZMod m).val = residue z m := by
    let _ : NeZero m := ⟨hm.ne'⟩
    simpa only [residue, Int.toNat_natCast] using congrArg Int.toNat (ZMod.val_intCast (n := m) z)
  have hd := parent_squarefree hs hp
  rw [laneAnnularAt_eq hd (fun p hq hpd => ?_)]
  · exact card_residueAnnularAt_parent hs hp (fun p hq => by rw [rep p hq.pos])
  · rw [rep d hd.ne_zero.bot_lt, rep p hq.pos]
    exact residue_of_dvd _ hq.pos hd.ne_zero.bot_lt hpd

theorem card_zmod_lane_zero {H d : ℕ} (a : ℤ) (Q : ℝ) {ps : List ℕ} {Y : ℝ}
    (hs : Rosser.PrimeSegment ps) (hp : Marks3.Parent H ps Y d) :
    (laneAnnularAt 0 H Q ((-a : ℤ) : ZMod d).val (fun p : ℕ => ((-a : ℤ) : ZMod p).val) d).card =
      (Marks3.annular a H Q d).card := by
  simpa only [Nat.cast_zero, zero_sub] using card_zmod_lane (u := 0) a Q hs hp

#print axioms card_zmod_lane_zero
end Erdos970.Label3
