import Submission.Local4Readout

/-! # Exact polynomial restoration of the two binomial-weight objectives

At offsets 4 and 30 respectively, the scaled objectives are degree at most seven.
All coefficients used by the affine checker are also checked symbolically here.
-/
namespace Erdos1020.Local4
open Finset Linear
set_option maxHeartbeats 1000000

abbrev Degree := Fin 8
def offset (can : Bool) : ℕ := if can then 4 else 30

def p3 (can : Bool) (j : Degree) (v : ℕ) : ℕ := match can,j.val,v with
  | true,0,0 => 786240
  | true,0,1 => 786240
  | true,0,2 => 786240
  | true,0,3 => 786240
  | true,1,0 => 703728
  | true,1,1 => 900288
  | true,1,2 => 1162368
  | true,1,3 => 1555488
  | true,2,0 => 235656
  | true,2,1 => 411588
  | true,2,2 => 711684
  | true,2,3 => 1292868
  | true,3,0 => 34992
  | true,3,1 => 93906
  | true,3,2 => 231102
  | true,3,3 => 586944
  | true,4,0 => 1944
  | true,4,1 => 10692
  | true,4,2 => 41994
  | true,4,3 => 157545
  | true,5,1 => 486
  | true,5,2 => 4050
  | true,5,3 => 25047
  | true,6,2 => 162
  | true,6,3 => 2187
  | true,7,3 => 81
  | false,0,0 => 1681767360
  | false,0,1 => 12613255200
  | false,0,2 => 121928133600
  | false,0,3 => 1706993870400
  | false,1,0 => 220592592
  | false,1,1 => 2074886280
  | false,1,2 => 24261652440
  | false,1,3 => 400627200960
  | false,2,0 => 10849896
  | false,2,1 => 136522368
  | false,2,2 => 2011344984
  | false,2,3 => 40289655996
  | false,3,0 => 237168
  | false,3,1 => 4491234
  | false,3,2 => 88922718
  | false,3,3 => 2250590544
  | false,4,0 => 1944
  | false,4,1 => 73872
  | false,4,2 => 2211174
  | false,4,3 => 75417795
  | false,5,1 => 486
  | false,5,2 => 29322
  | false,5,3 => 1516095
  | false,6,2 => 162
  | false,6,3 => 16929
  | false,7,3 => 81
  | _,_,_ => 0

def p4 (can : Bool) (j : Degree) (v : ℕ) : ℕ := match can,j.val,v with
  | true,0,0 => 296064
  | true,0,1 => 296064
  | true,0,2 => 296064
  | true,0,3 => 296064
  | true,0,4 => 296064
  | true,1,0 => 203808
  | true,1,1 => 277824
  | true,1,2 => 376512
  | true,1,3 => 524544
  | true,1,4 => 820608
  | true,2,0 => 46656
  | true,2,1 => 97608
  | true,2,2 => 190216
  | true,2,3 => 378472
  | true,2,4 => 903016
  | true,3,0 => 3552
  | true,3,1 => 15216
  | true,3,2 => 47752
  | true,3,3 => 142860
  | true,3,4 => 521332
  | true,4,1 => 888
  | true,4,2 => 5960
  | true,4,3 => 29836
  | true,4,4 => 172696
  | true,5,2 => 296
  | true,5,3 => 3276
  | true,5,4 => 33112
  | true,6,3 => 148
  | true,6,4 => 3424
  | true,7,4 => 148
  | false,0,0 => 99564480
  | false,0,1 => 746733600
  | false,0,2 => 7218424800
  | false,0,3 => 101057947200
  | false,0,4 => 2728564574400
  | false,1,0 => 9833376
  | false,1,1 => 98641440
  | false,1,2 => 1202445120
  | false,1,3 => 20443444080
  | false,1,4 => 653030937360
  | false,2,0 => 323712
  | false,2,1 => 4886184
  | false,2,2 => 80113592
  | false,2,3 => 1722812848
  | false,2,4 => 66959390976
  | false,3,0 => 3552
  | false,3,1 => 107568
  | false,3,2 => 2668552
  | false,3,3 => 77416524
  | false,3,4 => 3813058996
  | false,4,1 => 888
  | false,4,2 => 44440
  | false,4,3 => 1956436
  | false,4,4 => 130240296
  | false,5,2 => 296
  | false,5,3 => 26364
  | false,5,4 => 2668264
  | false,6,3 => 148
  | false,6,4 => 30360
  | false,7,4 => 148
  | _,_,_ => 0

def degreeRow (can : Bool) (j : Degree) : Packed.Row 205 := objective (p3 can j) (p4 can j)

private def eval (x : ℕ) (f : Degree → ℕ) : ℕ :=
  f 0 + x*(f 1 + x*(f 2 + x*(f 3 + x*(f 4 + x*(f 5 + x*(f 6 + x*f 7))))))

private theorem eval_mono (x : ℕ) {f g : Degree → ℕ} (h : ∀ j, f j ≤ g j) : eval x f ≤ eval x g := by
  unfold eval; gcongr <;> apply h

private theorem eval_sum {E : Fam} (x : ℕ) (f : Edge → Degree → ℕ) :
    eval x (fun j ↦ ∑ e ∈ E, f e j) = ∑ e ∈ E, eval x (f e) := by
  simp only [eval,sum_add_distrib,← mul_sum]

private theorem choose4 (n : ℕ) : 24 * (n+3).choose 4 = n*(n+1)*(n+2)*(n+3) := by
  simpa [Nat.descFactorial,Nat.factorial,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
    (Nat.descFactorial_eq_factorial_mul_choose (n+3) 4).symm
private theorem choose3 (n : ℕ) : 6 * (n+3).choose 3 = (n+1)*(n+2)*(n+3) := by
  simpa [Nat.descFactorial,Nat.factorial,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using
    (Nat.descFactorial_eq_factorial_mul_choose (n+3) 3).symm
private theorem diff (s : ℕ) : 24*((4*s+3).choose 3 - (3*s+3).choose 3) = 4*(37*s^3+42*s^2+11*s) := by
  have h : 6*(4*s+3).choose 3 = 6*(3*s+3).choose 3 + (37*s^3+42*s^2+11*s) := by
    rw [choose3,choose3]; ring
  omega

private theorem width_bound (e : Edge) : width e ≤ e.card :=
  Width.card_blockSupport_le block (by
    change ∀ i j : B, i ≠ j → Disjoint (block i) (block j); decide) e

private theorem poly3 (can : Bool) (x v : ℕ) (hv : v ≤ 3) :
    let s := x+offset can
    eval x (fun j ↦ p3 can j v) = (24*(3*s+3).choose 4)*Width.weight s 4 v := by
  dsimp only
  obtain ⟨w0,w1,w2,w3,w4⟩ := FrameLabels.Four.weights (x + offset can)
  rw [choose4]
  interval_cases v <;> first | rw [w0] | rw [w1] | rw [w2] | rw [w3]
  all_goals cases can <;> simp [offset,eval,p3] <;> ring

private theorem poly4 (can : Bool) (x v : ℕ) (hv : v ≤ 4) :
    let s := x+offset can
    eval x (fun j ↦ p4 can j v) = (24*((4*s+3).choose 3 - (3*s+3).choose 3))*Width.weight s 4 v := by
  dsimp only
  obtain ⟨w0,w1,w2,w3,w4⟩ := FrameLabels.Four.weights (x + offset can)
  rw [diff]
  interval_cases v <;> first | rw [w0] | rw [w1] | rw [w2] | rw [w3] | rw [w4]
  all_goals cases can <;> simp [offset,eval,p4] <;> ring

/-- Any checked set of eight dual inequalities at the stated offset gives the literal
natural-number goal, at every integer `s` in the corresponding half-line. -/
theorem goal_of_degrees {A R : Fam} (h : Admissible A R) (can : Bool)
    (hc : ∀ j, Good (zvec A R) (degreeRow can j)) (s : ℕ) (hs : offset can ≤ s) : Goal s A R := by
  obtain ⟨x,rfl⟩ : ∃ x, s = x + offset can := ⟨s-offset can, by omega⟩
  have H := eval_mono x (fun j ↦ (good_iff h ..).mp (hc j))
  rw [eval_sum (f:=fun e j ↦ p3 can j (width e)),eval_sum (f:=fun e j ↦ p4 can j (width e))] at H
  have hA := sum_congr (s₁:=A) rfl fun e he ↦ poly3 can x (width e) ((width_bound e).trans (h.short e he).le)
  have hR := sum_congr (s₁:=layer 4 \ R) rfl fun e he ↦ poly4 can x (width e)
    ((width_bound e).trans (mem_powersetCard_univ.mp (mem_sdiff.mp he).1).le)
  rw [hA,hR,← mul_sum,← mul_sum,mul_assoc,mul_assoc] at H
  exact Nat.le_of_mul_le_mul_left H (by decide : 0 < 24)

end Erdos1020.Local4
