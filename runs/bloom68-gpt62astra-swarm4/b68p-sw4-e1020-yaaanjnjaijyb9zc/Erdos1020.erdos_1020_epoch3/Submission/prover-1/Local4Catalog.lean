import Submission.Local4CensusBase

/-! # Representatives and incidence-based census of footprints

The 205 representatives include the auxiliary eight-set footprints. Only the small layers
enter the objective. Their multiplicities are proved by the single-label growth recursion.
-/
namespace Erdos1020.Local4
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev I := Fin 205

def rep (i : I) : Edge := (#[
{16,17,18},
{13,16,17},
{13,16,17,18},
{13,14,16},
{13,14,16,17},
{13,14,15},
{13,14,15,16},
{12,16,17},
{12,16,17,18},
{12,13,16},
{12,13,16,17},
{12,13,14},
{12,13,14,16},
{12,13,14,15},
{9,13,16},
{9,13,16,17},
{9,13,14},
{9,13,14,16},
{9,13,14,15},
{9,12,16},
{9,12,16,17},
{9,12,13},
{9,12,13,16},
{9,12,13,14},
{9,12,13,14,15,16,17,18},
{9,10,13,14},
{9,10,13,14,15,16,17,18},
{9,10,12},
{9,10,12,16},
{9,10,12,13},
{9,10,12,13,14,16,17,18},
{9,10,12,13,14,15,16,17},
{9,10,11,13,14,15,16,17},
{9,10,11,12},
{9,10,11,12,13,16,17,18},
{9,10,11,12,13,14,16,17},
{9,10,11,12,13,14,15,16},
{8,12,16},
{8,12,16,17},
{8,12,13},
{8,12,13,16},
{8,12,13,14},
{8,12,13,14,15,16,17,18},
{8,9,12,13},
{8,9,12,13,14,16,17,18},
{8,9,12,13,14,15,16,17},
{8,9,10,12,13,14,16,17},
{8,9,10,12,13,14,15,16},
{8,9,10,11,12,13,14,15},
{5,9,13},
{5,9,13,16},
{5,9,13,14},
{5,9,13,14,15,16,17,18},
{5,9,12},
{5,9,12,16},
{5,9,12,13},
{5,9,12,13,14,16,17,18},
{5,9,12,13,14,15,16,17},
{5,9,10,13,14,16,17,18},
{5,9,10,13,14,15,16,17},
{5,9,10,12},
{5,9,10,12,13,16,17,18},
{5,9,10,12,13,14,16,17},
{5,9,10,12,13,14,15,16},
{5,9,10,11,13,14,15,16},
{5,9,10,11,12,16,17,18},
{5,9,10,11,12,13,16,17},
{5,9,10,11,12,13,14,16},
{5,9,10,11,12,13,14,15},
{5,8,12},
{5,8,12,16},
{5,8,12,13},
{5,8,12,13,14,16,17,18},
{5,8,12,13,14,15,16,17},
{5,8,9,12,13,16,17,18},
{5,8,9,12,13,14,16,17},
{5,8,9,12,13,14,15,16},
{5,8,9,10,12,13,14,16},
{5,8,9,10,12,13,14,15},
{5,6,9,10,13,14,16,17},
{5,6,9,10,13,14,15,16},
{5,6,9,10,12,16,17,18},
{5,6,9,10,12,13,16,17},
{5,6,9,10,12,13,14,16},
{5,6,9,10,12,13,14,15},
{5,6,9,10,11,13,14,15},
{5,6,9,10,11,12,16,17},
{5,6,9,10,11,12,13,16},
{5,6,9,10,11,12,13,14},
{5,6,8,12},
{5,6,8,12,13,16,17,18},
{5,6,8,12,13,14,16,17},
{5,6,8,12,13,14,15,16},
{5,6,8,9,12,13,16,17},
{5,6,8,9,12,13,14,16},
{5,6,8,9,12,13,14,15},
{5,6,8,9,10,12,13,14},
{5,6,7,9,10,11,12,16},
{5,6,7,9,10,11,12,13},
{5,6,7,8,12,16,17,18},
{5,6,7,8,12,13,16,17},
{5,6,7,8,12,13,14,16},
{5,6,7,8,12,13,14,15},
{5,6,7,8,9,12,13,16},
{5,6,7,8,9,12,13,14},
{4,8,12},
{4,8,12,16},
{4,8,12,13},
{4,8,12,13,14,16,17,18},
{4,8,12,13,14,15,16,17},
{4,8,9,12,13,16,17,18},
{4,8,9,12,13,14,16,17},
{4,8,9,12,13,14,15,16},
{4,8,9,10,12,13,14,16},
{4,8,9,10,12,13,14,15},
{4,5,8,9,12,13,16,17},
{4,5,8,9,12,13,14,16},
{4,5,8,9,12,13,14,15},
{4,5,8,9,10,12,13,14},
{1,5,9,13},
{1,5,9,13,14,16,17,18},
{1,5,9,13,14,15,16,17},
{1,5,9,12},
{1,5,9,12,13,16,17,18},
{1,5,9,12,13,14,16,17},
{1,5,9,12,13,14,15,16},
{1,5,9,10,13,14,16,17},
{1,5,9,10,13,14,15,16},
{1,5,9,10,12,16,17,18},
{1,5,9,10,12,13,16,17},
{1,5,9,10,12,13,14,16},
{1,5,9,10,12,13,14,15},
{1,5,9,10,11,13,14,15},
{1,5,9,10,11,12,16,17},
{1,5,9,10,11,12,13,16},
{1,5,9,10,11,12,13,14},
{1,5,8,12},
{1,5,8,12,13,16,17,18},
{1,5,8,12,13,14,16,17},
{1,5,8,12,13,14,15,16},
{1,5,8,9,12,13,16,17},
{1,5,8,9,12,13,14,16},
{1,5,8,9,12,13,14,15},
{1,5,8,9,10,12,13,14},
{1,5,6,9,10,13,14,16},
{1,5,6,9,10,13,14,15},
{1,5,6,9,10,12,16,17},
{1,5,6,9,10,12,13,16},
{1,5,6,9,10,12,13,14},
{1,5,6,9,10,11,12,16},
{1,5,6,9,10,11,12,13},
{1,5,6,8,12,16,17,18},
{1,5,6,8,12,13,16,17},
{1,5,6,8,12,13,14,16},
{1,5,6,8,12,13,14,15},
{1,5,6,8,9,12,13,16},
{1,5,6,8,9,12,13,14},
{1,5,6,7,9,10,11,12},
{1,5,6,7,8,12,16,17},
{1,5,6,7,8,12,13,16},
{1,5,6,7,8,12,13,14},
{1,5,6,7,8,9,12,13},
{1,4,8,12},
{1,4,8,12,13,16,17,18},
{1,4,8,12,13,14,16,17},
{1,4,8,12,13,14,15,16},
{1,4,8,9,12,13,16,17},
{1,4,8,9,12,13,14,16},
{1,4,8,9,12,13,14,15},
{1,4,8,9,10,12,13,14},
{1,4,5,8,9,12,13,16},
{1,4,5,8,9,12,13,14},
{1,2,5,6,9,10,13,14},
{1,2,5,6,9,10,12,16},
{1,2,5,6,9,10,12,13},
{1,2,5,6,9,10,11,12},
{1,2,5,6,8,12,16,17},
{1,2,5,6,8,12,13,16},
{1,2,5,6,8,12,13,14},
{1,2,5,6,8,9,12,13},
{1,2,5,6,7,8,12,16},
{1,2,5,6,7,8,12,13},
{1,2,4,8,12,16,17,18},
{1,2,4,8,12,13,16,17},
{1,2,4,8,12,13,14,16},
{1,2,4,8,12,13,14,15},
{1,2,4,8,9,12,13,16},
{1,2,4,8,9,12,13,14},
{1,2,4,5,8,9,12,13},
{1,2,3,5,6,7,8,12},
{1,2,3,4,8,12,16,17},
{1,2,3,4,8,12,13,16},
{1,2,3,4,8,12,13,14},
{1,2,3,4,8,9,12,13},
{0,4,8,12},
{0,4,8,12,13,16,17,18},
{0,4,8,12,13,14,16,17},
{0,4,8,12,13,14,15,16},
{0,4,8,9,12,13,16,17},
{0,4,8,9,12,13,14,16},
{0,4,8,9,12,13,14,15},
{0,4,8,9,10,12,13,14},
{0,4,5,8,9,12,13,16},
{0,4,5,8,9,12,13,14},
{0,1,4,5,8,9,12,13}
] : Array Edge)[i.val]!

def cat3 : List (I × ℕ) := [(0,1),(1,36),(3,36),(5,4),(7,12),(9,36),(11,12),(14,162),(16,108),(19,108),(21,108),(27,36),(37,18),(39,36),(49,108),(53,108),(69,36),(105,4)]
def cat4 : List (I × ℕ) := [(2,12),(4,36),(6,12),(8,4),(10,36),(12,36),(13,4),(15,162),(17,324),(18,36),(20,108),(22,324),(23,108),(25,54),(28,108),(29,108),(33,12),(38,18),(40,108),(41,36),(43,54),(50,324),(51,324),(54,324),(55,324),(60,216),(70,108),(71,216),(89,36),(106,12),(107,36),(119,81),(122,108),(136,54),(162,12),(194,1)]

private def s0 : Edge := ∅
private def s1 : Edge := {16}
private def s2 : Edge := {16,17}
private def s3 : Edge := {13}
private def s4 : Edge := {13,16}
private def s5 : Edge := {13,14}
private def s6 : Edge := {12}
private def s7 : Edge := {12,16}
private def s8 : Edge := {12,13}
private def s9 : Edge := {9,13}
private def s10 : Edge := {9,12}
private def s11 : Edge := {8,12}

private theorem census0 (f : Edge → ℚ) (_hf : Invariant f) :
    ∑ e ∈ layer 0, f e = evalBook [(1,s0)] f := by simp [s0,evalBook]

private theorem census1 (f : Edge → ℚ) (hf : Invariant f) :
    ∑ e ∈ layer 1, f e = evalBook [(3,s1),(12,s3),(4,s6)] f := by
  have H := grow_mass 0 f
  rw [census0 (grow f) (grow_inv hf)] at H
  simp only [evalBook_cons,evalBook_nil] at H ⊢
  have q0 := grow_row hf (s0) [(3,s1),(12,s3),(4,s6)] (by decide +kernel)
  rw [q0] at H
  simp only [evalBook_cons,evalBook_nil] at H
  linear_combination -1 / 1 * H

private theorem census2 (f : Edge → ℚ) (hf : Invariant f) :
    ∑ e ∈ layer 2, f e = evalBook [(3,s2),(36,s4),(12,s5),(12,s7),(12,s8),(54,s9),(36,s10),(6,s11)] f := by
  have H := grow_mass 1 f
  rw [census1 (grow f) (grow_inv hf)] at H
  simp only [evalBook_cons,evalBook_nil] at H ⊢
  have q0 := grow_row hf (s1) [(2,s2),(12,s4),(4,s7)] (by decide +kernel)
  have q1 := grow_row hf (s3) [(3,s4),(2,s5),(1,s8),(9,s9),(3,s10)] (by decide +kernel)
  have q2 := grow_row hf (s6) [(3,s7),(3,s8),(9,s10),(3,s11)] (by decide +kernel)
  rw [q0,q1,q2] at H
  simp only [evalBook_cons,evalBook_nil] at H
  linear_combination -1 / 2 * H

theorem census3 (f : Edge → ℚ) (hf : Invariant f) :
    ∑ e ∈ layer 3, f e = evalBook (cat3.map (fun (i,n) ↦ (n,rep i))) f := by
  have H := grow_mass 2 f
  rw [census2 (grow f) (grow_inv hf)] at H
  simp only [cat3, List.map_cons, List.map_nil] at *
  simp only [evalBook_cons,evalBook_nil] at H ⊢
  have q0 := grow_row hf (s2) [(1,rep 0),(12,rep 1),(4,rep 7)] (by decide +kernel)
  have q1 := grow_row hf (s4) [(2,rep 1),(2,rep 3),(1,rep 9),(9,rep 14),(3,rep 19)] (by decide +kernel)
  have q2 := grow_row hf (s5) [(3,rep 3),(1,rep 5),(1,rep 11),(9,rep 16),(3,rep 27)] (by decide +kernel)
  have q3 := grow_row hf (s7) [(2,rep 7),(3,rep 9),(9,rep 19),(3,rep 37)] (by decide +kernel)
  have q4 := grow_row hf (s8) [(3,rep 9),(2,rep 11),(9,rep 21),(3,rep 39)] (by decide +kernel)
  have q5 := grow_row hf (s9) [(3,rep 14),(4,rep 16),(2,rep 21),(6,rep 49),(2,rep 53)] (by decide +kernel)
  have q6 := grow_row hf (s10) [(3,rep 19),(3,rep 21),(2,rep 27),(1,rep 39),(6,rep 53),(2,rep 69)] (by decide +kernel)
  have q7 := grow_row hf (s11) [(3,rep 37),(6,rep 39),(6,rep 69),(2,rep 105)] (by decide +kernel)
  rw [q0,q1,q2,q3,q4,q5,q6,q7] at H
  simp only [evalBook_cons,evalBook_nil] at H
  linear_combination -1 / 3 * H

theorem census4 (f : Edge → ℚ) (hf : Invariant f) :
    ∑ e ∈ layer 4, f e = evalBook (cat4.map (fun (i,n) ↦ (n,rep i))) f := by
  have H := grow_mass 3 f
  rw [census3 (grow f) (grow_inv hf)] at H
  simp only [cat3, cat4, List.map_cons, List.map_nil] at *
  simp only [evalBook_cons,evalBook_nil] at H ⊢
  have q0 := grow_row hf (rep 0) [(12,rep 2),(4,rep 8)] (by decide +kernel)
  have q1 := grow_row hf (rep 1) [(1,rep 2),(2,rep 4),(1,rep 10),(9,rep 15),(3,rep 20)] (by decide +kernel)
  have q2 := grow_row hf (rep 3) [(2,rep 4),(1,rep 6),(1,rep 12),(9,rep 17),(3,rep 28)] (by decide +kernel)
  have q3 := grow_row hf (rep 5) [(3,rep 6),(1,rep 13),(9,rep 18),(3,rep 33)] (by decide +kernel)
  have q4 := grow_row hf (rep 7) [(1,rep 8),(3,rep 10),(9,rep 20),(3,rep 38)] (by decide +kernel)
  have q5 := grow_row hf (rep 9) [(2,rep 10),(2,rep 12),(9,rep 22),(3,rep 40)] (by decide +kernel)
  have q6 := grow_row hf (rep 11) [(3,rep 12),(1,rep 13),(9,rep 23),(3,rep 41)] (by decide +kernel)
  have q7 := grow_row hf (rep 14) [(2,rep 15),(4,rep 17),(2,rep 22),(6,rep 50),(2,rep 54)] (by decide +kernel)
  have q8 := grow_row hf (rep 16) [(3,rep 17),(1,rep 18),(1,rep 23),(2,rep 25),(1,rep 29),(6,rep 51),(2,rep 60)] (by decide +kernel)
  have q9 := grow_row hf (rep 19) [(2,rep 20),(3,rep 22),(2,rep 28),(1,rep 40),(6,rep 54),(2,rep 70)] (by decide +kernel)
  have q10 := grow_row hf (rep 21) [(3,rep 22),(2,rep 23),(2,rep 29),(1,rep 43),(6,rep 55),(2,rep 71)] (by decide +kernel)
  have q11 := grow_row hf (rep 27) [(3,rep 28),(3,rep 29),(1,rep 33),(1,rep 41),(6,rep 60),(2,rep 89)] (by decide +kernel)
  have q12 := grow_row hf (rep 37) [(2,rep 38),(6,rep 40),(6,rep 70),(2,rep 106)] (by decide +kernel)
  have q13 := grow_row hf (rep 39) [(3,rep 40),(2,rep 41),(3,rep 43),(6,rep 71),(2,rep 107)] (by decide +kernel)
  have q14 := grow_row hf (rep 49) [(3,rep 50),(6,rep 51),(3,rep 55),(3,rep 119),(1,rep 122)] (by decide +kernel)
  have q15 := grow_row hf (rep 53) [(3,rep 54),(3,rep 55),(4,rep 60),(2,rep 71),(3,rep 122),(1,rep 136)] (by decide +kernel)
  have q16 := grow_row hf (rep 69) [(3,rep 70),(6,rep 71),(2,rep 89),(1,rep 107),(3,rep 136),(1,rep 162)] (by decide +kernel)
  have q17 := grow_row hf (rep 105) [(3,rep 106),(9,rep 107),(3,rep 162),(1,rep 194)] (by decide +kernel)
  rw [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17] at H
  simp only [evalBook_cons,evalBook_nil] at H
  linear_combination -1 / 4 * H

end Erdos1020.Local4
